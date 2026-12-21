// Lossless delta coding in (a0,b0,a1,b1,...) order, newest digits first.
// order w fold keys output   (0 full, 2 omit oldest second digit, 3 keep its bit)
// child parent-order up output    (full order only)
// pack order raw   -> stdout,  unpack order raw-output <- stdin, signed 24 bits
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <string>
#include <vector>
#include <limits>
using namespace std;
using I=int32_t;using U=uint32_t;using K=uint64_t;
void require(bool v){if(!v){cerr<<"invalid stream or index\n";exit(2);}}
U power(int w){U x=1;while(w--)x*=6;return x;}
size_t length(ifstream &f){f.seekg(0,ios::end);auto x=f.tellg();require(x>=0);f.seekg(0);return size_t(x);}
vector<U> read(const char*path){
    ifstream f(path,ios::binary);size_t n=length(f);require(n%4==0&&n>0&&n/4<UINT32_MAX);
    vector<U> data(n/4);f.read((char*)data.data(),n);require(bool(f));return data;
}
void save(const char*path,const vector<U>&v){
    ofstream f(path,ios::binary);f.write((const char*)v.data(),v.size()*4);f.close();require(bool(f));
}
U total(const vector<U>&v){U n=*max_element(v.begin(),v.end())+1;require(n&&n<=v.size());return n;}
void order(int w,int mode,const char *keys,const char *out){
    require(w>=1&&w<=7&&(mode==0||mode==2||mode==3));
    U l=power(w),div=mode==2?6:(mode==3?3:1);
    K bound=K(l)*l/(2*div);
    vector<K> table(l),bits((bound+63)/64);
    for(U i=0;i<l;i++){
        U v=i;for(int d=0;d<w;d++,v/=6)table[i]=36*table[i]+v%6;
    }
    ifstream f(keys,ios::binary);
    int bytes=w<=6?4:8;
    auto size=length(f);require(size%bytes==0&&size/bytes<UINT32_MAX);
    U n=size/bytes;vector<U> ids(n);
    auto visit=[&](auto op){
        K prev=0;f.seekg(0);
        for(U i=0;i<n;i++){
            K k=0;f.read((char*)&k,bytes);
            require(bool(f)&&(i==0||k>prev)&&k<K(l)*l);prev=k;
            K t=(6*table[k/l]+table[k%l])/div;require(t<bound);
            op(i,t/64,K(1)<<(t%64));
        }
    };
    visit([&](U,K j,K mask){bits[j]|=mask;});
    vector<U> ranks(bits.size()+1);
    for(size_t i=0;i<bits.size();i++)ranks[i+1]=ranks[i]+popcount(bits[i]);
    visit([&](U i,K j,K mask){ids[i]=ranks[j]+popcount(bits[j]&(mask-1));});
    if(!mode)require(ranks.back()==n);
    cout<<"states "<<n<<" unique "<<ranks.back()<<" mode "<<mode<<endl;
    save(out,ids);
}
void child(const char*order,const char*up,const char*out){
    auto a=read(order);auto x=read(up);
    require(a.size()==total(a));
    vector<U> counts(a.size()+1);
    for(auto&u:x){require(u<a.size());u=a[u];counts[u+1]++;}
    for(size_t i=1;i<counts.size();i++)counts[i]+=counts[i-1];
    // In native order the extensions of a fixed parent are sorted by their two oldest digits.
    for(auto&u:x)u=counts[u]++;
    require(total(x)==x.size());save(out,x);
}
void groups(const char*order,const char*graph,const char*out){
    string root=graph;int w,h;U n,k,m,prev;
    ifstream head(root+".meta");
    require(bool(head>>w>>h>>n>>k>>m>>prev)&&h<w);
    vector<U> a=read(order),parent=read((root+".up").c_str());
    require(a.size()==prev&&parent.size()==n&&total(a)==prev);
    vector<U> r(k,UINT32_MAX),hist(prev+1);
    auto visit=[&](U i,U g){
        require(i<n&&g>=n&&g<n+k&&parent[i]<prev);
        U v=a[parent[i]];auto &slot=r[g-n];
        require(slot==UINT32_MAX||slot==v);slot=v;
    };
    ifstream f(root+".pair",ios::binary);
    for(U j=0;j<m;j++){
        U e[4];require(bool(f.read((char*)e,16)));
        visit(e[0],e[2]);visit(e[1],e[3]);
    }
    require(f.peek()==EOF);
    for(U v:r){require(v<prev);hist[v+1]++;require(hist[v+1]<=6);}
    for(U i=1;i<=prev;i++)hist[i]+=hist[i-1];
    for(auto&g:r)g=hist[g]++;
    require(total(r)==k);save(out,r);
}
void pack(const char*order,const char*raw){
    auto ids=read(order);vector<I> p(total(ids),INT32_MIN);
    ifstream f(raw,ios::binary);require(length(f)==3*ids.size());
    for(auto j:ids){
        U a=0;f.read((char*)&a,3);require(bool(f));
        I v=I(a)-((a>>23)<<24);
        require(p[j]==INT32_MIN||p[j]==v);p[j]=v;
    }
    I prev=0;
    for(I y:p){
        require(y!=INT32_MIN);
        I x=y-prev;prev=y;
        U u=x<0?-2*x-1:2*x;
        while(u>=128){cout.put(char(128|(u&127)));u>>=7;}
        cout.put(char(u));
    }
    cout.flush();require(bool(cout));
}
void unpack(const char*order,const char*dest){
    auto ids=read(order);vector<I> p(total(ids));I prev=0;
    for(auto&v:p){
        U x=0,shift=0;
        while(true){
            int c=cin.get();require(c!=EOF&&shift<=21);
            x|=U(c&127)<<shift;
            if(c<128){require(!shift||c!=0);break;}
            shift+=7;
        }
        require(x<(1u<<25));
        v=prev+(x&1?-I(x/2)-1:I(x/2));require(v>=-8388608&&v<8388608);
        prev=v;
    }
    require(cin.peek()==EOF);
    ofstream f(dest,ios::binary);
    for(auto j:ids)f.write((char*)&p[j],3);
    f.close();require(bool(f));
}
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    require(argc>=4&&endian::native==endian::little);
    string action=argv[1];
    if(action=="order"&&argc==6)order(stoi(argv[2]),stoi(argv[3]),argv[4],argv[5]);
    else if(action=="child"&&argc==5)child(argv[2],argv[3],argv[4]);
    else if(action=="groups"&&argc==5)groups(argv[2],argv[3],argv[4]);
    else if(action=="pack"&&argc==4)pack(argv[2],argv[3]);
    else if(action=="unpack"&&argc==4)unpack(argv[2],argv[3]);
    else require(false);
}
