// Independent integer replay with a small exact frontier. Assumes the graph has been regenerated
// with press.cpp or the bytes matched its receipt. Reads the dyadic table from bracket.py.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <vector>
#include <bit>
using namespace std;
using U=uint32_t;using I=int64_t;
using Row=array<U,8>;using Pair=array<U,4>;
void need(bool cond,const char* msg){if(!cond){cerr<<"rejected "<<msg<<endl;exit(2);}}
template<class T>void next(ifstream&f,T&a){need(bool(f.read((char*)&a,sizeof(T))),"truncated table");}
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    need(argc==3&&endian::native==endian::little,"arguments");
    string root=argv[1];U w,h,n,k,m,prev;
    ifstream head(root+".meta");
    need(bool(head>>w>>h>>n>>k>>m>>prev)&&w<=7&&h<=w,"dimensions");
    U W,H,size,bits;
    need(bool(cin>>W>>H>>size>>bits)&&W==w&&H==h&&1<=size&&size<=4
             &&bits>=26&&bits+8*size<=60,"price header");
    I dy=I(1)<<bits;
    vector<array<I,2>> coeff(6<<h);
    for(auto &v:coeff){
        need(bool(cin>>v[0]>>v[1])&&0<=v[0]&&v[0]<=v[1]&&v[1]<=dy&&v[1]-v[0]<=1,"dyadic interval");
    }
    cin>>ws;need(cin.peek()==EOF,"trailing prices");
    ifstream potential(argv[2],ios::binary);
    vector<int32_t> P(n);U neg=0;I M=0;
    for(auto &a:P){
        U x=0;
        need(bool(potential.read((char*)&x,size)),"truncated potential");
        I t=x;if(x>>(8*size-1))t-=I(1)<<(8*size);
        a=int32_t(t);neg+=t<0;M=max(M,abs(t));
    }
    need(potential.peek()==EOF,"trailing potential");
    ifstream gr(root+".grp",ios::binary);
    vector<I> upper(k);
    for(U r=0;r<k;r++){
        Row row;next(gr,row);need(row[6]<(1u<<h)&&!row[7],"history");
        I x[6];
        for(int i=0;i<6;i++){
            U t=row[i];need(t/3<n,"successor");
            I a=P[t/3];
            x[i]=a*coeff[row[6]*6+i/3*3+t%3][a>=0];
        }
        upper[r]=max({x[0]+x[3],x[0]+x[4],x[1]+x[3],x[1]+x[4],x[1]+x[5],x[2]+x[4],x[2]+x[5]});
    }
    need(gr.peek()==EOF,"trailing groups");
    vector<bool> covered(n,false);I low=numeric_limits<I>::max(),gap=low;
    U least=0;
    auto slack=[&](Pair e){
        auto [i,j,a,b]=e;return (I(P[i])+P[j])*dy-upper[a-n]-upper[b-n];
    };
    ifstream fp(root+".pair",ios::binary);
    for(U t=0;t<m;t++){
        Pair e;next(fp,e);
        auto [i,j,a,b]=e;
        need(i<=j&&j<n&&a>=n&&a-n<k&&b>=n&&b-n<k,"pair index");
        need(!covered[i]&&!covered[j],"duplicate");
        covered[i]=covered[j]=true;
        low=min(low,I(P[i])+P[j]);
        I margin=slack(e);
        if(margin<gap){gap=margin;least=i;}
    }
    need(fp.peek()==EOF&&count(covered.begin(),covered.end(),true)==n,"coverage");
    need(low>0,"nonpositive aggregate");
    need(gap>0,"nonpositive rounded slack");
    cout<<n<<" "<<k<<" "<<m<<" "<<neg<<" "<<low<<" "<<gap<<" "<<M<<" "<<least<<'\n';
    // Every true gap is in [rounded gap, rounded gap + 4*M] in units of 1/dy.
    // Only pairs in the following band can attain the exact minimum.
    fp.clear();fp.seekg(0);
    for(U t=0;t<m;t++){
        Pair e;next(fp,e);
        if(slack(e)<=gap+4*M){
            for(auto u:e)cout<<u<<" ";
            cout<<slack(e)<<'\n';
        }
    }
}
