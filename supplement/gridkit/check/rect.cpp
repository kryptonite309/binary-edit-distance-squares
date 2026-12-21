// Independent footprint of the output edges of a Lipschitz-seeded grid.
// Extend one edge at a time via the minimum over the last nonhorizontal move.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t;using K=uint64_t;using S=int64_t;
[[noreturn]]void fail(const char*m){cerr<<"FAIL "<<m<<endl;exit(2);}
void need(bool b,const char*m){if(!b)fail(m);}
U length(int w){U v=1;while(w--)v*=6;return v;}
struct Word{
 U invert=0,word=0;
 int v[8]{};
};
struct Step{U edge;int delta;};
struct Words{
 U len;
 vector<Word>w;
 vector<array<Step,6>> trans;
 Words(int d):len(length(d)),w(len),trans(len){
    for(U a=0;a<len;a++){
       Word&u=w[a];U x=a,p=1;
       for(int j=1;j<=d;j++,x/=6,p*=6){
          int c=x%6/3;
          u.v[j]=u.v[j-1]+int(x%3)-1;
          u.invert+=p*((1-c)*3+x%3);
          u.word|=U(c)<<(j-1);
       }
       for(int fresh=0;fresh<2;fresh++)for(int initial=-1;initial<=1;initial++){
          int h[8];
          for(int r=0;r<=d;r++){
             h[r]=u.v[d]+initial+d-r;
             for(int j=r;j<d;j++){
                int bit=(u.word>>j)&1;
                h[r]=min(h[r],j-r+min(u.v[j]+1,u.v[j+1]+(fresh!=bit)));
             }
          }
          U code=0;
          for(int r=d;r;r--){
             int slope=h[r]-h[r-1];
             need(abs(slope)<=1,"slope");
             code=6*code+3*((u.word>>(r-1))&1)+1+slope;
          }
          need(abs(h[0])<=1,"increment");
          trans[a][3*fresh+initial+1]={code,h[0]};
       }
    }
 }
};
struct Set{
 U first,second;
 vector<K> b;
 vector<U> offsets;
 Set(int a,int c):first(length(a)),second(length(c)),
    b((K(first==1?1:first/2)*second+63)/64){}
 void insert(U u,U v){
    need(u<first&&v<second&&u%6<3,"range");
    K i=K((u/6)*3+u%3)*second+v;
    b[i>>6]|=K(1)<<(i&63);
 }
 void done(){
    offsets.resize(b.size()+1);
    for(K k=0;k<b.size();k++){
        offsets[k+1]=offsets[k]+popcount(b[k]);need(offsets[k+1]>=offsets[k],"size");
    }
 }
 U size()const{return offsets.back();}
 template<class F>void each(F fn)const{
    U j=0;
    for(K k=0;k<b.size();k++)for(K x=b[k];x;x&=x-1){
       K t=k*64+countr_zero(x);
       U a=t/second;
       fn(j++,a/3*6+a%3,U(t%second));
    }
    need(j==size(),"index count");
 }
 U index(U u,U v)const{
    need(u<first&&v<second&&u%6<3,"access");
    K t=K((u/6)*3+u%3)*second+v;
    K x=b[t>>6],flag=K(1)<<(t&63);
    need(x&flag,"transition outside coverage");
    return offsets[t>>6]+popcount(x&(flag-1));
 }
};
Set footprint(int w){
 Set current(0,0);current.insert(0,0);current.done();
 for(int r=1;r<=w;r++){
    Words shorter(r-1),longer(r);
    Set half(r,r-1);
    current.each([&](U,U a,U b){
       for(int k=0;k<6;k++){
          auto x=shorter.trans[b][k];
          U left=6*a+3*(k/3)+1-x.delta,right=x.edge;
          if(k>=3){left=longer.w[left].invert;right=shorter.w[right].invert;}
          half.insert(left,right);
       }
    });half.done();
    Set next(r,r);
    half.each([&](U,U a,U b){
       for(int k=0;k<6;k++){
          auto y=longer.trans[a][k];
          next.insert(y.edge,6*b+3*(k/3)+1-y.delta);
       }
    });next.done();
    cerr<<"rectangle "<<r<<" half "<<half.size()<<" square "<<next.size()<<endl;
    current=move(next);
 }
 return current;
}
U readBytes(int n){
 U x=0;
 for(int j=0;j<n;j++){int c=cin.get();need(c!=EOF,"truncated");x|=U(c)<<(8*j);}
 return x;
}
string show(__int128 x){
 need(x>=0,"negative");if(x<10)return string(1,'0'+x);return show(x/10)+char('0'+x%10);
}
#ifndef RECT_LIBRARY
int main(int argc,char**argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 need(argc>=2,"w [emit]");int w=stoi(argv[1]);need(w>=1&&w<=7,"width");
 auto set=footprint(w);
 if(argc==3){
    ofstream f(argv[2],ios::binary);
    set.each([&](U,U a,U b){K key=K(a)*set.second+b;f.write((char*)&key,w<=6?4:8);});
    f.close();need(bool(f),"write");return 0;
 }
 Words lib(w);
 ofstream keyfile;
 if(argc==4){
    need(string(argv[2])=="--keys","option");
    keyfile.open(argv[3],ios::binary);need(bool(keyfile),"keys");
 }
 U bytes=readBytes(1),bits=readBytes(1);
 need(bytes>=1&&bytes<=4&&bits<=57&&bits>=16,"header");S base=S(1)<<bits;
 S coeff[256][3][2];
 for(int z=0;z<2<<w;z++)for(auto&pr:coeff[z]){
    for(auto &n:pr){
       K a=readBytes(4),b=readBytes(4);K t=a+(b<<32);
       need(t<=K(base)*2,"coefficient");n=S(t);
    }
    need(pr[0]<=pr[1]&&pr[1]-pr[0]<=1,"round");
 }
 vector<int32_t> P(set.size());U neg=0;
 for(auto&v:P){
    U x=readBytes(bytes);
    S a=S(x)-(x>>(8*bytes-1)?(S(1)<<(8*bytes)):0);
    v=int32_t(a);neg+=v<0;
 }
 need(cin.get()==EOF,"length");
 auto index=[&](U a,U b){
    if(a%6>=3){a=lib.w[a].invert;b=lib.w[b].invert;}
    return set.index(a,b);
 };
 auto side=[&](U a,U b){
    __int128 x[2][3];
    for(int k=0;k<6;k++){
       auto [r,d]=lib.trans[b][k];int h=k/3;
       U i=(6*a+3*h+1-d)%set.first;
       int p=P[index(i,r)];
       x[h][k%3]=__int128(p)*coeff[lib.w[a].word*2+h][d+1][p>=0];
    }
    return max({x[0][0]+max(x[1][0],x[1][1]),x[0][1]+max({x[1][0],x[1][1],x[1][2]}),
                x[0][2]+max(x[1][1],x[1][2])});
 };
 S low=numeric_limits<S>::max();
 __int128 gap=__int128(1)<<120;
 U l=0,r=0;
 set.each([&](U i,U a,U b){
    if(argc==4){K k=K(a)*set.second+b;keyfile.write((const char*)&k,w<=6?4:8);}
    U j=index(b,a);
    if(w==7&&i>j)return;
    S total=S(P[i])+P[j];need(total>0,"aggregate");
    low=min(low,total);
    __int128 margin=__int128(total)*base-side(a,b)-side(b,a);
    if(margin<=0){cerr<<"violating "<<a<<" "<<b<<endl;fail("nonpositive margin");}
    if(margin<gap){gap=margin;l=a;r=b;}
 });
 if(argc==4){keyfile.close();need(bool(keyfile),"write keys");}
 cout<<"{\"w\":"<<w<<",\"n\":"<<set.size()<<",\"neg\":"<<neg<<",\"min_H\":"<<low
     <<",\"denominator\":"<<base<<",\"min_slack\":"<<show(gap)<<",\"row\":["<<l<<","<<r<<"]}"<<endl;
}
#endif
