// Grow the full DP square by one row and one column. No sparsification.
#include <bits/stdc++.h>
using namespace std;
using I=uint32_t;using K=uint64_t;
void must(bool b){if(!b)throw runtime_error("invariant");}
I pow6(int w){I z=1;while(w--)z*=6;return z;}
double elapsed(){return double(clock())/CLOCKS_PER_SEC;}
struct Rank {
  I cols; vector<K> bits; vector<I> rank;
  Rank(I rows,I cols):cols(cols),bits((K(rows/2)*cols+63)/64){}
  K key(I a,I b)const{return K(a/6*3+a%3)*cols+b;}
  void add(I a,I b){must(a%6<3&&b<cols);auto k=key(a,b);bits[k/64]|=K(1)<<(k%64);}
  I build(){
    rank.resize(bits.size()+1);
    for(K i=0;i<bits.size();++i){
       rank[i+1]=rank[i]+popcount(bits[i]);must(rank[i+1]>=rank[i]);
    }
    return rank.back();
  }
  I index(I a,I b)const{
    K k=key(a,b),m=K(1)<<(k%64);
    must(a%6<3&&(bits[k/64]&m));
    return rank[k/64]+popcount(bits[k/64]&(m-1));
  }
  template<class F> void each(F f)const{
    I i=0;
    for(K r=0;r<bits.size();r++)for(K v=bits[r];v;v&=v-1){
       K k=64*r+countr_zero(v);
       I a=k/cols,b=k%cols;
       f(i++,a/3*6+a%3,b);
    }
    must(i==rank.back());
  }
};
struct Side{I flip=0,hist=0,arm[6]{};int diff[6]{};};
struct Table{
 vector<Side> v;
 Table(int w):v(pow6(w)){
    for(I u=0;u<v.size();u++){
       auto &a=v[u];
       for(int k=w-1;k>=0;k--){
          int b=u/pow6(k)%6;
          a.flip=a.flip*6+(b+3)%6;a.hist=a.hist*2+b/3;
       }
       for(int t=0;t<6;t++){
          int c=t%3-1,y=t/3;
          for(int k=w-1;k>=0;k--){
             int b=u/pow6(k)%6,f=b%3-1;
             int g=min(1,f+min(c+1,int(b/3!=y)));
             int d=f+c-g;must(d>=-1&&d<=1);
             a.arm[t]=a.arm[t]*6+3*(b/3)+1+d;c=g;
          }
          a.diff[t]=c;
       }
    }
 }
};
Rank grow(const Rank *prev,int w){
 I U=pow6(w);Rank out(U,U);
 if(w==1){
    for(int i=0;i<3;i++)for(int j=0;j<6;j++){
       int d=min({i,j%3,j/3});
       out.add(j%3-d,j/3*3+i-d);
    }
 }else{
    Table old(w-1),next(w);
    prev->each([&](I,I a,I b){
       const auto &A=old.v[a],&B=old.v[b];
       for(int u=0;u<6;u++)for(int v=0;v<6;v++){
          int dx=B.diff[u],dy=A.diff[v];
          int e=min({1+dx,1+dy,int(u/3!=v/3)});
          I x=6*A.arm[v]+3*(u/3)+1+dy-e;
          I y=6*B.arm[u]+3*(v/3)+1+dx-e;
          if(u>=3){x=next.v[x].flip;y=next.v[y].flip;}
          out.add(x,y);
       }
    });
 }
 cout<<"w "<<w<<" states "<<out.build()<<" cpu "<<elapsed()<<endl;return out;
}
template<class T>void writeFile(string name,vector<T>const&v){
 ofstream f(name,ios::binary);f.write((const char*)v.data(),v.size()*sizeof(T));f.close();must(bool(f));
}
#ifndef PRESS_LIBRARY
int main(int argc,char**argv){
 must(argc==4||argc==5);int w=stoi(argv[1]),h=stoi(argv[2]);string name=argv[3];must(w>=2&&w<=7&&h>0&&h<=w);
 must(w<=6||h<=6);
 Rank prev=grow(nullptr,1);
 for(int i=2;i<w;i++)prev=grow(&prev,i);
 auto full=grow(&prev,w);
 I U=pow6(w),L=pow6(w-1),M=h==w?U:L,N=full.rank.back();
 if(argc==5){
   ofstream f(argv[4],ios::binary);
   full.each([&](I,I x,I y){K k=K(x)*U+y;f.write((const char*)&k,w<=6?4:8);});
   f.close();must(bool(f));
 }
 Rank groups(M,U);
 full.each([&](I,I x,I y){groups.add(x%M,y);});
 I G=groups.build();Table t(w);
 must(3*K(N)<=UINT32_MAX&&K(N)+G<=INT32_MAX);
 if(name=="count"){
    I same=0;
    full.each([&](I,I a,I b){same+=a==b||a==t.v[b].flip;});
    K base=K(N+same)*8+K(G)*32;
    cout<<"count "<<N<<" "<<G<<" "<<(N+same)/2<<" graph_bytes "<<base<<" old_work_bytes "<<128*K(N+G)
        <<" new_work_bytes "<<20*K(N+G)<<" cpu "<<elapsed()<<endl;return 0;
 }
 auto index=[&](I x,I y){
    if(x%6>=3){x=t.v[x].flip;y=t.v[y].flip;}
    return full.index(x,y);
 };
 // Verify every state truncates to the preceding square and record its index for lifting.
 vector<I> prefix(N);vector<array<I,4>>pairs;pairs.reserve(N/2+100000);
 full.each([&](I i,I x,I y){
    prefix[i]=prev.index(x%L,y%L);I j=index(y,x);
    if(i>j)return;
    I g=groups.index(x%M,y);
    if(y%6>=3){x=t.v[x].flip;y=t.v[y].flip;}
    I b=groups.index(y%M,x);
    pairs.push_back({i,j,N+g,N+b});
 });
 writeFile(name+".up",prefix);writeFile(name+".pair",pairs);
 I count=pairs.size();vector<I>().swap(prefix);vector<array<I,4>>().swap(pairs);
 vector<array<I,8>>rows(G);
 groups.each([&](I k,I x,I y){
    auto&row=rows[k];
    for(int l=0;l<6;l++){
       int d=t.v[y].diff[l];
       I dest=index((6*x+3*(l/3)+1-d)%U,t.v[y].arm[l]);
       row[l]=3*dest+1+d;
    }
    row[6]=t.v[x].hist&((1u<<h)-1);row[7]=0;
 });
 writeFile(name+".grp",rows);
 cout<<"graph "<<N<<" "<<G<<" "<<count<<" cpu "<<elapsed()<<endl;
 ofstream info(name+".meta");
 info<<w<<" "<<h<<" "<<N<<" "<<G<<" "<<count<<" "<<prev.rank.back()<<endl;
}
#endif
