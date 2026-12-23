// Converts the two read-only input arrays into Lean literals. These are
// untrusted witnesses. In particular, all address suggestions are rechecked.
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <array>
#include <algorithm>
using namespace std;
using U=uint64_t;
static void need(bool b,const char* why){if(!b)throw runtime_error(why);}

struct Pages{
    string stem,ns;
    U count=0;
    ofstream out;
    static constexpr U page=8192, per=page*256;
    Pages(const string& label,const string& part):stem(label+part),ns("Grid91."+label){}
    static void digits(U x,unsigned n,char*&p){
        need(x < (U(1)<<(6*n)),"overflow");
        while(n){
            char c=char(48+((x>>(6*(--n)))&63));
            if(c=='\\') *p++=c;
            *p++=c;
        }
    }
    void emit(const char* data,size_t len){
        if(count%per==0){
            if(count)finish();
            string mod=stem+to_string(count/per);
            out.open(mod+".lean",ios::binary);need(bool(out),"open module");
            out<<"module\npublic import Init\n@[expose] public section\nnamespace "<<ns
              <<"\ndef "<<mod<<" : Array String := #[\n";
        }
        if(count%page==0){
            if(count%per)out<<"\",\n";
            out.put('"');
        }
        out.write(data,len); ++count;
    }
    void index(U i){
        char buf[10];char* p=buf;
        digits(i,5,p);emit(buf,p-buf);
    }
    void finish(){
        out<<"\"\n]\nend "<<ns<<"\n";out.close();need(bool(out),"flush");
    }
};
int main(int argc,char**argv){
    need(argc==6 && endian::native==endian::little,"label width rows keys columns");
    string label=argv[1];need(label=="F4"||label=="R8","label");
    int w=stoi(argv[2]);U n=stoull(argv[3]),m=1;
    need((w==3 || w==7) && n && n<(U(1)<<30),"dimensions");
    for(int i=0;i<w;++i)m*=6;
    ifstream keys(argv[4],ios::binary),cols(argv[5],ios::binary);
    need(bool(keys)&&bool(cols),"inputs");
    Pages a(label,"Rows"),d(label,"Hints");
    U last=0,negative=0;
    int32_t lo=0,hi=0;
    for(U i=0;i<n;i++){
        U key=0;array<int32_t,5> v;
        keys.read(reinterpret_cast<char*>(&key),w==7?8:4);
        cols.read(reinterpret_cast<char*>(v.data()),20);
        need(bool(keys)&&bool(cols),"short input");
        U x=key/m,y=key%m,k=(x/6*3+x%3)*m+y;
        need(x<m && x%6<3 && (!i||last<k),"numbering");
        last=k;
        while(d.count<=k/256)d.index(i);
        char buf[62]; char* p=buf;
        Pages::digits(k,6,p);
        for(auto value:v){
            lo=min(lo,value);hi=max(hi,value);negative+=value<0;
            Pages::digits(U(int64_t(value)+(1<<29)),5,p);
        }
        a.emit(buf,p-buf);
    }
    while(d.count<(m*m/2+255)/256+1)d.index(n);
    a.finish();d.finish();
    need(keys.peek()==EOF && cols.peek()==EOF,"extra bytes");
    cout<<"{\"rows\":"<<n<<",\"negative\":"<<negative<<",\"min\":"<<lo
        <<",\"max\":"<<hi<<",\"last_key\":"<<last<<",\"directory\":"<<d.count<<"}\n";
}
