"""Test the finite triangular sum on actual words. No transition or state routine is imported.
Exhaustive for lengths i,j >= w, i+j <= 2w+depth+1, including the last layer."""
from itertools import product
from collections import Counter
import gzip,json,sys
from math import lcm
from fractions import Fraction
from pathlib import Path
from functools import cache
from hashlib import sha256

def require(value):
    if not value:raise RuntimeError('triangle identity')

def audit(prefix,depth,keyfile=None,columns=None):
    obj=json.loads(Path(prefix+'.json').read_bytes());width=obj['w']+int(columns is not None)
    if columns is not None:require(keyfile is not None)
    g=obj['scale'];x=Fraction(obj['x'],g);t=Fraction(obj['t'],g)
    z=[Fraction(a,g) for a in obj['z']]
    supports=[i for i in range(2**(width+1)) if i&1 and i.bit_count()%2==0]
    # Chronological words. Define a separate exact price for each whole string.
    @cache
    def price(word):
        value=x**len(word)
        for p in range(width,len(word)):
            for mask,v in zip(supports,z):
                s=0
                for r in range(mask.bit_length()):
                    if mask>>r&1:s^=word[p-r]
                value*=1/v if s else v
        return value
    upper=width+depth+1
    words={i:list(product(range(2),repeat=i)) for i in range(width,upper+1)}
    for i in range(width,upper):
        for word in words[i]:
            require(price(word+(0,))*price(word+(1,))==(x*price(word))**2)
    def state(xword,yword):
        i=len(xword);j=len(yword)
        tab=[[r+c for c in range(j+1)] for r in range(i+1)]
        for a,xx in enumerate(xword,1):
            for b,yy in enumerate(yword,1):
                tab[a][b]=min(tab[a-1][b]+1,tab[a][b-1]+1,tab[a-1][b-1]+(xx^yy))
        def key(flip):
            u=v=0
            for k in range(width):
                u+=(6**k)*(1+3*(xword[i-k-1]^flip)+tab[i-k-1][j]-tab[i-k][j])
                v+=(6**k)*(1+3*(yword[j-k-1]^flip)+tab[i][j-k-1]-tab[i][j-k])
            return (u,v)
        return key(xword[-1]),key(yword[-1])[::-1],tab[i][j]
    items={};keys=set()
    for m in range(2*width,2*width+depth+2):
        for i in range(width,m-width+1):
            j=m-i
            for a,b in product(words[i],words[j]):
                s,r,d=state(a,b)
                keys.update((s,r))
                items[a,b]=(s,r,d)
    vec={}
    if keyfile:
        from mmap import mmap,ACCESS_READ
        from bisect import bisect_left
        with open(keyfile,'rb') as f, open(columns or prefix+'.bin','rb') as m:
            with mmap(f.fileno(),0,access=ACCESS_READ) as raw, mmap(m.fileno(),0,access=ACCESS_READ) as pot:
                size=6**obj['w']
                a=memoryview(raw).cast('I' if obj['w']<=6 else 'Q')
                try:
                    n=20 if columns is not None else obj['bytes'];require(len(pot)==n*len(a))
                    for u,v in keys:
                        k=(u%size)*size+v%size
                        j=bisect_left(a,k)
                        require(a[j]==k)
                        lo=j*n;hi=lo+n
                        if columns is not None:
                            q=(u//size+3*int(v%6>=3))%6
                            lo+=4*(2 if q==5 else q);hi=lo+4
                        vec[u,v]=int.from_bytes(pot[lo:hi],byteorder='little',signed=True)
                finally:a.release()
    else:
        with gzip.open(prefix+'.txt.gz','rt') as f:
            for line in f:
                u,v,y=map(int,line.split())
                if (u,v) in keys:vec[u,v]=y
    require(set(vec)==keys)
    # A common denominator at each fixed length makes summation purely integral.
    ph={i:lcm(*(price(w).denominator for w in words[i])) for i in words}
    pn={w:int(price(w)*ph[i]) for i in words for w in words[i]}
    T={};R={};L={};D=Counter();B=Counter()
    ends=2*width+depth+1;checked=0
    low=None
    den=1
    for k in ph.values():den=lcm(den,k)
    for (a,b),(s,r,d) in reversed(items.items()):
        i,j=len(a),len(b);m=i+j
        fac=pn[a]*(den//ph[i])*pn[b]*(den//ph[j])*t.numerator**d*t.denominator**(upper-d)*2**(ends-m)
        require(vec[s]+vec[r]>0)
        left=vec[s]*fac;right=vec[r]*fac
        L[a,b]=left;R[a,b]=right
        D[m]+=left+right
        B[m]+=(i==width)*left+(j==width)*right
        if m<ends:
            y=left+right-sum(L[a+(h,),b]+R[a,b+(h,)] for h in (0,1))
            require(y>0);checked+=1
            if low is None or y<low:low=y
            T[m]=T.get(m,0)+y
    for m in T:require(D[m]-D[m+1]+B[m+1]==T[m])
    require(sum(T.values())+D[ends]==sum(B.values()))
    return dict(w=width,max_total=ends,states_sampled=len(keys),all_pairs=len(items),
                local_rows=checked,layers=len(T),identity=True,price_pairing=True,strict=True,
                smallest_numerator_hash=sha256(str(low).encode()).hexdigest())
if __name__=='__main__':print(json.dumps(audit(sys.argv[1],int(sys.argv[2]),*sys.argv[3:]),indent=2))
