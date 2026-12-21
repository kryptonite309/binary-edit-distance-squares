"""Second check. Use simultaneous square expansion and exact common denominators."""
from pathlib import Path
from array import array
from hashlib import sha256
from math import lcm,prod
from fractions import Fraction
import os,sys,struct,subprocess,json,tempfile

def need(a,why):
    if not a: raise ValueError(why)

def check(spec,vec,press,tmp,damage=''):
    need(sys.byteorder=='little' and array('i').itemsize==4,'native format')
    price=Path(spec).read_bytes()
    o=json.loads(price)
    w=o['w'];p,q=o['threshold'];u=o['scale'];a=o['x'];b=o['t'];z=o['z'];size=o.get('bytes',3)
    if damage=='power':a=u+1
    need(all(type(i)==int and i>0 for i in [w,p,q,u,a,b,*z,size]) and 2<=w<=6 and size<=4,'parameters')
    need(0<b<u<a and (a*a)**q*b**p>u**(2*q+p),'strict power')
    need(a*b*prod(max(t,u) for t in z)<u*u*prod(min(t,u) for t in z),'boundary')
    h=w if len(z)>1<<(w-2) else w-1
    masks=[k for k in range(1,2<<h) if k&1 and k.bit_count()%2==0]
    need(len(z)<=len(masks),'price count')
    weights=[]
    for bits in range(1<<h):
        r=Fraction(1,1)
        for m,v in zip(masks,z):
            count=sum((bits>>(k-1))&1 for k in range(1,h+1) if (m>>k)&1)
            r*=Fraction(u,v) if count%2 else Fraction(v,u)
        weights.extend(Fraction(a,2*u)*price*delta for price in [r,1/r]
                       for delta in (Fraction(u,b),1,Fraction(b,u)))
    den=lcm(*(v.denominator for v in weights))
    W=[v.numerator*(den//v.denominator) for v in weights]
    raw=Path(vec).read_bytes()
    if damage=='truncate':raw=raw[:-1]
    prefix=os.path.join(tmp,'full')
    subprocess.run([press,str(w),str(h),prefix,prefix+'.keys'],stdout=sys.stderr,check=True)
    order,history,n,k,pairs,_=map(int,Path(prefix+'.meta').read_text().split())
    need(order==w and history==h and len(raw)==size*n,'dimension')
    if size==3:
        values=array('i',((x|(y<<8))+(v<<16) for x,y,v in struct.iter_unpack('<BBb',raw)))
    else:
        values=array({1:'b',2:'h',4:'i'}[size]);values.frombytes(raw)
    if damage=='negative':
        values[0]=-(1<<(size*8-1))
    keys=array('I')
    with open(prefix+'.keys','rb') as f:keys.fromfile(f,n)
    neg=sum(v<0 for v in values)
    Q=[]
    for i,j,l,m,r,s,c,pad in struct.iter_unpack('<8I',Path(prefix+'.grp').read_bytes()):
        t=6*c
        a0=values[i//3]*W[t+i%3]
        a1=values[j//3]*W[t+j%3]
        a2=values[l//3]*W[t+l%3]
        b0=values[m//3]*W[t+3+m%3]
        b1=values[r//3]*W[t+3+r%3]
        b2=values[s//3]*W[t+3+s%3]
        Q.append(max(a0+b0,a0+b1,a1+b0,a1+b1,a1+b2,a2+b1,a2+b2))
    need(len(Q)==k,'groups')
    seen=bytearray(n);found=0;gap=low=row=None
    for i,j,first,second in struct.iter_unpack('<4I',Path(prefix+'.pair').read_bytes()):
        need(i<=j and not seen[i] and not seen[j] and n<=first<n+k and n<=second<n+k,'indices')
        seen[i]=seen[j]=1;found+=1
        total=values[i]+values[j]
        need(total>0,'aggregate')
        if low is None or total<low:low=total
        margin=total*den-Q[first-n]-Q[second-n]
        need(margin>0,'violation')
        if gap is None or gap>margin:gap=margin;row=divmod(keys[i],6**w)
    need(found==pairs and seen.count(1)==n,'coverage')
    return dict(w=w,n=n,h=h,groups=k,pairs=pairs,neg=neg,min_H=low,threshold=[p,q],
                denominator=den,min_slack=gap,lower_at_43_bits=gap*(1<<43)//den,row=row,
                prices_sha256=sha256(price).hexdigest(),potential_sha256=sha256(raw).hexdigest(),
                keys_sha256=sha256(keys).hexdigest(),boundary=True,power=True)

if __name__=='__main__':
    base=Path.home()/'.cache/ai-research/91a/search'
    base.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory(dir=base) as scratch:
        obj=check(*sys.argv[1:4],scratch,*sys.argv[4:])
        print(json.dumps(obj,indent=2))
