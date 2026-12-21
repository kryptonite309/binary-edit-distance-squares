"""Verify the entire table using outward rounding, then compute the exact minimum.
Run with a newly generated press.cpp graph, or use the graph digests of a checked replay."""
from pathlib import Path
from fractions import Fraction as F
from math import prod
from hashlib import sha256,file_digest
import sys,subprocess,json,struct

def need(a,message):
    if not a:raise ValueError(message)
def digest(file):
    with open(file,'rb') as f:return file_digest(f,'sha256').hexdigest()

def replay(exe,graph,conf,vec):
    data=Path(conf).read_bytes()
    obj=json.loads(data)
    w=obj['w'];p,q=obj['threshold']
    scale=obj['scale'];a=obj['x'];b=obj['t'];z=obj['z'];size=obj.get('bytes',3)
    need(all(type(x)==int and x>0 for x in (w,p,q,scale,a,b,size,*z)),'nonpositive price')
    need(2<=w<=7 and b<scale<a and 1<=size<=4 and len(z)<=1<<(w-1),'parameters')
    need(a**(2*q)*b**p>scale**(2*q+p),'power')
    need(a*b*prod(max(scale,v) for v in z)<scale**2*prod(min(scale,v) for v in z),'geometric tail')
    h=w-1 if len(z)<=1<<(w-2) else w
    bits=60-8*size;D=1<<bits
    need(bits>=26,'precision')
    spec=[f'{w} {h} {size} {bits}']
    masks=[x for x in range(2<<h) if x%2==1 and x.bit_count()%2==0]
    exact=[]
    for j in range(2<<h):
        up=a;down=2*scale
        for u,m in zip(z,masks):
            if (m&j).bit_count()&1:up*=scale;down*=u
            else:up*=u;down*=scale
        for t,v in ((scale,b),(1,1),(b,scale)):
            r=up*t;s=down*v
            need(r<=s,'coefficient')
            exact.append(F(r,s))
            spec.append(f'{D*r//s} {(D*r+s-1)//s}')
    lines=subprocess.run([exe,graph,vec],input=('\n'.join(spec)+'\n').encode(),
                         stdout=subprocess.PIPE,check=True).stdout.splitlines()
    n,k,m,neg,minH,gap,M,least=map(int,lines[0].split())
    need(len(lines)>1 and gap>0 and minH>0,'no positive gap')
    need(Path(vec).stat().st_size==size*n,'length')
    with open(graph+'.grp','rb') as g,open(vec,'rb') as vf:
        def P(i):
            need(0<=i<n,'index bound')
            vf.seek(i*size);v=vf.read(size);need(len(v)==size,'read value')
            return int.from_bytes(v,'little',signed=True)
        def Q(c):
            need(n<=c<n+k,'group bound')
            g.seek((c-n)*32);row=struct.unpack('<8I',g.read(32))
            val=[P(t//3)*exact[6*row[6]+(j//3)*3+t%3] for j,t in enumerate(row[:6])]
            return max(val[i]+val[3+j] for i in range(3) for j in range(3) if abs(i-j)<=1)
        best=None;point=None;seen=False
        for line in lines[1:]:
            i,j,c,d,s=map(int,line.split())
            x=P(i)+P(j)-Q(c)-Q(d)
            need(gap<=s<=gap+4*M and s<=x*D<=s+4*M,'interval check')
            if i==least and s==gap:seen=True
            if best is None or x<best:best=x;point=i
    need(seen and best>0,'argmin')
    return dict(w=w,h=h,n=n,groups=k,pairs=m,neg=neg,min_H=minH,power=True,boundary=True,threshold=[p,q],
                bits=bits,rounded_gap=gap,max_magnitude=M,band_pairs=len(lines)-1,
                exact_numerator=best.numerator,exact_denominator=best.denominator,
                lower_at_43_bits=best.numerator*(1<<43)//best.denominator,index=point,
                prices_sha256=sha256(data).hexdigest(),potential_sha256=digest(vec),
                graph_sha256={suffix:digest(graph+'.'+suffix) for suffix in ('meta','pair','grp')})
if __name__=='__main__':print(json.dumps(replay(*sys.argv[1:]),indent=2))
