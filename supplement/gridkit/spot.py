"""Direct local DP audit on selected rows. Invoke on completed cold.py work directory."""
from pathlib import Path
from fractions import Fraction as F
from math import prod
from itertools import product
from bisect import bisect_left
from mmap import mmap,ACCESS_READ
import json,sys,hashlib
def need(test,msg):
    if not test:raise ValueError(msg)
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def mapped(p):
    with p.open('rb') as f:return mmap(f.fileno(),0,access=ACCESS_READ)
def encode(a,b):
    flip=a[0][-1]
    def arm(data):
        letters,cost=data
        digits=[3*(flip^bit)+1+s-t for bit,s,t in zip(letters,cost,cost[1:])]
        need(all(0<=k<6 for k in digits),'bad digit')
        return int(''.join(map(str,digits)),6)
    return arm(a)*6**len(a[0])+arm(b)
def audit(tmp):
    m=json.loads((tmp/'manifest.json').read_bytes())
    ref=json.loads((tmp/'receipts/result.json').read_bytes())
    o=json.loads((tmp/'cell.json').read_bytes())
    r=json.loads((tmp/'ref-bracket.json').read_bytes())
    rounded=json.loads((tmp/'ref-rect.json').read_bytes())
    w=o['w']
    scale=o['scale']
    x,t=F(o['x'],scale),F(o['t'],scale)
    u,v=o['threshold']
    z=[F(v,scale) for v in o['z']]
    K=prod(max(a,1/a) for a in z)
    need(x*t*K<1 and x**(2*v)*t**u>1,'strict scalar tests')
    need(digest(tmp/'rect.keys')==ref['ordered_keys_sha256'] and digest(tmp/'cell.bin')==m['potential_sha256']
         and digest(tmp/'cell.json')==m['prices_sha256'],'input hashes')
    raw=mapped(tmp/'cell.bin')
    order=memoryview(mapped(tmp/'rect.keys')).cast('Q' if w>6 else 'I')
    def value(i):
        return int.from_bytes(raw[3*i:3*i+3],'little',signed=True)
    def find(k):
        i=bisect_left(order,k)
        need(i<len(order) and order[i]==k,'missing state')
        return i
    def decode(n):
        xs=[];ds=[0]
        for _ in range(w):
            n,digit=divmod(n,6)
            xs.append(digit//3)
            ds.append(ds[-1]+digit%3-1)
        return xs[::-1],ds[::-1]
    masks=sorted([sum(2**j for j in range(w) if chosen[j]) for chosen in
                  product(range(2),repeat=w) if chosen[0] and sum(chosen)%2==0])
    need(len(masks)==len(z),'masks')
    base=rounded['denominator']
    def direction(a,b):
        X,A=a
        Y,B=b
        rows={}
        for bit in [0,1]:
            history=(X+[bit])[::-1]
            price=prod(f**((-1)**sum(history[j] for j in range(w) if m>>j&1))
                       for f,m in zip(z,masks))
            for c in [-1,0,1]:
                D=[B[0]+c]
                for j,y in enumerate(Y):
                    D.append(min(D[-1]+1,B[j+1]+1,B[j]+(bit^y)))
                i=find(encode((X[1:]+[bit],A[1:]+[D[-1]]),(Y,D)))
                weight=x*price*t**D[-1]/2
                val=value(i)
                # Round the absolute product error by the sign of the potential.
                lo=weight*base
                ceil=-(-lo//1)
                rows[bit,c]=(val*weight,val*(lo//1 if val<0 else ceil),i,val,D[-1])
        options=[(p,q) for p,q in product([-1,0,1],repeat=2) if abs(p-q)<=1]
        def score(k,p,q):return rows[0,p][k]+rows[1,q][k]
        p,q=max(options,key=lambda pq:score(0,*pq))
        return score(0,p,q),max(score(1,*o) for o in options),[p,q,rows[0,p][2:],rows[1,q][2:]]
    key=rounded['row'][0]*6**w+rounded['row'][1]
    firstneg=next(i for i in range(len(order)) if value(i)<0)
    records=[]
    sample={find(key),firstneg,*(j*(len(order)-1)//256 for j in range(257))}
    for i in sorted(sample):
        l,h=divmod(order[i],6**w)
        a,b=decode(l),decode(h)
        need(encode(a,b)==order[i],'key roundtrip')
        j=find(encode(b,a))
        H=value(i)+value(j)
        left,lr,wl=direction(a,b)
        right,rr,wr=direction(b,a)
        gap=H-left-right
        low=H*base-lr-rr
        need(H>=r['min_H'] and low>=rounded['min_slack'] and
             gap>=F(low,base) and gap>=F(r['exact_numerator'],r['exact_denominator']),'row')
        if order[i]==key:
            need(low==rounded['min_slack'] and gap==F(r['exact_numerator'],r['exact_denominator']),'minimum')
        if i in (find(key),firstneg):
            records.append(dict(arms=[l,h],index=i,swap=j,p=[value(i),value(j)],H=H,
                                scaled_exact_floor=gap*(1<<43)//1,rounded_numerator=low,
                                rounded_denominator=base,optimal_left=wl,optimal_right=wr))
    need(find(key)==r['index'],'index')
    return dict(id=m['id'],minimizer=rounded['row'],sample_size=len(sample),first_negative=firstneg,
        row_examples=records,xtK_lt_one=True,strict_power=True,manifest_sha256=ref['manifest_sha256'],
        rect_checked=True,rational_minimum_checked=True)
if __name__=='__main__':print(json.dumps(audit(Path(sys.argv[1])),indent=2))
