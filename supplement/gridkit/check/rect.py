"""Integer comparison: rational price grid and signed compact potentials for rect.cpp."""
import json,sys,struct,hashlib,subprocess,time
from pathlib import Path
from fractions import Fraction as Q

def need(ok):
    if not ok:raise ValueError('invalid certificate or computation')
def replay(exe,spec_file,vec_file,bits=43,keyfile=None):
    bits=int(bits)
    pa=Path(spec_file).read_bytes()
    params=json.loads(pa)
    scale=params['scale'];w=params['w'];p,q=params['threshold'];size=params.get('bytes',3)
    need(all(type(i)==int and i>0 for i in [scale,w,p,q,size,params['x'],params['t'],*params['z']]))
    x=Q(params['x'],scale);t=Q(params['t'],scale)
    need(w<=7 and 0<t<1<x and x**(2*q)*t**p>1)
    masks=[k for k in range(3,2<<w,2) if k.bit_count()%2==0]
    z=[Q(v,scale) for v in params['z']]
    need(len(z)<=len(masks))
    data=bytearray([size,bits])
    for i in range(1<<w):
        both=Q(1)
        for h in [0,1]:
            fac=Q(1)
            for u,m in zip(z,masks):
                fac*=u if (m&(2*i+h)).bit_count()%2==0 else 1/u
            both*=fac
            need(x*t*fac<1)
            for d in (-1,0,1):
                weight=(1<<bits)*x*t**d*fac/2
                lo=weight.numerator//weight.denominator
                hi=-(-weight.numerator//weight.denominator)
                need(0<=lo<=hi<=2<<bits)
                data.extend(struct.pack('<QQ',lo,hi))
        need(both==1)
    dg=hashlib.sha256();length=0
    command=[exe,str(w)]
    if keyfile:
        need(not Path(keyfile).exists())
        command+=['--keys',keyfile]
    with subprocess.Popen(command,stdin=subprocess.PIPE,stdout=subprocess.PIPE) as prog:
        with prog.stdin,open(vec_file,'rb') as f:
            prog.stdin.write(data)
            while chunk:=f.read(1<<21):
                dg.update(chunk);length+=len(chunk)
                prog.stdin.write(chunk)
        result=prog.stdout.read()
        need(prog.wait()==0)
    ans=json.loads(result)
    need(length==size*ans['n'])
    ans.update(prices_sha256=hashlib.sha256(pa).hexdigest(),potential_sha256=dg.hexdigest(),
        power=True,boundary=True,threshold=[p,q],vector_bytes=length)
    return ans
if __name__=='__main__':
    print(json.dumps(replay(*sys.argv[1:]),indent=2))
