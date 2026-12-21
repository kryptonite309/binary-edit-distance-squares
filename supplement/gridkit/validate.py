"""Offline, fail-closed checks for an instance. Uses rational arithmetic throughout."""
from pathlib import Path
from fractions import Fraction as F
from math import prod,gcd
import hashlib,sys,json,re
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))
def read(p):return json.loads(Path(p).read_bytes())
def need(ok,msg):
    if not ok:raise ValueError(msg)
def sha(p):
    with open(p,'rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
shared=('id','method','width','history','p','q','relation','rows','prices_sha256','potential_sha256','packed_sha256')
def identity(m):
    need(re.fullmatch(r'cell[5-7][4-6][a-z]*',m['id']) and m['method']=='grid' and m['relation']=='>','identity')
    for key in ('width','history','p','q','rows','raw_bytes'):
        need(type(m[key]) is int and m[key]>0,'integer '+key)
    w,h=m['width'],m['history']
    need(m['id'][4:6]==str(w)+str(h) and h==w-1 and w<=7 and gcd(m['p'],m['q'])==1,'unsupported width or fraction')
    for k in shared[-3:]:need(re.fullmatch('[0-9a-f]{64}',m[k]),'fingerprint '+k)
    need(m['raw_bytes']==3*m['rows'],'i24')
    need(m['lean_status']=='lean/instances/'+m['id']+'/status.json','Lean route')
    need(m['external_checks']=='release/gridkit/evidence/'+m['id']+'/result.json','evidence route')
def same(a,b):
    for k in shared:
        need(k in b and type(a[k])==type(b[k]) and a[k]==b[k],'identity mismatch '+k)
def exact(m,docs):
    identity(m)
    s,a,b=docs['price'],docs['rect'],docs['bracket']
    w,h,n=m['width'],m['history'],m['rows']
    p,q=m['p'],m['q']
    vals=[s['scale'],s['x'],s['t'],*s['z']]
    need(all(type(i) is int and i>0 for i in vals) and len(s['z'])==1<<(h-1),'price dimensions')
    need(s.get('bytes',3)==3 and b['h']==h,'encoding')
    for t in (s,a,b):
        need(t['w']==w and t['threshold']==[p,q] and all(type(v) is int for v in t['threshold']),'threshold')
    scale,x,t,*z=vals
    need(t<scale<x and pow(x,2*q)*pow(t,p)>pow(scale,2*q+p),'strict power')
    K=prod(F(max(v,scale),min(v,scale)) for v in z)
    need(x*t*K<scale**2,'geometric boundary')
    need(m['sources']['price']['sha256']==m['prices_sha256'],'price digest')
    vec=m['sources']['payload']
    need(m['packed_sha256']==vec['sha256'],'payload digest')
    if 'codec' in docs:
        c=docs['codec']
        need(m['format']=='delta-i24-zlib' and c['packed_sha256']==m['packed_sha256'] and
             c['raw_sha256']==m['potential_sha256'] and c['packed_bytes']==vec['bytes'] and
             c['raw_bytes']==3*n and re.fullmatch('[a-f0-9]{64}',c['order_sha256']),'codec')
    else:
        need(m['format']=='i24' and vec['bytes']==3*n and m['packed_sha256']==m['potential_sha256'],'raw input')
    for v in (a,b):
        need(v['n']==n and v['power'] is True and v['boundary'] is True,'dimensions')
        for k in ('prices_sha256','potential_sha256'):need(v[k]==m[k],'mixed '+k)
    need(a['vector_bytes']==3*n and a['neg']==b['neg'] and 0<=a['neg']<n and a['min_H']==b['min_H']>0,'counts')
    need(3*n<2**32 and n+b['groups']<2**31 and 0<b['groups']<=n and n<=2*b['pairs']<=2*n,'index bounds')
    need(0<=b['index']<n and len(a['row'])==2 and all(0<=i<6**w for i in a['row']) and a['row'][0]%6<3,'minimum')
    den=a['denominator'];M=b['max_magnitude']
    need(den==1<<(den.bit_length()-1) and 2**16<=den<=2**57 and 0<M<=2**23 and b['bits']==36,'arithmetic')
    gap=F(b['exact_numerator'],b['exact_denominator'])
    for lo,D in [(a['min_slack'],den),(b['rounded_gap'],1<<b['bits'])]:
        need(0<lo<=gap*D<=lo+4*M,'rounding band')
    need(b['lower_at_43_bits']==(gap*2**43)//1 and 1<=b['band_pairs']<=b['pairs'],'reporting scale')
    if 'triangle' in docs:
        u=docs['triangle'];L=u['layers']
        need(u['w']==w and all(u[k] is True for k in ['identity','price_pairing','strict']),'short words')
        need(L>0 and u['max_total']==2*w+L and u['all_pairs']==sum((r+1)*2**(2*w+r) for r in range(L+1))
             and u['local_rows']==u['all_pairs']-(L+1)*2**(2*w+L),'triangle size')
    if 'rational' in docs:
        r=docs['rational']
        for k in ['w','n','neg','h','groups','pairs','min_H','prices_sha256','potential_sha256','threshold','power','boundary','lower_at_43_bits']:
            need(r[k]==b[k],'rational '+k)
        need(F(r['min_slack'],r['denominator'])==gap and r['row']==a['row'],'rational minimum')
    return gap
def load_case(id,live=False,replayed=False,folder=None):
    need(re.fullmatch('cell[5-7][4-6][a-z]*',id),'case name')
    base=folder or root.parent/'instances'
    f=base/(id+'.json')
    m=read(f)
    need(m['id']==id,'file named incorrectly')
    identity(m)
    s=id[4:]
    paths={'price':'search/cert/'+id+'.json','payload':'search/cert/'+id+('.dz' if m['format']=='delta-i24-zlib' else '.i24' if m['width']==5 else '.bin')}
    for k in ['rect','bracket']+(['codec'] if m['format']=='delta-i24-zlib' else [])+(['triangle'] if m['width']>=6 else [])+(['rational'] if m['width']<=6 else []):
        paths[k]='search/results/'+k+s+'.json'
    need(set(m['sources'])==set(paths),'missing receipt')
    docs={}
    for k,path in paths.items():
        a=m['sources'][k]
        need(a['path']==path,'source mismatch '+k)
        def verify(b):
            need(b.stat().st_size==a['bytes'] and sha(b)==a['sha256'],'snapshot digest '+k)
        if live:verify(root.parents[1]/path)
        if k!='payload':
            b=base/id/Path(path).name
            verify(b);docs[k]=read(b)
    exact(m,docs)
    if replayed:
        e=root/'evidence'/id
        out=read(e/'result.json')
        need(out['id']==id and out['manifest_sha256']==sha(f) and out['rows']==m['rows'] and
             out['internal_replay'] is True and out['decoded_sha256']==m['potential_sha256'] and
             out['minimum_row']==docs['rect']['row'],'replay identity')
        for k in set(docs)-{'price'}:
            need(out['receipts'][k]==m['sources'][k]['sha256']==sha(e/(k+'.json')),'not replayed: '+k)
        for path in [root/'stages.py',*(root/'check').glob('*.cpp'),*(root/'check').glob('*.py')]:
            need(sha(path)==out['files'][path.name],'checker revision '+path.name)
        need(out['files']['input']==m['packed_sha256'] and out['files']['cell.json']==m['prices_sha256'],'replay input')
        need(read(e/'square.stage.json')['artifacts']['square.keys']==out['ordered_keys_sha256']==read(e/'rect.stage.json')['artifacts']['rect.keys'],'ordered keys')
    return m,docs
if __name__=='__main__':
    for name in sys.argv[1:]:
        m,d=load_case(name,True,True)
        print(name,m['rows'],'passed')
