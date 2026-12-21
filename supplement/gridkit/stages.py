"""Cold C++20 replay with resumable, content-checked stages. Linux / Python 3.11+."""
from pathlib import Path
import hashlib,json,sys,subprocess,os,time,shutil,datetime,resource
def sha(p):
    with open(p,'rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def need(ok,msg):
    if not ok:raise ValueError(msg)
def read(p):return json.loads(Path(p).read_bytes())
def emit(p,obj):
    p=Path(p)
    f=p.with_suffix('.tmp')
    f.write_text(json.dumps(obj,indent=2,sort_keys=True)+'\n')
    f.replace(p)
def main():
    d=Path.cwd()
    m=read('manifest.json')
    w,h=m['width'],m['history']
    src=m['sources']
    args=[sys.executable,'-IB']
    os.environ.update(TMPDIR=str(d),HOME=str(d),OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1')
    need(sys.byteorder=='little' and sys.version_info>=(3,11),'little endian, Python 3.11+')
    pinned={'manifest.json':sha('manifest.json'),'stages.py':sha('stages.py')}
    for k,v in src.items():
        f={'price':'cell.json','payload':'input'}.get(k,'ref-'+k+'.json')
        need(sha(f)==v['sha256'] and os.stat(f).st_size==v['bytes'],k)
        pinned[f]=v['sha256']
    for p in sorted(d.glob('*.cpp'))+sorted(d.glob('*.py')):pinned[p.name]=sha(p)
    os.makedirs('receipts',exist_ok=True)
    if Path('receipts/lock.json').exists():need(read('receipts/lock.json')==pinned,'changed inputs on resume')
    emit('receipts/lock.json',pinned)
    def step(tag,cmd,outputs,jsonout=False):
        rec=Path('receipts')/(tag+'.stage.json')
        if rec.exists():
            x=read(rec)
            need(x['command']==cmd and all(Path(f).is_file() and sha(f)==h for f,h in x['artifacts'].items()),'checkpoint mismatch '+tag)
            print('REUSED',tag,flush=True)
            return
        print(datetime.datetime.now().astimezone().isoformat(),'START',tag,cmd,flush=True)
        start=time.monotonic()
        for f in outputs:
            a=Path(f)
            need(a.parent==Path('.') and a.name not in pinned,'unsafe output')
            if a.exists():a.unlink()
        temp=Path('receipts')/(tag+'.stdout')
        with temp.open('wb') as f:
            subprocess.run(cmd,check=True,stdout=f)
        if jsonout:
            expected=Path('ref-'+tag+'.json')
            need(temp.read_bytes()==expected.read_bytes(),'receipt mismatch '+tag)
            shutil.copyfile(temp,rec.parent/(tag+'.json'))
        else:print(temp.read_text()[-750:],flush=True)
        x=dict(command=cmd,seconds=round(time.monotonic()-start,3),
               cumulative_child_peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
               disk_bytes=sum(p.stat().st_size for p in d.iterdir() if p.is_file()),
               artifacts={f:sha(f) for f in outputs},stdout_sha256=sha(temp))
        emit(rec,x)
        print('PASS',tag,x['seconds'],'s',x['cumulative_child_peak_kib'],'KiB high water',x['disk_bytes'],'bytes on disk',flush=True)
    for name in ['press','rect','bracket']+(['codec'] if 'codec' in src else []):
        step('compile-'+name,['g++','-std=c++20','-O3','-Wall','-Wextra',name+'.cpp','-o',name],[name])
    step('square',['./press',str(w),str(h),'graph','square.keys'],['graph.meta','graph.grp','graph.pair','graph.up','square.keys'])
    b=read('ref-bracket.json')
    for suffix,fp in b['graph_sha256'].items():
        need(sha('graph.'+suffix)==fp,'fresh graph '+suffix)
    if 'codec' in src:
        step('parent',['./rect',str(w-1),'previous.keys'],['previous.keys'])
        step('order',['./codec','order',str(w-1),'0','previous.keys','previous.order'],['previous.order'])
        step('child',['./codec','child','previous.order','graph.up','order'],['order'])
        step('codec',args+['codec.py','unpack','./codec','order','input','cell.bin'],['cell.bin'],True)
    elif not Path('cell.bin').exists():os.link('input','cell.bin')
    need(sha('cell.bin')==m['potential_sha256'] and os.stat('cell.bin').st_size==m['raw_bytes'],'decoded vector')
    step('bracket',args+['bracket.py','./bracket','graph','cell.json','cell.bin'],[],True)
    a=read('ref-rect.json')
    step('rect',args+['rect.py','./rect','cell.json','cell.bin',str(a['denominator'].bit_length()-1),'rect.keys'],['rect.keys'],True)
    step('sequence',['cmp','square.keys','rect.keys'],[])
    width=4 if w<=6 else 8
    need(os.stat('rect.keys').st_size==m['rows']*width,'key count')
    with open('rect.keys','rb') as f:
        f.seek(width*b['index'])
        pair=list(divmod(int.from_bytes(f.read(width),'little'),6**w))
        need(pair==a['row'],'argmin')
    if 'triangle' in src:
        step('triangle',args+['triangles.py','cell',str(read('ref-triangle.json')['layers']-1),'rect.keys'],[],True)
    if 'rational' in src:
        step('rational',args+['rational.py','cell.json','cell.bin','./press'],[],True)
    for k in set(src)-{'price','payload'}:
        need(sha(Path('receipts')/(k+'.json'))==src[k]['sha256'],'result digest '+k)
    keys=sha('rect.keys')
    need(keys==sha('square.keys'),'state sequence')
    if 'rational' in src:need(keys==read('ref-rational.json')['keys_sha256'],'reference sequence')
    emit('receipts/result.json',dict(id=m['id'],method=m['method'],manifest_sha256=sha('manifest.json'),
        files=pinned,receipts={k:src[k]['sha256'] for k in sorted(src) if k not in ('price','payload')},
        decoded_sha256=sha('cell.bin'),ordered_keys_sha256=keys,minimum_row=pair,rows=m['rows'],
        key_bytes=width,internal_replay=True,human_review=False,external_review=False,lean_included=False))
    print('DONE',m['id'],pair,keys,flush=True)
if __name__=='__main__':main()
