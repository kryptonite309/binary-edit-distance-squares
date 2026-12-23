#!/usr/bin/env python3
"""Run with lake env python3 -IB replay.py --width 4 --work /new/scratch
Use --width 8 --keys <keys> --columns <eq7m.cols> for the full proof.
"""
from pathlib import Path
import argparse,concurrent.futures,datetime,fcntl,hashlib,json,os,re,shutil,subprocess,time
root=Path(__file__).resolve().parent
def need(b,msg):
    if not b:raise RuntimeError(msg)
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')
def info(*a):print(now(),*a,flush=True)
def save(path,obj):
    p=path.with_suffix('.tmp')
    p.write_text(json.dumps(obj,indent=2)+'\n');p.replace(path)
def check():
    count=0
    for line in (root/'SHA256SUMS').read_text().splitlines():
        h,f=line.split('  ',1)
        file=(root/f).resolve()
        need(root in file.parents and digest(file)==h,'source mismatch '+f);count+=1
    for sub in ['small','large']:
        folder=root/sub
        c=json.loads((folder/'layout.json').read_text())
        need(digest(folder/'price.json')==c['price_sha256'] and digest(root/'writer.cpp')==c['writer_sha256'],'recipe')
        n=0
        for i in range(c['parts']):
            f=folder/(c['label']+'Part'+str(i)+'.lean')
            a,b=map(int,re.search(r'k.sectionOK (\d+) (\d+)',f.read_text()).groups())
            need(a==n and b>0,'interval mismatch');n+=b
        need(n==c['rows'],'incomplete intervals')
    info('sources and interval manifests',count,'PASS')
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--check',action='store_true')
    ap.add_argument('--width',type=int,choices=(4,8))
    ap.add_argument('--work',type=Path)
    ap.add_argument('--keys',type=Path)
    ap.add_argument('--columns',type=Path)
    ap.add_argument('--jobs',type=int,choices=range(1,17),default=2)
    a=ap.parse_args()
    check()
    if a.check:return
    need(a.width and a.work,'supply --width and --work')
    big=a.width==8
    folder=root/('large' if big else 'small')
    c=json.loads((folder/'layout.json').read_text())
    label=c['label']
    if big:need(a.keys and a.columns,'supply --keys and --columns')
    keys=(a.keys if big else folder/'keys').resolve()
    cols=(a.columns if big else folder/'eq3.cols').resolve()
    need(digest(keys)==c['key_sha256'] and digest(cols)==c['column_sha256'],'wrong input table')
    need('version 4.36.0,' in subprocess.check_output(['lean','--version'],text=True),'Lean version')
    lp=os.environ.get('LEAN_PATH','')
    need(lp,'run through lake env')
    libs=[str(Path(p).resolve()) for p in lp.split(os.pathsep) if p]
    mathlibs=[Path(p).parents[2] for p in libs if (Path(p)/'Mathlib').is_dir()]
    need(len(mathlibs)==1,'Mathlib path')
    expected=next(d['rev'] for d in json.loads((root/'lake-manifest.json').read_text())['packages'] if d['name']=='mathlib')
    got=subprocess.check_output(['git','-C',mathlibs[0],'rev-parse','HEAD'],text=True).strip()
    need(got==expected,'Mathlib revision')
    d=a.work.resolve()
    need(d!=root and root not in d.parents,'choose a separate work directory')
    d.mkdir(parents=True,exist_ok=True)
    status=d/'run.json'
    need(status.exists() or not any(d.iterdir()),'work directory must be empty or contain a previous run')
    handle=(d/'.lock').open('ab')
    fcntl.flock(handle,fcntl.LOCK_EX|fcntl.LOCK_NB)
    identity=dict(width=a.width,source=digest(root/'SHA256SUMS'),mathlib=expected,
                  tools={t:digest(Path(shutil.which(t))) for t in ['lean','leanc','g++']})
    rec=json.loads(status.read_text()) if status.exists() else dict(identity=identity,start=now(),pages={},proofs={})
    need(rec['identity']==identity,'changed sources or tools, use a new directory')
    rec.update(status='running',jobs=a.jobs,updated=now());save(status,rec)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(d),*libs]),LEAN_NUM_THREADS='1',MALLOC_ARENA_MAX='2',TMPDIR=str(d))
    def run(name,cmd):
        log=d/(name+'.log')
        t=time.monotonic()
        with log.open('wb') as f:
            proc=subprocess.run(cmd,cwd=d,env=env,stdin=subprocess.DEVNULL,stdout=f,stderr=subprocess.STDOUT)
        need(not proc.returncode,name+' failed, see '+str(log))
        return dict(seconds=round(time.monotonic()-t,3),log=digest(log))
    def copy(p):
        shutil.copyfile(p,d/p.name)
    def lean(m,plugin=False,emit=False):
        args=['lean','-j1','-DwarningAsError=true','-o',m+'.olean']
        if plugin:args.append('--plugin='+str(d/'libEngine91.so'))
        if emit:args+=['-c',m+'.c']
        r=run(m,args+[m+'.lean'])
        msg=(d/(m+'.log')).read_text()
        need('sorryAx' not in msg and 'error:' not in msg,m)
        r.update(source=digest(d/(m+'.lean')),olean=digest(d/(m+'.olean')))
        return r
    def phase(tag,names,fn):
        def job(m):
            old=rec[tag].get(m)
            if old:
                need(old['source']==digest(d/(m+'.lean')) and old['olean']==digest(d/(m+'.olean')) and
                     old['log']==digest(d/(m+'.log')),'changed compiled object '+m)
                return old
            return fn(m)
        with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
            fs={pool.submit(job,m):m for m in names}
            try:
                for i,f in enumerate(concurrent.futures.as_completed(fs),1):
                    rec[tag][fs[f]]=f.result();rec['updated']=now();save(status,rec)
                    if i==len(fs) or i%5==0:info(tag,i,'/',len(fs))
            except BaseException:
                for f in fs:f.cancel()
                raise
    try:
        for m in 'Engine91 Problem91 Base91 Mirror91 Extend91 Scores91 Margin91 Reflections91 Cover91 Packed91 Theory91 Finish91'.split():
            copy(root/'proof'/(m+'.lean'))
            lean(m,emit=m=='Engine91')
            if m=='Engine91':
                run('native-library',['leanc','-DLEAN_EXPORTING','-O3','-fPIC','-shared','Engine91.c','-o','libEngine91.so'])
        info('theory built')
        if not rec.get('packed'):
            if big:need(shutil.disk_usage(d).free>50*2**30,'need 50 GiB of free scratch for the Lean stage')
            run('writer-build',['g++','-std=c++20','-O3','-Wall','-Wextra','-Werror',root/'writer.cpp','-o','writer'])
            run('writer',['./writer',label,str(c['width']),str(c['rows']),keys,cols])
            rec['packed']=True;save(status,rec)
        def page(m):
            need(digest(d/(m+'.lean'))==c['pages'][m],'wrong page '+m)
            return lean(m)
        phase('pages',list(c['pages']),page)
        for m,expected_hash in c['gates'].items():
            need(digest(folder/(m+'.lean'))==expected_hash,m)
            copy(folder/(m+'.lean'))
        rec['data']=lean(label+'Data')
        rec['start_check']=lean(label+'Start',plugin=True)
        msg=(d/(label+'Start.log')).read_text()
        first=(root/'expected'/(label+'Start.log')).read_text().splitlines()[0]
        need('controls=4 passed' in first and first in msg,'witness/control mismatch')
        def gate(m):
            r=lean(m,plugin=True)
            msg=(d/(m+'.log')).read_text()
            need(msg.count('native_decide.ax_')==1,m+' proof dependency')
            return r
        phase('proofs',[label+'Part'+str(i) for i in range(c['parts'])],gate)
        final=label+'Final'
        rec['final']=lean(final)
        msg=(d/(final+'.log')).read_text()
        expected={f'Grid91.{label}.initial._native.native_decide.ax_1_1'} | {
            f'Grid91.{label}.checked{i}._native.native_decide.ax_1_1' for i in range(c['parts'])}
        z=re.search(r"lower' depends on axioms:\s*\[([^\]]*)\]",msg,re.S)
        need(z and set(re.split(r',\s*',z[1].strip()))==expected|{'propext','Quot.sound','Classical.choice'},'dependency mismatch')
        rec.update(status='passed',updated=now(),rows=c['rows'],native_decisions=len(expected))
        save(status,rec)
        info('PASS',f'Grid91.{label}.lower','rows',c['rows'],'native decisions',len(expected))
    except BaseException as exc:
        rec.update(status='paused',updated=now(),error=str(exc)[:500])
        save(status,rec)
        raise
if __name__=='__main__':main()
