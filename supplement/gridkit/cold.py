"""Stage a release in a private work directory; pass --resume for this work only."""
from pathlib import Path
import os,subprocess,sys,shutil,datetime,platform,re
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))
from stages import need,sha,read,emit
def run(id,work,payload=None,resume=False,record=None):
    need(re.fullmatch('cell[5-7][4-6][a-z]*',id),'id')
    manifest=root.parent/'instances'/(id+'.json')
    m=read(manifest)
    need(m['id']==id and m['method']=='grid' and m['relation']=='>' and m['width']<=7,'identity')
    work=Path(work).resolve()
    if not resume:work.mkdir(parents=True,exist_ok=False)
    need(work.is_dir(),'work dir')
    def put(src,name):
        tgt=work/name
        if tgt.exists():need(sha(tgt)==sha(src),'existing scratch file: '+name)
        else:
            tmp=work/(name+'.part')
            shutil.copyfile(src,tmp)
            tmp.replace(tgt)
    put(manifest,'manifest.json')
    for f in sorted((root/'check').iterdir()):
        if f.suffix in ('.cpp','.py'):put(f,f.name)
    put(root/'stages.py','stages.py')
    for key,s in m['sources'].items():
        path=Path(s['path'])
        need(path.parent.as_posix()==('search/cert' if key in ('price','payload') else 'search/results'),'source')
        if key=='payload':
            f=Path(payload) if payload else root.parents[1]/path
            need(f.name==path.name and f.stem==id,'payload name')
        else:f=manifest.parent/id/path.name
        need(sha(f)==s['sha256'] and f.stat().st_size==s['bytes'],'source bytes '+key)
        put(f,{'price':'cell.json','payload':'input'}.get(key,'ref-'+key+'.json'))
    if record:
        record.mkdir(parents=True,exist_ok=True)
        emit(record/'run.json',dict(id=id,work=str(work),date=datetime.datetime.now().astimezone().isoformat(),
             cpu=sorted(os.sched_getaffinity(0)),python=platform.python_version(),compiler=subprocess.check_output(['g++','-dumpfullversion'],text=True).strip()))
    try:
        subprocess.run([sys.executable,'-IB','stages.py'],cwd=work,check=True)
    finally:
        if record and (work/'receipts').exists():
            for f in (work/'receipts').glob('*.json'):shutil.copyfile(f,record/f.name)
if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('id');p.add_argument('work');p.add_argument('--payload');p.add_argument('--resume',action='store_true');p.add_argument('--record')
    a=p.parse_args()
    run(a.id,a.work,a.payload,a.resume,Path(a.record) if a.record else None)
