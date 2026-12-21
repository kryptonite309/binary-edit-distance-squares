"""Entry point for the distributed supplement. Only run from a reviewed archive."""
from pathlib import Path
import sys,os,tempfile,argparse,subprocess,json,hashlib
home=Path(__file__).resolve().parent
sys.path.insert(0,str(home/'gridkit'))
from validate import load_case,sha,need,read,same
import cold,spot
from stages import emit
def verify():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('case',choices=['small','main','inspect'])
    p.add_argument('--data',type=Path,help='path to the separate main payload')
    p.add_argument('--work',type=Path,help='new scratch directory on an executable filesystem')
    p.add_argument('--resume',action='store_true',help='reuse hash-checked stages in --work')
    opt=p.parse_args()
    for line in (home/'SHA256SUMS').read_text().splitlines():
        digest,name=line.split('  ',1)
        f=(home/name).resolve()
        need(f.is_relative_to(home) and sha(f)==digest,'bundle file '+name)
    main=read(home/'edition.json')
    id=main['id'] if opt.case!='small' else 'cell54'
    m,docs=load_case(id)
    expected=read(home/'checks'/(id+'.json'))
    same(m,expected)
    if opt.case!='small':same(m,main)
    need(expected['manifest_sha256']==sha(home/'instances'/(id+'.json')),'manifest binding')
    payload=opt.data or home/Path(m['sources']['payload']['path']).name
    if opt.case=='inspect':
        need(sha(payload)==m['packed_sha256'],'external data')
        print('INPUTS ONLY',id,payload.name,'No row proof performed.')
        return
    def compute(d):
        print('working directory:',d,flush=True)
        cold.run(id,d,payload,opt.resume)
        result=read(d/'receipts/result.json')
        need(result['ordered_keys_sha256']==expected['ordered_keys_sha256'],'key sequence')
        observations=json.loads(json.dumps(spot.audit(d)))
        need(observations==expected['spot'],'additional exact row checks')
        emit(d/'receipts/spot.json',observations)
        print('PASS',id,'rows',m['rows'],'minimum',observations['minimizer'])
    if opt.work:compute(opt.work.resolve())
    else:
        need(not opt.resume,'--resume requires --work')
        with tempfile.TemporaryDirectory(prefix='square-') as d:compute(Path(d)/'run')
if __name__=='__main__':verify()
