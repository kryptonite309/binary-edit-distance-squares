"""Read only the pinned publisher ZIP and extract the two unchanged inputs for a private build."""
from pathlib import Path
import zipfile,hashlib,sys
folder=Path(__file__).resolve().parent/'audit/CPC_Macro'
expected={
    'cpc.cls':'f953a7b5196179ead6ae49a8723299ebf86e8556b60529d50130524e88d47f8e',
    'cpclike.bst':'59e9883c41f8d1cec0930f7e5b7697ffb018dd78c1137c09081796246f494b83'}
def check(p):
    if hashlib.sha256(p.read_bytes()).hexdigest()!='3c23eb8713e1c8faac9c7030e97ffda05d85bcabdaf151a094a59ddc2703e328':
        raise ValueError('publisher file differs from the pinned ZIP')
    with zipfile.ZipFile(p) as z:
        for name,digest in expected.items():
            data=z.read('CPC_Macro/'+name)
            if hashlib.sha256(data).hexdigest()!=digest:raise ValueError(name)
            folder.mkdir(exist_ok=True,parents=True)
            f=folder/name
            if f.exists() and f.read_bytes()!=data:raise ValueError('changed existing file '+name)
            if not f.exists():f.write_bytes(data)
            print('Verified',name,digest)
if __name__=='__main__':check(Path(sys.argv[1]))
