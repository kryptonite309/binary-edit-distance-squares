"""Stream a delta representation through zlib. No search libraries required."""
import os,sys,zlib,hashlib,subprocess,json
from pathlib import Path
def fingerprint(path):
    with open(path,'rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def run(action,exe,order,src,dst):
    if Path(dst).exists():raise FileExistsError(dst)
    if action=='pack':
        z=zlib.compressobj(6)
        with subprocess.Popen([exe,'pack',order,src],stdout=subprocess.PIPE) as p,open(dst,'xb') as out:
            while b:=p.stdout.read(1<<20):out.write(z.compress(b))
            out.write(z.flush())
            if p.wait():raise ValueError('pack failed')
        raw,packed=src,dst
    elif action=='unpack':
        z=zlib.decompressobj()
        with subprocess.Popen([exe,'unpack',order,dst],stdin=subprocess.PIPE) as p,open(src,'rb') as f:
            with p.stdin:
                while b:=f.read(1<<15):
                    p.stdin.write(z.decompress(b))
                p.stdin.write(z.flush())
            if p.wait() or not z.eof or z.unused_data:raise ValueError('unpack failed')
        raw,packed=dst,src
    else:raise ValueError(action)
    print(json.dumps(dict(order_sha256=fingerprint(order),raw_sha256=fingerprint(raw),
        packed_sha256=fingerprint(packed),raw_bytes=os.stat(raw).st_size,packed_bytes=os.stat(packed).st_size),indent=2))
if __name__=='__main__':run(*sys.argv[1:])
