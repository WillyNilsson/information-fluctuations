from pathlib import Path
import tempfile,subprocess,shlex,sys
def sub(s,a,b):
    if s.count(a)!=1:raise RuntimeError(a)
    return s.replace(a,b)
base=Path(__file__).resolve().parents[1]
flags=shlex.split(subprocess.check_output(['pkg-config','--cflags','--libs','mpfr','gmp'],text=True))
def price_check():
    with tempfile.TemporaryDirectory() as d:
        r=Path(d)
        (r/'low').mkdir()
        (r/'support-check.cpp').write_bytes((base/'support-check.cpp').read_bytes())
        src=r/'low/extra.cpp'
        src.write_text(sub((base/'low/extra.cpp').read_text(),'cap=b/423-I(56)/10000','cap=I(1604)/10000-I(56)/10000'))
        subprocess.run(['c++','-std=c++17','-O2','-Wall','-Wextra','-ffp-contract=off','-fno-fast-math',str(src),*flags,'-o',str(r/'check')],check=True)
        subprocess.run([r/'check'],check=True)

def extend(n,seq):
    with tempfile.TemporaryDirectory() as d:
        r=Path(d)
        for folder in ('unequal','low','extreme'):
            target=r/folder
            target.mkdir()
            for src in (base/folder).glob('*.cpp'):
                a=src.read_text()
                if src.name=='pair.cpp':
                    a=sub(a,'I k=424','I k='+str(n))
                if src.name=='extend.cpp':
                    a=sub(a,'69.94,69.955','B.l-.007,B.r+.007')
                if src.name=='ends.cpp':
                    a=a.replace('420',str(n-4)).replace('426',str(n+2)).replace('419',str(n-5))
                    a=sub(a,'clipCap({24,220});','center();clipCap({24,220});')
                if src.name=='local.cpp':
                    a=sub(a,'b0/423','b0/'+str(n-1))
                if src.name=='tail.cpp':
                    a=sub(a,'*423/','*'+str(n-1)+'/')
                (target/src.name).write_text(a)
        for name in seq:
            path=r/('low' if name=='local' else 'unequal' if name=='tail' else 'extreme')/(name+'.cpp')
            run=['c++','-std=c++17','-O2','-Wall','-Wextra','-ffp-contract=off','-fno-fast-math',str(path),*flags,'-o',str(r/'check')]
            subprocess.run(run,check=True)
            out=subprocess.run([r/'check'],capture_output=True,text=True)
            print(n,name,out.returncode, *out.stdout.splitlines()[-(3 if name=='ends' else 1):],out.stderr.strip(),flush=True)
            out.check_returncode()
if __name__=='__main__':
    if not sys.argv[1:]: price_check()
    for n in (list(map(int,sys.argv[1:])) or list(range(425,429))):
        if not 425<=n<=428: raise ValueError(n)
        extend(n,('ends','local','tail','extend','smallprice','signed'))


