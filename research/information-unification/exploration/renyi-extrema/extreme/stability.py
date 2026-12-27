"""Generate a stricter, localized version of the slack certificate in a temporary directory."""
import shlex,subprocess,tempfile
from pathlib import Path
src=Path(__file__).resolve().parents[1]/'unequal'
def change(s,a,b):
    if s.count(a)!=1: raise RuntimeError(a)
    return s.replace(a,b)
with tempfile.TemporaryDirectory() as root:
    root=Path(root)
    p=change((src/'pair.cpp').read_text(),'I(6994731)/100000','I(6994730712)/100000000')
    (root/'pair.cpp').write_text(p)
    s=(src/'slack.cpp').read_text()
    s=change(s,'10000000000.','1000000000000.')
    s=change(s,'m=min(m,test.l);','''if(s.r<=74||s.l>=89||t.r<=74||t.l>=89)
            test=test-I(3)/100000*(I(x)-2)*(I(y)-2);
        m=min(m,test.l);''')
    s=change(s,'20,50,110','20,50,74,89,110')
    s=change(change(s,'i<10','i<12'),'j<10','j<12')
    (root/'slack.cpp').write_text(s)
    t=(src/'tail.cpp').read_text()
    t=change(t,'-N;\n        sat=I(17)','-N-I(3)/100000;\n        sat=I(17)')
    (root/'tail.cpp').write_text(t)
    for name in ('slack','tail'):
        opts=shlex.split(subprocess.check_output(['pkg-config','--cflags','--libs','mpfr','gmp'],text=True))
        subprocess.run(['c++','-std=c++17','-DTIGHT_SLACK','-Wall','-O2','-fno-fast-math','-ffp-contract=off',name+'.cpp',*opts,'-o','check'],cwd=root,check=True)
        subprocess.run([str(root/'check')],cwd=root,check=True)
