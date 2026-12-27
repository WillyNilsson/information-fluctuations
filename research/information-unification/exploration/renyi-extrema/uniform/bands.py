"""Close the intervals between parameter nodes. Run from any directory."""
from pathlib import Path
import tempfile, shlex, subprocess, sys
from fractions import Fraction as Q
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'all-d'))
from crossover import require, lo, hi
rows=[list(map(int,l.split())) for l in (root/'bands.tsv').read_text().splitlines() if l.strip()]
require(rows[0][0]==428 and rows[-1][1]==22027)
require(hi(22027)<Q(10001,1000) and lo(428)>6)
require(lo(22027)>10)
require(1/428**2+(2*hi(428)+Q('.5'))/428<Q('.03'))
require(1/Q('.97')+2*((2*hi(428)-Q('1.5'))/428+Q(2,428**2))/Q('.97')**2<Q('1.12'))
out=[]
for i,(a,b,th,step,A,T) in enumerate(rows):
    require(a<b and 0<=th<=5000 and 0<step<=450 and 0<A<=1000 and T>0)
    require(not i or a==rows[i-1][1])
    n=a
    while True:
        out.append((n,th,step,A,T,a))
        if n==b:break
        m=min(b,n+n*step//10000)
        require(n<m and Q(m-n,n)<=Q(step,10000))
        require(Q(m,n)<=Q(1045,1000))
        n=m
with tempfile.TemporaryDirectory() as place:
    dest=Path(place)/'band'
    opts=shlex.split(subprocess.check_output(['pkg-config','--cflags','--libs','mpfr','gmp'],text=True))
    subprocess.run(['c++','-std=c++17','-Wall','-Wextra','-pedantic','-O2','-fno-fast-math',
        '-ffp-contract=off',str(root/'band.cpp'),*opts,'-o',str(dest)],check=True)
    data=''.join(' '.join(map(str,z))+'\n' for z in out)
    pages=subprocess.run([dest],input=data,stdout=subprocess.PIPE,text=True)
    print(pages.stdout,end='')
    pages.check_returncode()
    answers=pages.stdout.splitlines()
    require(len(answers)==len(out))
    for line,row in zip(answers,out):
        require(tuple(map(int,line.split()[1:10:2]))==row[:5])
print('All',len(rows),'bands with',len(out),'endpoint uses passed.')

