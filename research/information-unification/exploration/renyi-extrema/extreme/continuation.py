"""Interpolate the 423-column exclusion to a band of larger alphabets."""
import shlex,subprocess,tempfile,sys
from fractions import Fraction as Q
from pathlib import Path
src=Path(__file__).resolve().parents[1]/'unequal'
sys.path.insert(0,str(src.parent/'all-d'))
from crossover import require,lo,hi,pot
def eps(n):return Q(12,100000)*(n-423)
nodes=(424,427,433,443,457,477,503,535,550)
for a,b in zip(nodes,nodes[1:]):
    for n in (a,b):
        z=pot(n+1)[1]-2
        require(n*eps(n)/(z*(z-eps(n)))>Q('1.10')*(b-a)**2/(8*a*a))
require(lo(424)>6 and hi(550)<7 and Q(1,424**2)+2*hi(424)/424<Q('.03'))
require(1/Q('.97')+4*hi(424)/424/Q('.97')**2<Q('1.10'))
for n in range(424,551):
    T=n*lo(n)
    U=n*hi(n)
    prev=(n-1)**2/(n*lo(n)-n+1)-2
    require((T-1-2*hi(U)-prev)/(U*hi(U)-U+1)-prev/T>Q('.1'))
print('Chord and deletion bounds passed for k=424 through 550.',flush=True)
def change(s,a,b):
    if s.count(a)!=1: raise RuntimeError(a)
    return s.replace(a,b)
with tempfile.TemporaryDirectory() as root:
    root=Path(root)
    p=(src/'pair.cpp').read_text()
    (root/'pair.cpp').write_text(p)
    t=(src/'tail.cpp').read_text()
    t=change(t,'#include "pair.cpp"','')
    t=change(t,'*423/','*r/')
    t=change(t,'int main()', 'int tail()')
    t=change(t,'checks,spare);','checks,spare);return 0;')
    s=(src/'slack.cpp').read_text()
    s=change(s,'#include "pair.cpp"','#include "pair.cpp"\n'+t)
    s=change(s,'int main(){','int gridTest(){')
    s=s.rstrip()[:-1]+'''    return 0;
}
int main(){
    for(double n:{'''+','.join(map(str,nodes))+'''}){
        r=I(n);k=r+1;
        B=(r-1/r)/ln(r)-12*(r-423)/100000;
        b0=B-2;c0=b0/r;c=B/k;
        printf("k=%.0f\u005cn",n);
        leaves=checks=splitcount=0;
        spare=margin=vmin2=1;
        memo2.clear();
        tail();gridTest();
    }
}
'''
    (root/'band.cpp').write_text(s)
    opts=shlex.split(subprocess.check_output(['pkg-config','--cflags','--libs','mpfr','gmp'],text=True))
    subprocess.run(['c++','-std=c++17','-Wall','-O2','-fno-fast-math','-ffp-contract=off','band.cpp',*opts,'-o','band'],cwd=root,check=True)
    subprocess.run([str(root/'band')],cwd=root,check=True)
