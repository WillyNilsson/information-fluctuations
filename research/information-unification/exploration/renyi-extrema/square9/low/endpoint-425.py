#!/usr/bin/env python3
"""Rational constants for endpoint-425.md and optional single-thread upstream replay."""
import argparse
from fractions import Fraction as F
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
root=here.parents[1]
sys.path.insert(0,str(root/"all-d"))
from crossover import lo, hi

def l(a):
    return lo(F(a))

def u(a):
    return hi(F(a))

def negative(a,b,c):
    assert a<0 and b*b<4*a*c

def auxiliary():
    eps=F('5e-8')
    eta=11*eps
    Bl=(423-F(1,423))/u(423)
    Bu=(423-F(1,423))/l(423)
    assert Bl>F('69.94734628') and Bu<F('69.94734629')
    assert Bl-F('69.947307100')>F('.000039')
    assert Bl-F('69.947307100')-10*eps>F('.000038')
    assert F(424**2)/(425*l(425)-424)+12*eps<F('83.7')
    assert F('.65')+F('.13')*Bl>F('9.74')
    # Correction of the minimum-price argument
    assert (1+eps/F('.000038'))/(1-eps/F('.000038'))<F('1.003')
    assert l(12)>F('3.003')-F('8.012')/14
    assert -u('.366')>F('1.003')
    assert 18*(l(18)-F('3.003'))/(l(18)+F('1.003'))+F('2.366')>F('1.8')
    assert 18-30/l(18)-4+F('.366')>F('3.9')
    assert 34/l(18)<12
    # First mass bounds and their consequences
    assert F('1.27')*10*eps < F('2.8e-6')/4
    assert F('1.27')*12*eps < F('1e-6')
    U=F('.650001')
    a=F('.099999')
    D=F('9.74')
    assert U/a<F('6.501')
    assert U/D<F('.067')
    assert (U+2*F('1.27'))/(D+F('.28'))<F('.32')
    negative(-a,U-2*a-F('.21')*F('1.03'),2*U-F('.21')*D)
    negative(-F('1.27'),2*F('1.27')-U-F('.21')*F('.14'),2*U-F('.21')*D)
    assert (1-F('.067'))**2>F('.86')
    for threshold,price in [('3.7','.718'),('3','1.5'),('3.9','.718'),('1.8','4')]:
        G,L=map(F,(threshold,price))
        p=F('.86')*G*L/(85+L)
        negative(-a,U-a*(1-G)-F('1.03')*p,U*(1-G)-D*p)
    assert F('.52')*F('.000038')/(2+F(2,3)*17)>F('1.27')*eps*(12+F('6.501'))
    # Chord envelope in low/extra.cpp, with b replaced by b-eta only for d0.
    b=F('67.94734')
    assert b<=Bl-2-eta
    lines=[(765,48000),(750,40400),(670,13650),(640,7600),(620,6360),
           (600,5470),(580,4730),(560,4110),(540,3610),(520,3250)]
    src=(root/"low/extra.cpp").read_text()
    assert "Linelines[]={" + ",".join("{%d,%d}"%p for p in lines)+"}" in "".join(src.split())
    T=[90,110,150,200,300,500,700]
    G=[0,3,26,57,107,146,160]
    margins=[]
    for I,J in lines:
        i,j=F(I,1000),F(J,1000)
        assert i<=F('.16')*j
        margins.append(b-88*i)
        for t0,t1,g0,g1 in zip(T,T[1:],G,G[1:]):
            slope=j*(g1-g0)/(1000*(t1-t0))
            value=i-j*g0/1000+slope*(t0-2)
            v=max(t0-2,min(t1-2,value/(2*slope)))
            margins.append(b-v*(value-slope*v))
    assert min(margins)>0
    print("Chord margin",float(min(margins)))
    assert F('.21')+eta<F('.24')
    assert F('83')*F('.0094')*(F('1.21')*F('.0000045')+eta)+F('1.16')*eta<F('.000006')
    assert F('83')*F('.0094')<F('.79')
    assert (Bl-2-F('67.15')-eta)/10>F('.079')
    assert Bu-2+F('.006343')+F('.00003')<68
    assert Bl-2-eta-F('.009')>F('67.93')
    assert F('.37')+F('.73')*F('.063')<F('.42')
    # Transfer from the square channel
    gamma=F('.1379')
    data=(root/"uniform-small/all.log").read_text().splitlines()
    caps={int(r[0]): F(int(r[2]),10**9) for line in data
          if (r:=line.split()) and r[0].isdigit()}
    caps[0]=F(2)
    assert caps[423]<=F('69.947307100')
    gap=min((Bl-caps[i])/(423-i) for i in range(423))
    print("minimum cumulative gap per step",float(gap))
    assert gap>gamma
    assert 8/(9*gamma**2)+4/(9*gamma)<50
    C=F('5e-10')
    assert 14**2>2*93+F(2,3)*14
    assert 14**2/(2*(1-93*C-14*C))<100
    assert F('10.35')**2>100+F(2,3)*F('10.35')
    assert F('10.35')/(1-50*C)<F('10.4')
    assert 43*F('.224')**2>2+F(2,3)*F('.224')
    assert F('.224')+F('10.4')*C<F('.225')
    assert 1+F('10.4')*C+F('.225')<F('1.25')
    assert F('2.5')/(1-50*C)/(1-F('10.4')*C)<F('2.51')
    assert F('10.625')/F('.775')<14
    assert F('13.135')/F('.775')<17
    assert 1/(1-17*C)<1+18*C
    assert F('10.4')**2/(2*(1-F('10.4')*C))<55
    assert 36/(1-14*C)<37
    assert 100*C==eps
    print("425 rational checks passed",flush=True)

def replay():
    flags=shlex.split(subprocess.check_output(["pkg-config","--cflags","--libs","mpfr","gmp"],text=True))
    with tempfile.TemporaryDirectory(dir=here,prefix="endpoint-") as tmp:
        target=str(Path(tmp)/"check")
        for path in ["extreme/extend","extreme/ends","extreme/smallprice","extreme/signed",
                     "unequal/small","support-check","low/charge","low/extra","low/local"]:
            print("checking",path,flush=True)
            subprocess.run(["c++","-std=c++17","-O2","-ffp-contract=off","-fno-fast-math",
                            str(root/(path+".cpp")),*flags,"-o",target],check=True)
            out=subprocess.check_output([target],text=True)
            print(out,end="",flush=True)
            if path in ("extreme/extend","extreme/smallprice","extreme/signed"):
                pairs=re.findall(r"^from ([0-9.]+):.*?margin ([.0-9e+-]+)",out,re.M)
                assert pairs and any(F(a)==12 for a,b in pairs)
                # The ordinary run tests ordered slabs, the other two can mix slab orders.
                margin=min(F(b) for a,b in pairs if path!="extreme/extend" or F(a)<=12)
                assert margin>F('2.9e-6')
                print("lower slab margin",float(margin),flush=True)
    subprocess.run([sys.executable,"-B",str(root/"low/deletion.py")],check=True)
    print("425 upstream comparisons replayed",flush=True)

if __name__=="__main__":
    if not __debug__:
        sys.exit("Run without -O")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs",action="store_true")
    args=parser.parse_args()
    auxiliary()
    if args.inputs:
        replay()
