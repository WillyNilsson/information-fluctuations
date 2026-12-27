#!/usr/bin/env python3
"""Directed constants and optional replay for the low-capacity estimates in d=426,...,429."""
import argparse
from fractions import Fraction as F
from pathlib import Path
import re
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
root=here.parents[1]
sys.path.insert(0,str(root/"all-d"))
from crossover import pot, lo

def bounds():
    sigma=F(".0001")
    gamma=F(".13786")
    eps=F("5e-8")
    def b(n):
        low,up=pot(n+1)
        return low-2,up-2
    def reduced(n):
        return b(n)[1]-F(".00012")*(n-423)
    for k in range(424,428):
        y=F(k-424,3)
        w=(1-y)*424/reduced(424)+y*427/reduced(427)
        u=(1-y)*reduced(424)+y*reduced(427)
        z=b(k)[0]
        assert k/(z-sigma)<w and z-sigma>u
        assert z-b(k-1)[1]>gamma
        n=k+1
        assert n*n/(lo(n+1)*(n+1)-n)+12*eps<F("84.33")
        assert b(k)[1]+F(".027")<F("68.6")
        assert b(k)[0]-11*eps>F("67.94734")
        print("k",k,"chord gains",float(z-k/w),float(z-u),"per-step gap",float(z-b(k-1)[1]))
    assert 8/(9*gamma**2)+4/(9*gamma)<50
    assert F("84.33")+F(".067")*F("6.501")<85
    assert F("84.33")-2+F(".21")<83
    assert F(".37")+F(".73")*F(".063")<F(".42")
    print("neighbor rational checks passed",flush=True)

class Collect:
    """Collect the full output of the unchanged comparison binaries."""
    def run(self,*args,**kwargs):
        out=subprocess.run(*args,**kwargs)
        if kwargs.get("capture_output"):
            self.output.append(out.stdout)
        return out

def replay():
    sys.path.insert(0,str(root/"low"))
    import neighbors
    collect=Collect()
    neighbors.subprocess=collect
    subprocess.run([sys.executable,"-B",str(root/"extreme/continuation.py")],check=True)
    subprocess.run([sys.executable,"-B",str(root/"low/margins.py")],check=True)
    neighbors.price_check()
    seq=("ends","local","tail","extend","smallprice","signed")
    for n in range(425,429):
        collect.output=[]
        neighbors.extend(n,seq)
        assert len(collect.output)==len(seq)
        for tag,out in zip(seq,collect.output):
            if tag not in ("extend","smallprice","signed"):
                continue
            pairs=re.findall(r"^from ([0-9.]+):.*?margin ([.0-9e+-]+)",out,re.M)
            assert pairs and any(F(a)==12 for a,b in pairs)
            margin=min(F(b) for a,b in pairs if tag!="extend" or F(a)<=12)
            print(n,tag,"lower slab margin",float(margin),flush=True)
            assert margin>F("2.9e-6")
    print("All neighbor comparisons passed.",flush=True)

if __name__=="__main__":
    if not __debug__: sys.exit("Run without -O")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs",action="store_true")
    args=parser.parse_args()
    bounds()
    if args.inputs:
        tempfile.tempdir=str(here)
        replay()
