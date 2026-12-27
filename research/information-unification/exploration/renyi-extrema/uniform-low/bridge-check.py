"""Light independent interface checks for the all-low proofs on 50 <= k <= 422."""
from fractions import Fraction as Q
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / 'all-d'))
from crossover import hi, lo, require

def lines(rel):
    return (root / rel).read_text().splitlines()


def quadratic_min(a, b, d, x, y):
    require(x <= y)
    vals = [d + t * (b + t * a) for t in (x, y)]
    if a > 0 and x < -b / (2 * a) < y:
        vals.append(d - b * b / (4 * a))
    return min(vals)


def mass(C, D, n, e, start, end, sign, emax, target):
    # p <= (C + n*t)/(D + e*t), t=abs(s0), s0=sign*t.
    require(min(D+e*start, D+e*end)>0)
    require(quadratic_min(sign*n, emax*e-2*n+sign*C, emax*D-2*C, start, end)>0)
    if target is None:
        return
    L, M, N, T = map(Q,target.split())
    require(min(M+T*start, M+T*end)>0)
    require(quadratic_min(N*e-n*T, L*e+D*N-C*T-n*M, D*L-C*M, start, end)>=0)


witness = {int(row[0]): tuple(Q(int(v), 10**9) for v in row[1:3])
           for text in lines("uniform-small/all.log") if (row := text.split()) and row[0].isdigit()}
coeff = {}
for text in lines("uniform-sub/settings.tsv")[1:]:
    first, last, m, c, *_ = map(int, text.split())
    for k in range(first, last+1):
        require(k not in coeff)
        coeff[k] = (Q(c,100), Q(m,1000))
sub = {}
for text in lines("uniform-sub/replay.log"):
    if not text or not text[0].isdigit():
        continue
    row=text.split()
    require(len(row)==9 and all(Q(x)>0 for x in row[2:]))
    sub[int(row[0])] = Q(int(row[1]),10**9)
require(sorted(sub)==sorted(coeff)==list(range(220,423)))

seen = set()
massbands = [(54,375,293),(59,295,270),(64,280,245),(69,280,230),(99,395,201),
             (126,250,190),(172,290,170),(184,330,158),(219,370,151)]
for file in ("fifty-pair", "seventy-pair", "hundred-pair", "small-pair", "pair"):
    for txt in lines("uniform-bridge/"+file+".log"):
        if not txt.startswith("PARAM "):
            continue
        row=txt.split()
        k=int(row[1])
        require(k not in seen)
        seen.add(k)
        XL, XH, bL, bH, cL, cH = (Q(int(v),10**6) for v in row[2:])
        K, KH = witness[k]
        require(bL<=K-2<=KH-2<=bH and cL<=(K-2)/k<=(KH-2)/k<=cH)
        # The crossing events and the centered square are disjoint.
        tier, center = map(Q, ("13.8 .75" if k<70 else "15 .75" if k<220 else "18 .625").split())
        require(tier < center*XL)
        last_charge = 17 if k<70 else 22 if k<130 else 24 if k<220 else 28
        require(last_charge < Q(".995")*XL)
        if k>=220:
            require(sub[k]==K and K/(k+1)>Q(".165"))
            C, eta = coeff[k]
            pos=".72 6.15 1.30 .16"
            neg=".72 6.15 -.10 1.04"
            emax=Q(".32")
            n=Q("1.33")
        else:
            c, m=next((c,m) for hi_k,c,m in massbands if k<=hi_k)
            C, eta=Q(c,1000),Q(m,1000)
            n=Q(1)
            if k<70:
                pos,neg,emax=".375 3.9 1 -.293",None,Q(".36")
            elif k<100:
                pos,neg,emax=".395 3.742 1 -.201",".395 3.742 -.10 1",Q(".401")
            elif k<130:
                pos,neg,emax=".29 4.4 1 -.19",".29 4.4 -.10 1",Q(".30")
            else:
                pos,neg,emax=None,".75 5 -.10 1",Q(".38")
        D=C+eta*K
        mass(C,D,n,n-1-eta,Q(int(k<70)),Q(2),1,emax,pos)
        if k>=70:
            mass(C,D,Q("-.10"),Q(".90")+eta,Q(0),10*C,-1,emax,neg)
require(sorted(seen)==list(range(50,423)))
print("PASS 373 witness and pressure interfaces, crossing cuts and central charge intervals")

# In the bridge variants, certify the constant scale bound independently.
for s, z, target in [(17, "2.95", ".108"),(20,"3.2",".108"),(23,"3.35",".108"),
                     (30,"3.74",".108"),(21,"3.2",".108"),(28,"3.6",".108"),
                     (38,"4",".108"),("15.8","2.86",".110"),(19,"3.1",".110")]:
    s,z,target=Q(s),Q(z),Q(target)
    require(s*(z+1-lo(z*s))<1)
    require(2*hi(z*s)<s)
    require((1-2/s)/(z*(lo(z*s)-1))<target)
# Bounds for negative first arguments on k >= 220.
e=Q("2.718")
c=Q(".165")
require(hi(e)<1)
for M,T in [((2*e-1)/e**2,".13"),(2*(e-1)/e**2,".31"),(Q(".25"),".60"),(Q(".20"),".67")]:
    require(Q(".94")-Q(".47")**2*M/c>Q(T))
require(Q(".47")**2/(2*c*e**2)<Q(".1"))
# Large s bounds in the subcomparison.
for L,T in [("9.65",".71"),("12.69",".53")]:
    require(1/(c*(Q(L)-Q("1.05")))<Q(T))
print("PASS scale constants, negative-axis offsets and two large-s constants")
