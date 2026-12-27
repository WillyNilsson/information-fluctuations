"""Construct pressure proposals. Each integer is checked by moderate.cpp."""
from bisect import bisect_left
from math import log
from pathlib import Path

here=Path(__file__).parent
N=10**9
targets={}
for line in (here.parent/'uniform-small'/'all.log').read_text().splitlines():
    p=line.split()
    if p and p[0].isdigit():
        targets[int(p[0])]=int(p[1])
nodes={}
with (here/'moderate-nodes.txt').open() as f:
    for s in f:
        k,q,n,th,g=map(int,s.split())
        knots=[tuple(map(int,next(f).split()))for _ in range(n)]
        nodes[k]=(q,th,g,knots)

def transfer(t,k,j):
    if t<3.2:
        return t
    if t<k:
        return 3.2+(t-3.2)*(j-3.2)/(k-3.2)
    return t*j/k
def lookup(t,knots):
    i=bisect_left(knots,(t*N,))
    if i==0:
        return knots[0][1:]
    if i==len(knots):
        return knots[-1][1:]
    a,b=knots[i-1:i+1]
    h=(t*N-a[0])/(b[0]-a[0])
    return tuple((1-h)*a[j]+h*b[j]for j in (1,2,3))
def profile(k):
    if k in nodes:
        return nodes[k]
    q=targets[k]
    K=q/N
    a,_,ga,ta=nodes[max(i for i in nodes if i<k)]
    b,_,gb,tb=nodes[min(i for i in nodes if i>k)]
    h=(q-a)/(b-a)
    g=round((1-h)*ga+h*gb)
    c=K/(k+1)
    w=log(32*K)
    for _ in range(20):
        w=log(32*K*w)-1
    th=c*w-1.215
    grid={2400000000,q,32*q}
    for ref,knots in ((a,ta),(b,tb)):
        for t,*_ in knots:
            if 2400000000<t<31*ref:
                s=transfer(t/N,ref/N,K)
                grid.add(1000*round(10**6*s))
    rows=[]
    for t in sorted(grid):
        pa=lookup(transfer(t/N,K,a/N),ta)
        pb=lookup(transfer(t/N,K,b/N),tb)
        row=[(1-h)*aa+h*bb for aa,bb in zip(pa,pb)]
        for j in (0,1):
            row[j]=min(row[j],th*32*q)
        rows.append((t,*map(round,row)))
    return q,round(th*N),g,rows
for k in range(7,50):
    q,th,g,rows=profile(k)
    print(k,q,len(rows),th,g)
    for row in rows:
        print(*row)
