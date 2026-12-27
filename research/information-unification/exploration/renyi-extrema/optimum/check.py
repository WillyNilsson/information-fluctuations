"""Finite part of the ternary order-two bound. Python >= 3.10, standard library.
The floating bisection proposes endpoints only. All acceptance tests use integers.
"""
from functools import lru_cache
from pathlib import Path
from math import log
if not __debug__:
    raise RuntimeError("Enable assert statements")

U, W, N, P = 2048, 2**20, 512, 10**7
T, TERMS = 2**90, 27

def ceildiv(a,b):
    return -((-a)//b)

def log12(n,d):
    # Bounds scaled by T on log(n/d) for 1 <= n/d <= 2.
    assert 0<d<=n<=2*d
    a,b=n-d,n+d
    l,h=T*a//b,ceildiv(T*a,b)
    lo=hi=0
    for j in range(TERMS):
        lo+=2*l//(2*j+1)
        hi+=ceildiv(2*h,2*j+1)
        l,h=l*a*a//(b*b),ceildiv(h*a*a,b*b)
    # Twice the tail is at most 2*y^(2*TERMS+1)/(1-y²) <= 3*y^(2*TERMS+1).
    return lo,hi+3*h

L2,H2=log12(2,1)
def ln(n,d):
    assert n>0 and d>0
    k=n.bit_length()-d.bit_length()
    if (n<<max(-k,0)) < (d<<max(k,0)):k-=1
    lo,hi=log12(n<<max(-k,0),d<<max(k,0))
    return lo+min(k*L2,k*H2),hi+max(k*L2,k*H2)

def test(i,w,j,above):
    # Compare e_{i/U}(w/W) with j/N.
    if not i:
        lo=hi=w*w*N-2*W*W*j
    else:
        d=U*W
        n=d+i*w
        assert n>=0
        l,h=ln(n,d) if n else (0,0)
        lo,hi=((n*a-(n-d)*T)*N*U*U-j*T*d*i*i for a in (l,h))
    return lo>=0 if above else hi<=0

def guess(i,j,sign):
    u=i/U
    l,r=0.,4.
    for _ in range(45):
        x=(l+r)/2
        y=1+u*sign*x
        energy=(x*x/2 if not i else (y*log(y)-y+1)/(u*u) if y>0 else 10)
        if energy<j/N:l=x
        else:r=x
    return sign*(l+r)/2

@lru_cache(None)
def endpoint(i,j,kind):
    # kind H for upper bound, L for positive lower bound, M for negative minimum.
    assert 0<=j<=N
    if kind=='M' and i*i*j>=N*U*U:
        w=-(U*W//i)-1
        assert i*w<=-U*W
    elif kind=='M':
        w=int(guess(i,j,-1)*W)-2
        assert w<=0 and (i*w<=-U*W or test(i,w,j,True))
    elif kind=='H':
        w=int(guess(i,j,1)*W)+2
        assert w>=0 and test(i,w,j,True)
    else:
        w=max(0,int(guess(i,j,1)*W)-2)
        assert w>=0 and test(i,w,j,False)
    return w

@lru_cache(None)
def bounds(i,j):
    # scale in [i/U,j/U], cost in [a/N,(a+1)/N].
    return [(endpoint(i,a,'L') if i*i*a>N*U*U else endpoint(i,a+1,'M'),
             endpoint(j,a+1,'H')) for a in range(N)]

def verify():
    rows=[tuple(map(int,line.split())) for line in Path(__file__).with_name('prices.txt').read_text().splitlines()]
    # Verify a rectangular tiling by vertical strips.
    cuts=sorted({0,7680}|{x for row in rows for x in row[:2]})
    for i,j,k,l,a,b in rows:assert 0<=i<j<=7680 and 0<=k<l<=2900
    for x,y in zip(cuts,cuts[1:]):
        z=0
        for k,l in sorted((k,l) for i,j,k,l,a,b in rows if i<=x and y<=j):
            assert k==z
            z=l
        assert z==2900
    assert 2900**2>2*U**2
    worst=0
    for i,j,k,l,a,b in rows:
        for xx,yy in zip(bounds(i,j),reversed(bounds(k,l))):
            assert xx[0]<=xx[1] and yy[0]<=yy[1]
            # q(w)=w²-price*w is convex. Maxima occur at interval endpoints.
            x1,x2=xx
            y1,y2=yy
            val=max(x1*(P*x1-a*W),x2*(P*x2-a*W))+max(y1*(P*y1-b*W),y2*(P*y2-b*W))
            worst=max(worst,val)
    assert 10000*worst < 23223*P*W*W
    print(len(rows),'scale boxes,',N*len(rows),'cost boxes, exact upper bound < 2.3223')
    print('Maximum scaled integer:',worst,'denominator:',P*W*W)
if __name__=='__main__':verify()
