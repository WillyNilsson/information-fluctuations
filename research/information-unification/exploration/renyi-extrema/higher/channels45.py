"""Numerical illustration only. Construct square channels at prescribed
capacities from the two limiting optima, using high-precision decimal arithmetic.
"""
from decimal import Decimal as D, getcontext

getcontext().prec = 100


def require(cond):
    if not cond:
        raise ArithmeticError("channel check failed")


def phi(z):
    return z*z.ln() - z + 1


def low(lam, m):
    r = (-(lam+2)/(m+2)).exp()
    for _ in range(12):
        r -= (2*(r-1)-(2+m)*r.ln()-lam)/(2-(2+m)/r)
    require(0 < r < 1 and abs(2*(r-1)-(2+m)*r.ln()-lam) < D('1e-85'))
    return r


def example(k, H, lam, m, expected):
    H, lam, m, expected = map(D, [H, lam, m, expected])
    B, L = low(lam, m), low(lam, 0)
    a = 1/(phi(H)+(k-1)*phi(B))
    p = (1-L)/(H+(k-1)*B-k*L)
    w = (1-k*a*phi(L)).sqrt()
    rows = [(p, [H if i == j else B for j in range(k)], D(0)) for i in range(k)]
    rows += [((1-k*p)/2, [L]*k, y) for y in (w, -w)]
    limit = sum(prob*(a*sum((x-1)**2 for x in r)+2*y*y) for prob, r, y in rows)
    require(abs(limit-expected) < D('1e-12'))
    print(f"d={k+2}, predicted slope {limit:.13f}, ratios H={H:.9f}, B={B:.9f}, L={L:.9f}")
    for exponent in (4, 8, 16, 24, 32, 48):
        C = D(10)**-exponent
        s = C*(1+C.sqrt().sqrt().sqrt())
        q = [s*a]*k+[s.sqrt(), 1-k*s*a-s.sqrt()]
        channel, prior = [], []

        def divergence(row):
            return sum(x*(x/b).ln() for x, b in zip(row, q))

        for weight, r, y in rows:
            displacement = [s*a*(x-1) for x in r]+[(2*s*q[k]).sqrt()*y]
            displacement.append(-sum(displacement))

            def contract(u):
                return [b+u*x for b, x in zip(q, displacement)]

            left, right = D(0), D(1)
            require(min(contract(right)) > 0 and divergence(contract(right)) > C)
            for _ in range(205):
                theta = (left+right)/2
                if divergence(contract(theta)) > C:
                    right = theta
                else:
                    left = theta
            channel.append(contract(theta))
            prior.append(weight/theta)

        prior = [x/sum(prior) for x in prior]
        require(min(prior) > 0 and abs(sum(prior)-1) < D("1e-90"))
        require(all(min(row)>0 and abs(sum(row)-1)<D("1e-90") for row in channel))
        require(max(abs(divergence(row)/C-1) for row in channel) < D("1e-43"))
        for j, b in enumerate(q):
            require(abs(sum(w*row[j] for w,row in zip(prior,channel))/b-1) < D("1e-85"))
        moment = sum(w*sum(x*x/b for x,b in zip(row,q)) for w,row in zip(prior,channel))
        slope = (moment-1)/C
        print(f"  C=1e-{exponent}  slope={slope:.13f}")
    require(abs(slope-limit)<D("1e-9"))


if __name__ == "__main__":
    example(2, "15.7621137436812", "10.168066705666", "5.019181981323", "2.62816982421582")
    example(3, "17.3985672277453", "11.532634405500", "5.444542231387", "2.91991795664984")
    print("PASS: 12 numerical capacity and marginal tests.")
