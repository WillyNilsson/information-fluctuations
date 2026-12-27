"""Cross-check the displayed orderings with the regenerated rational enclosures."""
import sys
from fractions import Fraction as Q
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "all-d"))
from crossover import pot, require


def read_slopes(path):
    bounds = {}
    for row in path.read_text().splitlines():
        p = row.split()
        if p and p[0].isdigit():
            k, l, u = map(int, p[:3])
            require(k not in bounds and 0 < u - l <= 2)
            bounds[k] = (Q(l, 10**9), Q(u, 10**9))
    require(sorted(bounds) == list(range(1, 424)))
    return bounds


def diff(x, y):
    return x[0] - y[1], x[1] - y[0]


def check(bounds):
    g = {k + 2: diff(E, pot(k + 1)) for k, E in bounds.items()}
    require(min(v[0] for d, v in g.items() if d <= 424) > Q(".0001175"))
    require(Q(".00003918") < -g[425][1] <= -g[425][0] < Q(".00003919"))
    require(Q("69.9473462869") < pot(424)[0] < pot(424)[1] < Q("69.9473462870"))
    print("PASS E_(d-2) > B_(d-1) for d = 3..424, reversed at d = 425")
    print("PASS 0.00003918 < B_424 - E_423 < 0.00003919")

    gaps = {k + 2: diff(E, pot(k + 2)) for k, E in bounds.items()}
    require(min((gaps[d][0], d) for d in range(3, 74))[1] == 73)
    require(max((gaps[d][1], d) for d in range(74, 425))[1] == 74)
    require(Q(".000719879") < gaps[73][0] < gaps[73][1] < Q(".000719881"))
    require(Q(".000730482") < -gaps[74][1] < -gaps[74][0] < Q(".000730484"))
    print("PASS E_(d-2) > B_d for d = 3..73, reversed for d = 74..424")
    print("PASS 0.000719879 < E_71 - B_73 < 0.000719881")
    print("PASS 0.000730482 < B_74 - E_72 < 0.000730484")
    print("This second comparison orders witnesses. It supplies no new upper bound.")


if __name__ == "__main__":
    path = (Path(sys.argv[1]) if len(sys.argv) > 1
            else here.parent / "uniform-small" / "all.log")
    check(read_slopes(path))

