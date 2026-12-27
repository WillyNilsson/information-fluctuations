"""Check the exact table side conditions and completeness of saved replay logs."""
from fractions import Fraction
from pathlib import Path
import math
import re

base = Path(__file__).resolve().parent


def require(condition, what):
    if not condition:
        raise ValueError(what)


def lines(name):
    return (base / name).read_text().splitlines()


def tables():
    rows = []
    for line in lines("slabs.hpp"):
        if re.fullmatch(r"\s*\{[0-9, ]+\},?", line):
            rows.append([Fraction(int(x), 1000) for x in re.findall(r"\d+", line)])
    require(len(rows) == 5, "slab count")
    end = 0
    for i, row in enumerate(rows):
        (l, h, y, m, R, d, x, q, cap, reg, z0, z25, z35, z50, z75, wz, w) = row
        require(l == end and l < h, "closed coverage")
        end = h
        if not i:
            require(y == 0, "empty first slab")
            continue
        require(0 < R <= cap < l and cap < h*q/(1+q), "mass bounds")
        require(0 < y <= 1 and 0 < m < Fraction(1, 4), "retained domain")
        require(0 < d < y*y and 4*d > R*R, "retained interpolation")
        require(d*d < 3*d*y*y + R*y**3, "partner concavity")
        require(z0 >= z25 >= z35 >= z50 >= z75 >= 0, "ordered allowances")
        require(2*z50 >= cap-R and z75 >= Fraction(35, 100)*(cap-R),
                "deficit allowances")
        require(min(reg, wz, w) >= cap-R, "value allowances")
        require(R + reg <= Fraction(21, 100), "regular price bound")
    require(end == Fraction(3, 4), "coverage endpoint")
    print("PASS exact side conditions")


def scalar(name):
    log = lines(name)
    require(log[-1] == "PASS repeated-owner domain and pressure bounds", name)
    rows = [re.fullmatch(r"PASS ([a-z ]+), (\d+) leaves, depth (\d+), (\d+) root brackets", line)
            for line in log if line.startswith("PASS ")][:-1]
    require(all(rows), name)
    require([row[1] for row in rows] == ["repeat"] +
            (["repeat", "weak price", "regular price"] + ["secant"]*8)*4, name)
    print(f"PASS {name} with {sum(int(row[2]) for row in rows):,} scalar boxes")


def pairs(name, indices):
    log = iter(lines(name))
    count = [0]*4
    for slab in range(1, 5):
        require(next(log) == "k regular peaks rays mixed peaks weak price_checks regular_margin",
                "pair header")
        for k in indices:
            row = next(log).split()
            require(len(row) == 9 and int(row[0]) == k, "pair order")
            require(math.isfinite(float(row[8])) and float(row[8]) > 0, "pair margin")
            for i, j in enumerate((1, 3, 4, 6)):
                require(int(row[j]) > 0, "pair boxes")
                count[i] += int(row[j])
        require(next(log) == f"PASS signed pair checks, slab {slab}", "pair summary")
    require(next(log, None) is None, "pair trailer")
    print(f"PASS {name} with four slabs and {len(indices)} retained sizes, totals", *count)


def pressure():
    log = lines("count.log")
    require(len(log) == 422, "count log length")
    totals = [0, 0]
    for n, line in enumerate(log, 2):
        hit = re.fullmatch(r"PASS n (\d+), slabs (\d+), depth (\d+), boxes (\d+), calls (\d+), proposals (\d+)", line)
        require(hit and int(hit[1]) == n and int(hit[2]) >= 4 and int(hit[4]) > 0,
                f"count line for {n}")
        totals[0] += int(hit[2])
        totals[1] += int(hit[4])
    print("PASS 422 ordinary row counts with slab and box totals", *totals)


if __name__ == "__main__":
    tables()
    scalar("repeat.log")
    scalar("repeat-mpfr.log")
    pairs("pairs.log", range(1, 423))
    pairs("pairs-sample-mpfr.log", [1, 4, 22, 25, 49, 73, 120, 150, 321, 422])
    pressure()
