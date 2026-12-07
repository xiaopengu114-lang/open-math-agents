"""Check the integral-point tables and their pullbacks. Python 3.8+.

With SageMath installed, 'sage -python family_check.py --sage' also
recomputes the integral points. The standard Python mode takes table
completeness from LMFDB and checks all substitutions by integer arithmetic.
"""
import argparse
from math import isqrt, prod


# Each entry records one representative per pair P, -P on the given model.
# Coefficients are a3, a4, a6 in y^2 + a3*y = x^3 + a4*x + a6.
TABLES = [
    ("88.a1", (0, -4, 4), [(-2, 2), (0, 2), (1, 1), (2, 2),
                           (6, 14), (8, 22), (310, 5458)], 14),
    ("37.a1", (1, -1, 0), [(-1, 0), (0, 0), (1, 0), (2, 2), (6, 14)], 10),
    ("640.e2", (0, -2, 4), [(-2, 0), (0, 2), (3, 5), (240, 3718)], 7),
]


def offset_triple(c, d):
    assert c > d and (c*c-1) % d == 0
    return c + (c*c-1)//d, c+d, c


def check_tables(recompute):
    points = {}
    for name, (a3, a4, a6), reps, count in TABLES:
        full = {(x, z) for x, y in reps for z in (y, -a3-y)}
        assert len(full) == count
        assert all(y*y+a3*y == x**3+a4*x+a6 for x, y in full)
        if recompute:
            from sage.all import EllipticCurve, QQ, proof
            proof.all(True)
            curve = EllipticCurve(QQ, [0, 0, a3, a4, a6])
            calculated = curve.integral_points(both_signs=True)
            assert {(int(p[0]), int(p[1])) for p in calculated} == full
        points[name] = full
    return points


def check_families(points):
    for d, name, scale in [(1, "88.a1", 4), (2, "37.a1", 2)]:
        matches = set()
        for x, y in points[name]:
            if x % scale or x < 2*scale:
                continue
            k = x//scale
            if d == 1 and (y+2) % 4:
                continue
            u = (y+2)//4 if d == 1 else y+1
            # Solve r(r+d) = u for r > d.
            if u <= 0:
                continue
            root = isqrt(d*d+4*u)
            r = (root-d)//2
            if r <= d or r*(r+d) != u or (r*r-1) % d:
                continue
            t = offset_triple(r, d)
            balanced = (2*k+1, 2*k-1, k)
            assert t == balanced and t[0]*t[1]+1 == t[2]*(t[0]+t[1])
            matches.add((t, prod(t)))
        expected = ((5, 3, 2), 30) if d == 1 else ((7, 5, 3), 105)
        assert matches == {expected}
        print(f"balanced / offset {d}: {expected}")
    for x, _ in points["640.e2"]:
        if x < 30 or (x+2) % 2:
            continue
        z = isqrt((x+2)//2)
        assert 2*z*z-2 != x or z % 2 == 1
    print("offset 1 / offset 2: no common product")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--sage", action="store_true", help="recompute integral points")
    check_families(check_tables(cli.parse_args().sage))
