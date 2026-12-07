"""Enumerate all factorizations k^4+1=(d*u^2+1)(d*v^2+1),
1 <= u <= v <= limit, gcd(u,v)=1. Python 3, no dependencies."""
import argparse
from math import gcd, isqrt


def scan(limit):
    ratios = offsets = integral_d = 0
    factorizations = []
    for v in range(1, limit + 1):
        for u in range(1, v + 1):
            if gcd(u, v) != 1:
                continue
            ratios += 1
            s = u*u + v*v
            t = 2*u*v
            max_h = (s-1)//t
            offsets += max_h
            for h in range(1, max_h+1):
                d, r = divmod(h*h, s-t*h)
                if r:
                    continue
                integral_d += 1
                k2 = u*v*d+h
                k = isqrt(k2)
                if k*k != k2:
                    continue
                p, q = 1+d*u*u, 1+d*v*v
                assert p*q == k**4+1 and p > 1 and q > 1
                factorizations.append((u,v,d,k,p,q,pow(3,k**4,p*q)))
    print('limit ratios offsets integral_d:', limit, ratios, offsets, integral_d)
    print('factorizations:', len(factorizations))
    for row in factorizations:
        print('u v d k p q residue:', *row)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--limit', type=int, default=2000)
    scan(parser.parse_args().limit)
