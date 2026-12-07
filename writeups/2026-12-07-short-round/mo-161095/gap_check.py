"""Exact check of all possible Hikorski product collisions at each given gap.

Usage: python gap_check.py 1 70  (both endpoints inclusive)
The bound c/g <= max(100*h**2, 5*h**3) is proved in result.md.
"""
import argparse
from math import gcd, isqrt


SQUARES_64 = {i*i % 64 for i in range(64)}


def ht_from_sum(z, total):
    """Recover ordered coordinates from a third entry and first-two sum."""
    disc = total*total - 4*(z*total - 1)
    if disc < 0 or disc % 64 not in SQUARES_64:
        return None
    root = isqrt(disc)
    if root*root != disc or (total-root) % 2:
        return None
    a, b = (total+root)//2, (total-root)//2
    if a >= b > z >= 2 and a*b+1 == z*total:
        return (a, b, z)
    return None


def check_gap(h):
    if h < 1:
        raise ValueError("the gap must be positive")
    pairs = sums = 0
    for g in range(1, isqrt(h)+1):
        if h % (g*g):
            continue
        H, L = h//g, h//(g*g)
        for C in range(1, max(100*h**2, 5*h**3)+1):
            c = g*C
            if c < 2 or gcd(C, H) != 1:
                continue
            pairs += 1
            r, R, modulus = c+h, C+H, C*C
            t0 = L*pow(R, -1, modulus)**2 % modulus
            # First t >= 4*r congruent to t0 modulo C**2.
            for t in range(4*r + (t0-4*r) % modulus, r*r+2*r+1, modulus):
                sums += 1
                right = ht_from_sum(r, t)
                if right is None:
                    continue
                numerator = r*r*t-h
                assert numerator % (c*c) == 0
                left = ht_from_sum(c, numerator//(c*c))
                if left:
                    return pairs, sums, (left, right)
    return pairs, sums, None


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("first", type=int, nargs="?", default=1)
    cli.add_argument("last", type=int, nargs="?", default=70)
    args = cli.parse_args()
    if args.last < args.first:
        cli.error("last must be at least first")
    for gap in range(args.first, args.last+1):
        pairs, sums, collision = check_gap(gap)
        print(f"h={gap} pairs={pairs} sums={sums} collision={collision}", flush=True)
        if collision:
            break
