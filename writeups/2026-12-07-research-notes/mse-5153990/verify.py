"""Exact checks for MSE 5153990. Requires python-flint 0.9.0."""
from bisect import bisect_right
from collections import Counter
from itertools import product
from math import gcd, isqrt, prod
import argparse
from flint import fmpz, fmpz_poly


def fibonacci(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def factors_for(indices):
    # Factor each multiplicative Fibonacci component just once.
    components = {}
    factors = {}
    for d in range(1, max(indices) + 1):
        if not any(n % d == 0 for n in indices):
            continue
        part = fibonacci(d) // prod(h for j, h in components.items() if d % j == 0)
        components[d] = part
        factors[d] = {int(p): e for p, e in fmpz(part).factor()}
    certified = set()
    for n in indices:
        result = Counter()
        for d, fs in factors.items():
            if n % d == 0:
                result.update(fs)
        if prod(p**e for p, e in result.items()) != fibonacci(n):
            raise ArithmeticError("Incomplete factorization")
        for p in result.keys() - certified:
            if not fmpz(p).is_prime():
                raise ArithmeticError("Nonprime factor")
            certified.add(p)
        yield n, result


def subset_products(blocks, limit):
    values = [1]
    for block in blocks:
        values += [v * block for v in values if v <= limit // block]
    return sorted(values)


def small_primes(bound):
    return [n for n in range(5, bound + 1)
            if all(n % i for i in range(2, isqrt(n) + 1))]


def residue_masks(right, prime, area, scale):
    # A bit is set if its right-hand product is compatible with a root mod p.
    p = prime
    cubics = {(z**3 - z) % p for z in range(p)}
    good = [r for r in range(1, p)
            if (scale * area * pow(r, -4, p)) % p in cubics]
    if len(good) == p - 1:
        return None
    size = (len(right) + 7) // 8
    groups = [bytearray(size) for _ in range(p)]
    for i, value in enumerate(right):
        groups[value % p][i >> 3] |= 1 << (i & 7)
    bits = [int.from_bytes(row, "little") for row in groups]
    masks = [0] * p
    for r in range(1, p):
        inv = pow(r, -1, p)
        for permitted in good:
            masks[r] |= bits[permitted * inv % p]
    return masks


def check_box(blocks, t, n_index):
    # Normalized area A consists of pairwise coprime prime-power blocks.
    A = prod(blocks)
    if A % 6 or A % 5 not in (0, 1, 4):
        return 0
    biggest = max(blocks)
    cap = int(fmpz(16 * A).root(3)) // biggest
    if cap < 1:
        return 0
    rest = sorted(b for b in blocks if b != biggest and b <= cap)
    # Put fewer blocks on the left to amortize bit-mask intersections.
    split = max(0, (len(rest) - 4) // 2)
    left = subset_products(rest[:split], cap)
    right = subset_products(rest[split:], cap)
    count = 0
    for s in (1, 4):
        tables = []
        # Sieve only unit residues, where division by X modulo p is valid.
        # For small boxes an exact polynomial test is cheaper.
        max_prime = 0 if len(left)*len(right) < 100 else min(113, 7 + 4 * (len(left)*len(right)).bit_length())
        for p in small_primes(max_prime):
            if A % p:
                table = residue_masks(right, p, A, s)
                if table is not None:
                    tables.append((p, table))
        for l in left:
            limit = bisect_right(right, cap // l)
            live = (1 << limit) - 1
            h = l * biggest
            for p, table in tables:
                live &= table[h % p]
                if not live:
                    break
            while live:
                bit = live & -live
                live ^= bit
                X = h * right[bit.bit_length() - 1]
                poly = fmpz_poly([-s * (A // X), -X**2, 0, 1])
                count += 1
                for root, _ in poly.roots():
                    Y = abs(int(root))
                    high, low = max(X, Y), min(X, Y)
                    if s == 1:
                        u, v = high, low
                    elif (high - low) % 2 == 0:
                        u, v = (high + low) // 2, (high - low) // 2
                    else:
                        continue
                    if u > v > 0 and u * v * (u-v) * (u+v) == A:
                        a, b, c = t*(u*u-v*v), 2*t*u*v, t*(u*u+v*v)
                        if a*a+b*b != c*c or a*b != 2*t*t*A:
                            raise ArithmeticError("Invalid witness")
                        raise TriangleFound((n_index, a, b, c))
    return count


def check_area(n, factors):
    items = sorted(factors.items())
    tested = 0
    for js in product(*(range(e//2 + 1) for p, e in items)):
        t = prod(p**j for (p, e), j in zip(items, js))
        blocks = [p**(e-2*j) for (p,e),j in zip(items,js) if e > 2*j]
        tested += check_box(blocks, t, n)
    return tested


def self_test():
    # With area below 10000, u^3 <= 2A < 20000, so u < 28.
    reference = set()
    for u in range(2, 28):
        for v in range(1, u):
            if gcd(u, v) != 1 or (u - v) % 2 == 0:
                continue
            base = u * v * (u - v) * (u + v)
            for t in range(1, isqrt(9999 // base) + 1):
                reference.add(base * t*t)
    found = set()
    for area in range(1, 10000):
        factors = {int(p): e for p, e in fmpz(area).factor()}
        try:
            check_area(area, factors)
        except TriangleFound as exc:
            index, a, b, c = exc.args[0]
            if index != area or a*b != 2*area or a*a + b*b != c*c:
                raise ArithmeticError("Self-test witness is invalid")
            found.add(area)
    if found != reference or len(found) != 150:
        raise ArithmeticError("Small-area cross-check failed")
    print("Positive and negative controls: all areas 1..9999 agree; 150 hits.", flush=True)


class TriangleFound(Exception):
    """Carries (index, leg, leg, hypotenuse) for an exact witness."""


def verify_large_primes():
    for m in (59, 101, 491):
        L = fibonacci(2*m-1) + fibonacci(2*m+1)
        q, rem = divmod(L*L-3, 6)
        N = fibonacci(12*m)
        F = fibonacci(2*m)
        if 5*F*F != L*L-4 or N != F*L*(L*L-1)*(L*L-3):
            raise ArithmeticError("Fibonacci-Lucas identity failed")
        if rem or not fmpz(q).is_prime():
            raise ArithmeticError("Large-prime hypothesis failed")
        B = 16*N // q**3
        K = int(fmpz(B).root(3))
        threshold = 20*K*K*B**6 + 192*6**2
        if N % q or N % (q*q) == 0 or B != 1545 or q <= threshold:
            raise ArithmeticError("Unexpected valuation or bound")
        print(f"n={12*m} digits(q)={len(str(q))} B={B} K={K} T={threshold} q={q}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--end", type=int, default=1247)
    parser.add_argument("--large", action="store_true", help="also verify the three large-prime cases")
    opt = parser.parse_args()
    if not 0 <= opt.start <= opt.end:
        parser.error("Require 0 <= start <= end")
    self_test()
    if opt.large:
        verify_large_primes()
    indices = [n for n in range(max(1,opt.start),opt.end+1)
               if n % 60 in (0, 12, 48)]
    total = 0
    for n, factors in factors_for(indices) if indices else ():
        tested = check_area(n, factors)
        print(f"n={n} exact cubic tests={tested} no triangle", flush=True)
        total += tested
    print(f"range={opt.start}..{opt.end} candidate indices={len(indices)} exact cubic tests={total}",flush=True)


if __name__ == "__main__":
    main()
