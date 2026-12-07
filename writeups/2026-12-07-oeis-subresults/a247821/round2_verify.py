"""Exact finite verification of the proposed 13th term of OEIS A247821.

Run with Python 3.9+ and its standard library. All roots are integer roots.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import isqrt


K = 98375588019240949991670086
N = 2 * K - 1
B = isqrt(N)
C = isqrt(B)


def primes_upto(limit):
    sieve = bytearray(b"\1") * (limit + 1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p::p] = b"\0" * ((limit - p * p) // p + 1)
    return sieve


def even_branch():
    # The Lucas-Lehmer test for prime exponents, including the p=2 exception.
    @lru_cache(None)
    def mersenne_prime(p):
        if p < 2 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            return False
        if p == 2:
            return True
        modulus = (1 << p) - 1
        u = 4
        for _ in range(p - 2):
            u = (u * u - 2) % modulus
        return u == 0

    products = [(1, 0)]
    for p in range(2, N.bit_length() + 1):
        m = (1 << p) - 1
        if m <= N and mersenne_prime(p):
            products += [(v * m, e + p) for v, e in products if v * m <= N]
    hits = sorted(((v + 1) // 2, e + 1) for v, e in products
                  if mersenne_prime(e + 1))
    return len(products), hits


def odd_branch():
    # Each local S(v) = sigma(v^2) is < 2*v^2 for v an odd prime power.
    # At least one complete block v in a multi-block root is <= C.
    q_cut = isqrt(2 * C * C)
    sieve = primes_upto(q_cut)
    primes = [p for p in range(3, q_cut + 1, 2) if sieve[p]]
    possible_bases = set(primes)
    higher = defaultdict(list)  # sigma(t^(2a)) -> [(t,t^a)], a >= 2
    single_square = []
    for t in primes:
        if t > C:
            break
        v = t
        while v <= B:
            local = (t * v * v - 1) // (t - 1)
            if v <= C:
                possible_bases.add(local)
            if v != t:
                higher[local].append((t, v))
                if isqrt(local) ** 2 == local:
                    single_square.append((v, local))
            v *= t

    # Collect a superset: a root reconstructed from y=t^2+t+1 may
    # be composite, and some bases may be composite. Neither can miss a hit.
    mixed_pairs = set()
    for q in possible_bases:
        blocks = []
        y = q
        while y < 2 * B * B:
            blocks.extend(higher.get(y, ()))
            disc = 4 * y - 3
            d = isqrt(disc)
            if d * d == disc:
                t = (d - 1) // 2
                if 3 <= t <= B and t % 2 == 1:
                    blocks.append((t, t))
            y *= q
        for (p, v), (t, w) in combinations(blocks, 2):
            if p != t and v * w <= B:
                mixed_pairs.add((min(v, w), max(v, w)))

    return len(possible_bases), sorted(single_square), sorted(mixed_pairs)


if __name__ == "__main__":
    products, hits = even_branch()
    bases, singles, pairs = odd_branch()
    print("N, B, C:", N, B, C)
    print("Even branch subset products (including 1):", products)
    print("Even branch (k, exponent of output Mersenne prime):", hits)
    print("Odd branch candidate bases (superset):", bases)
    print("Single blocks with square divisor sum (root, sum):", singles)
    print("Pairs of distinct-base blocks (superset):", pairs)
    if singles != [(9, 121)] or pairs:
        raise RuntimeError("Odd branch requires additional candidates to be examined.")
    if len(hits) != 13 or hits[-1] != (K, 89):
        raise RuntimeError("The asserted rank or endpoint did not match.")
