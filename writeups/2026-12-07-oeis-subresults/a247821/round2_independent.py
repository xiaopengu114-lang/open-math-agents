"""Independent exact bounded sieve for OEIS A247821. Python 3.8+, no packages."""
from collections import defaultdict
from itertools import combinations
from math import isqrt


K = 98375588019240949991670086
D = 2 * K - 1
B = isqrt(D)
S = isqrt(B)


def prime_sieve(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((limit - p*p) // p + 1)
    return flags


def geometric(p, e):
    return (p ** (e + 1) - 1) // (p - 1)


def mersenne_prime(h):
    if h == 2:
        return True
    if h < 2 or any(h % d == 0 for d in range(2, isqrt(h) + 1)):
        return False
    value = 4
    modulus = 2**h - 1
    for _ in range(h - 2):
        value = (value*value - 2) % modulus
    return value == 0


def even_branch():
    # sigma(n)=2^h requires a squarefree product of odd Mersenne primes.
    factors = [(2**h - 1, h) for h in range(2, D.bit_length() + 1)
               if 2**h - 1 <= D and mersenne_prime(h)]
    answers = []
    for size in range(1, len(factors) + 1):
        for selected in combinations(factors, size):
            n, h = 1, 0
            for prime, exponent in selected:
                n *= prime
                h += exponent
            if n <= D and mersenne_prime(h + 1):
                answers.append(((n + 1) // 2, h + 1))
    return sorted(answers)


def integer_roots(value):
    """All q >= 3 with q^j=value. Floats only seed exact integer comparisons."""
    yield value
    j, minimum = 2, 9
    while minimum <= value:
        root = max(2, int(value ** (1 / j)))
        while (root + 1) ** j <= value:
            root += 1
        while root ** j > value:
            root -= 1
        if root ** j == value:
            yield root
        j += 1
        minimum *= 3


def certainly_composite(n):
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n > p and (n % p == 0 or pow(p, n - 1, n) != 1):
            return True
    return False


def odd_branch():
    flags = prime_sieve(S)
    primes = [p for p in range(3, S + 1, 2) if flags[p]]
    bases = set()
    power_blocks = defaultdict(list)
    one_block_squares = []
    for p in primes:
        v, a = p, 1
        while v <= B:
            z = geometric(p, 2*a)
            if v <= S:
                bases.update(integer_roots(z))
            if a >= 2:
                power_blocks[z].append((p, v))
                w = isqrt(z)
                if w*w == z:
                    one_block_squares.append((v, z))
            a += 1
            v *= p

    # A pure prime s has nonsquare sigma(s^2). For each other pure prime
    # power with square sigma(s^2), certify compositeness of the final sum.
    for v, square in one_block_squares:
        w = isqrt(square)
        # Factor sqrt(square) using trial division, including the possible
        # residual prime. This small list is independent of the q enumeration.
        total, p = 1, 3
        while p*p <= w:
            multiplicity = 0
            while w % p == 0:
                w //= p
                multiplicity += 1
            if multiplicity:
                total *= geometric(p, 2*multiplicity)
            p += 2
        if w > 1:
            total *= geometric(w, 2)
        if not certainly_composite(total):
            raise RuntimeError(("unresolved single block", v, square, total))

    # Multiple distinct prime-power blocks imply that at least one is <= S.
    # In particular q is among bases, even if that block is a high power.
    # Omitting a primality test for large p in the quadratic inverse only
    # enlarges the searched set. Discards below have exact compositeness witnesses.
    upper = (3 * B * B) // 2
    totals = [0, 0, 0]
    for q in sorted(bases):
        if certainly_composite(q):
            continue
        totals[0] += 1
        blocks = []
        j, z = 1, q
        while z <= upper:
            for p, v in power_blocks.get(z, ()):
                blocks.append((p, v, j))
            if j % 2:  # 4*w^2-3 lies strictly between (2*w-1)^2 and (2*w)^2.
                d = isqrt(4*z - 3)
                p = (d - 1) // 2
                if d*d == 4*z - 3 and 3 <= p <= B and p % 2 and (p > S or flags[p]):
                    blocks.append((p, p, j))
            j += 1
            z *= q

        # Enumerate all distinct combinations; the same prime cannot contribute twice.
        blocks.sort(key=lambda block: block[1])
        def visit(start, s, e, used):
            for index in range(start, len(blocks)):
                p, v, j = blocks[index]
                new_s, new_e = s*v, e+j
                if new_s > B:
                    break
                if p in used:
                    continue
                if used:
                    totals[1] += 1
                    if new_e % 2 == 0:
                        totals[2] += 1
                        test = geometric(q, new_e)
                        if not certainly_composite(test):
                            raise RuntimeError(("unresolved multiple blocks", new_s, q, new_e, test))
                visit(index + 1, new_s, new_e, used | {p})
        if len(blocks) >= 2:
            visit(0, 1, 0, set())
    print("B, S, seed bases, surviving bases, multiple combinations, even exponent:",
          B, S, len(bases), *totals)
    print("Pure prime-power blocks with square sigma:", sorted(one_block_squares))


if __name__ == "__main__":
    odd_branch()
    print("All (k, h), with sigma(sigma(2k-1))=2^h-1:", even_branch())
