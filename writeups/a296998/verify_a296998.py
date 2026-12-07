"""Reproduce the A296998 proof's arithmetic. Python 3.8+, standard library.

Run: python verify_a296998.py
Published data and conjectures: https://oeis.org/A296998
"""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb


OEIS_FIRST_28 = [
    0, 1, 90, 1620, 11810, 56613, 206234, 623904, 1641654, 3882985,
    8431280, 17078364, 32641102, 59401153, 103638420, 174341920,
    284041304, 449881893, 694849380, 1049316180, 1552766796,
    2255936441, 3223157762, 4535226864, 6292505300, 8618661337,
    11664674406, 15613614884,
]
BARKER_NUMERATOR = [
    0, 0, 1, 87, 1351, 7043, 23072, 52978, 95887, 138345, 166488,
    164998, 137795, 94181, 52940, 23010, 7601, 1647, 251, 15, -10,
]
BARKER_RECURRENCE = [
    3, -1, -3, 1, -3, 8, 0, -2, -2, -10, 10, 2, 2, 0, -8, 3, -1,
    3, 1, -3, 1,
]


def axis_count(n):
    def translates(k):
        return sum(n - k * d for d in range(1, n // k + 1))

    marked = (n * n - 3) * translates(2)
    repeated = translates(3) + 2 * translates(4)
    return comb(n * n, 4) - 2 * n * (marked - repeated)


def published_floor_formula(n):
    # 12 times the periodic correction in the OEIS Mathematica program.
    correction = (5 * n * n - 18 * n + 4 - 4 * (n % 3 == 0)
                  + 9 * (n % 2) + 12 * (n % 4 == 2))
    assert correction % 12 == 0
    return comb(n * n, 4) - 2 * n * (
        ((n - 1) ** 2 // 4) * (n * n - 3) - correction // 12)


def multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


def brute_force(n):
    """Read the two geometric predicates directly, using squared distances."""
    grid = list(product(range(n), repeat=2))
    all_centers, collinear_centers = set(), set()

    def sqdist(a, b):
        return (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2

    for triple in combinations(range(n * n), 3):
        p, q, r = (grid[i] for i in triple)
        for center, a, b in ((p, q, r), (q, r, p), (r, p, q)):
            if a[0] != b[0] and a[1] != b[1]:
                continue
            if sqdist(center, a) == sqdist(center, b):
                all_centers.add(triple)
                if a[0] == center[0] == b[0] or a[1] == center[1] == b[1]:
                    collinear_centers.add(triple)

    axis_good = free_center_good = 0
    for quartet in combinations(range(n * n), 4):
        triples = tuple(combinations(quartet, 3))
        axis_good += collinear_centers.isdisjoint(triples)
        free_center_good += all_centers.isdisjoint(triples)
    return axis_good, free_center_good


PAIRS = list(combinations(range(4), 2))
PAIR_TESTS = [
    (i, j, *sorted(set(range(4)) - {i, j}), 1 << bit)
    for bit, (i, j) in enumerate(PAIRS)
]


def coordinate_profile(values):
    equal = midpoint = 0
    for i, j, k, l, bit in PAIR_TESTS:
        a, b = values[i], values[j]
        if a == b:
            equal |= bit
        elif a + b == 2 * values[k] or a + b == 2 * values[l]:
            midpoint |= bit
    return equal, midpoint


def free_center_counts(limit):
    # Each tuple first appears at grid size 1 + its largest coordinate.
    added = [Counter() for _ in range(limit + 1)]
    for values in product(range(limit), repeat=4):
        added[1 + max(values)][coordinate_profile(values)] += 1
    frequencies = Counter()
    counts = [0]
    for n in range(1, limit + 1):
        frequencies.update(added[n])
        assert sum(frequencies.values()) == n ** 4
        ordered = 0
        for (ex, mx), nx in frequencies.items():
            for (ey, my), ny in frequencies.items():
                if (ex & ey) or (mx & ey) or (ex & my):
                    continue
                ordered += nx * ny
        assert ordered % 24 == 0
        counts.append(ordered // 24)
    return counts


def count_by_bad_triples(n):
    """Independent double count on the hypergraph of forbidden triples."""
    neighbors = defaultdict(set)

    def add_triple(p, q, r):
        i, j, k = sorted((p, q, r))
        neighbors[i, j].add(k)
        neighbors[i, k].add(j)
        neighbors[j, k].add(i)

    # Point (x,y) has ID n*y + x. Transpose each horizontal construction.
    for left in range(n):
        for right in range(left + 2, n, 2):
            mid = (left + right) // 2
            for base in range(n):
                for center in range(n):
                    add_triple(n*base + left, n*base + right, n*center + mid)
                    add_triple(n*left + base, n*right + base, n*mid + center)

    incidences = sum(map(len, neighbors.values()))
    assert incidences % 3 == 0
    bad_triples = incidences // 3
    pair_counts = Counter()
    empty = frozenset()
    for (i, j), completions in neighbors.items():
        for k, l in combinations(sorted(completions), 2):
            # ijk and ijl are bad. Test the remaining two triples ikl and jkl.
            extra = neighbors.get((k, l), empty)
            t = 2 + (i in extra) + (j in extra)
            pair_counts[t] += 1
    quartets = {}
    for t in range(2, 5):
        multiplicity = comb(t, 2)
        assert pair_counts[t] % multiplicity == 0
        quartets[t] = pair_counts[t] // multiplicity
    good = (comb(n * n, 4) - bad_triples * (n * n - 3)
            + sum((t - 1) * quartets[t] for t in quartets))
    return good, bad_triples, quartets


def main():
    denominator = [1]
    for factor, power in (([1, -1], 9), ([1, 1], 4),
                          ([1, 0, 1], 2), ([1, 1, 1], 2)):
        for _ in range(power):
            denominator = multiply(denominator, factor)
    assert denominator == [1] + [-c for c in BARKER_RECURRENCE]
    axis = [axis_count(n) for n in range(257)]
    assert axis[1:29] == OEIS_FIRST_28
    assert axis == [published_floor_formula(n) for n in range(257)]
    # The proof bounds deg(D*A) by 20. The first 21 coefficients determine it.
    coefficients = multiply(denominator, axis)[:257]
    assert coefficients[:21] == BARKER_NUMERATOR
    assert all(c == 0 for c in coefficients[21:])

    free = free_center_counts(22)
    print("n  direct-axis  direct-free-center")
    for n in range(1, 9):
        direct = brute_force(n)
        assert direct == (axis[n], free[n])
        print(n, *direct)
    print("Barker numerator (constant term first):", coefficients[:21])
    print("OEIS 1..28 and floor formula 0..256: exact matches")
    print("D*A, coefficients 21..256: all zero")
    print("Free-center counts 1..22:", free[1:])
    rhs = sum(c * free[22 - lag] for lag, c in enumerate(BARKER_RECURRENCE, 1))
    assert (free[22], rhs, free[22] - rhs) == (2208383221, 2208370097, 13124)
    print("Free-center n=22: LHS =", free[22], "RHS =", rhs,
          "signed residual =", free[22] - rhs)
    for n in range(1, 23):
        good, bad_triples, quartets = count_by_bad_triples(n)
        assert good == free[n]
    print("Bad-triple double count 1..22: exact matches")
    print("n=22 bad triples:", bad_triples, "quartets by bad triple count:", quartets)


if __name__ == "__main__":
    main()
