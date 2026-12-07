"""Audit the competing bases below the published OEIS bounds. Python 3.8+."""

from itertools import combinations
from math import isqrt
from pathlib import Path
import sys


def prime_by_division(value):
    if value < 2:
        return False
    return all(value % d for d in range(2, isqrt(value) + 1))


def audit(path):
    rows = [line.split() for line in path.read_text().splitlines()
            if line.strip() and not line.lstrip().startswith("#")]
    if [int(row[0]) for row in rows] != list(range(1, 1280)):
        raise ValueError("Expected the public table indexed from 1 to 1279")
    orientations = 0
    checked = 0
    for n_text, k_text in rows:
        n, k = int(n_text), int(k_text)
        even, odd = (k, k + 1) if k % 2 == 0 else (k + 1, k)
        if even % 2**n or odd % 3**n:
            raise ValueError(f"Public entry lacks the stated divisibility at n={n}")
        if n == 1:
            if k != 14:
                raise ValueError("Expected 14 = 7*2 and 15 = 5*3")
            continue
        bases = []
        b = 2
        while 2 * b**n <= k + 1:
            if prime_by_division(b):
                bases.append(b)
            b += 1
        for q, s in combinations(bases, 2):
            if (q, s) == (2, 3):
                continue
            for a, b in ((q, s), (s, q)):
                A, B = a**n, b**n
                first = A * (-pow(A, -1, B) % B)
                orientations += 1
                for t in range(first, k + 1, A * B):
                    u, v = t // A, (t + 1) // B
                    checked += 1
                    print(f"n={n}, k={t}, (q,s)=({a},{b}), cofactors=({u},{v})")
                    if u != a and v != b and prime_by_division(u) and prime_by_division(v):
                        raise ValueError(f"Competing pair at n={n}, t={t}")
    print(f"1279 public endpoints checked for divisibility; n=2..1279: "
          f"{orientations} competing classes, {checked} candidate(s), 0 admissible.")


if __name__ == "__main__":
    audit(Path(sys.argv[1]))
