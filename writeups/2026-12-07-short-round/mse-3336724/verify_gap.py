"""Exhaust the two-prime gap h = p + q - 2*k*k through 386 (Python 3.9+)."""

from math import gcd, isqrt


def pell_unit(h):
    """Find a norm-one unit by the continued fraction of sqrt(h)."""
    root = isqrt(h)
    shift, denominator, a = 0, 1, root
    u, v, prev_u, prev_v = a, 1, 1, 0
    while u * u - h * v * v != 1:
        shift = denominator * a - shift
        denominator = (h - shift * shift) // denominator
        a = (root + shift) // denominator
        u, prev_u = a * u + prev_u, u
        v, prev_v = a * v + prev_v, v
    return u, v


def gap_candidates(h):
    t = h // 2
    if not any((r * r + 1) % t == 0 for r in range(t)):
        return 0, set()
    m = (h - 2) ** 2
    g_max = max(gcd(m, r**4, 2 * r * r + h - 2) for r in range(0, m, 2))
    bound = isqrt(isqrt(3**g_max - 2))
    b = t * t - 1
    u, v = pell_unit(h)
    seed_bound = isqrt(b * (u - 1) // (2 * h))
    candidates = set()
    for seed in range(seed_bound + 1):
        square = b + h * seed * seed
        x0 = isqrt(square)
        if x0 * x0 != square:
            continue
        for k0 in {seed, -seed}:
            x, k = x0, k0
            while k <= bound:
                if k > 0 and k % 2 == 0:
                    p = k * k + t - x
                    q = k * k + t + x
                    if p > 1 and p % 8 == q % 8 == 1:
                        assert p * q == k**4 + 1
                        candidates.add(k)
                x, k = u * x + h * v * k, v * x + u * k
    return g_max, candidates


def main():
    total = beyond = tests = passes = 0
    print("h  max_g  candidates  k>=200000000000  modular_tests  passes")
    for h in range(10, 387, 8):
        max_g, candidates = gap_candidates(h)
        row_tests = row_passes = 0
        for k in sorted(candidates):
            n = k**4 + 1
            g = gcd(k**4, 2 * k * k + h - 2)
            assert (h - 2)**2 % g == 0 and g <= max_g
            if 3**g <= n:
                continue
            row_tests += 1
            if pow(3, g, n) == 1:
                row_passes += 1
                print("passing k =", k, "h =", h)
        large = sum(k >= 200_000_000_000 for k in candidates)
        print(h, max_g, len(candidates), large, row_tests, row_passes)
        total += len(candidates)
        beyond += large
        tests += row_tests
        passes += row_passes
    print("totals:", total, beyond, tests, passes)
    if passes:
        raise SystemExit("Inspect each passing value.")
    assert (total, beyond, tests) == (858, 818, 331)


if __name__ == "__main__":
    main()
