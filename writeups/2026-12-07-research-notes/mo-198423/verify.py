"""Exact tests for MO 198423 on weighted even prisms. Standard Python 3.9+."""
from fractions import Fraction
from functools import lru_cache
from math import comb, lcm, prod
from random import Random


@lru_cache(None)
def weights(n, m):
    # q[b,a] = C(b,a)/C(n-b,m-a), extended by zero off its legal interval.
    scale = lcm(*(comb(n-b, m-a) for b in range(n+1)
                  for a in range(max(0, m+b-n), min(b, m)+1)))
    q = [[0]*(m+1) for _ in range(n+1)]
    for b in range(n+1):
        for a in range(max(0, m+b-n), min(b, m)+1):
            q[b][a] = comb(b, a)*(scale//comb(n-b, m-a))
    return scale, q


def prism(n, u, t):
    k = len(u)
    assert k >= 4 and k % 2 == 0
    v = tuple(a + (-1)**i*t for i, a in enumerate(u))
    r = tuple(n-u[i-1]-u[i] for i in range(k))
    assert min(*u, *v, *r) > 0
    assert all(v[i-1]+v[i]+r[i] == n for i in range(k))
    return v, r


def ratio(n, m, u, t):
    k = len(u)
    v, r = prism(n, u, t)
    scale, q = weights(n, m)
    total = 0
    # x_i and x_i + (-1)^i d are the two horizontal selected counts.
    for d in range(-m, m+1):
        layers = []
        for i in range(k):
            shift = (-1)**i*d
            layer = []
            for x in range(m+1):
                y = x+shift
                if 0 <= y <= m:
                    pair = q[u[i]][x]*q[v[i]][y]
                    if pair:
                        layer.append((x, pair))
            layers.append(layer)
        for last, _ in layers[-1]:
            state = {last: 1}
            for i, layer in enumerate(layers):
                nxt = {}
                for x, pair in layer:
                    if i == k-1 and x != last:
                        continue
                    value = sum(c*q[r[i]][m-x-prev] for prev, c in state.items()
                                if prev+x <= m)
                    if value:
                        nxt[x] = pair*value
                state = nxt
                if not state:
                    break
            total += state.get(last, 0)
    # 3k positive edges and 2k vertices.
    return Fraction(total * comb(n, m)**k, scale**(3*k))


def matrix(n, u, t):
    v, r = prism(n, u, t)
    k = len(u)
    B = [[0]*k for _ in range(k)]
    for i in range(k):
        j = (i+1) % k
        B[i][i] = r[i]
        B[i][j], B[j][i] = (u[i], v[i]) if i % 2 == 0 else (v[i], u[i])
    assert all(sum(row) == n for row in B)
    assert all(sum(col) == n for col in zip(*B))
    return B


def direct(B, m):
    # Independent row enumeration in the original formula, including zero cells.
    k, n = len(B), sum(B[0])
    def row_options(b, total):
        if not b:
            if total == 0:
                yield ()
            return
        for x in range(min(total, b[0])+1):
            for tail in row_options(b[1:], total-x):
                yield (x,)+tail
    rows = []
    for b in B:
        rows.append([(a, prod(Fraction(comb(z, x), comb(n-z, m-x))
                              for x, z in zip(a, b))) for a in row_options(b, m)])
    @lru_cache(None)
    def visit(i, left):
        if i == k:
            return int(not any(left))
        return sum(w*visit(i+1, tuple(y-x for x, y in zip(a, left)))
                   for a, w in rows[i] if all(x <= y for x, y in zip(a, left)))
    return visit(0, (m,)*k) * Fraction(comb(n, m))**(k*k-2*k)


def prism_bound(n, u, t):
    v, r = prism(n, u, t)
    assert len(set(r)) == 1
    d = n-r[0]
    gain = max(Fraction(r[0]**2*a*b, d**2*(n-a)*(n-b)) for a, b in zip(u, v))
    return (1+gain)**(len(u)//2)


def tops(n, k):
    # Rotations and reversal relabel the prism. Keep a dihedral representative.
    def extend(u):
        if len(u) == k:
            if u[-1]+u[0] >= n:
                return
            rev = u[::-1]
            if all(u <= w[i:]+w[:i] for w in (u, rev) for i in range(k)):
                yield u
            return
        for x in range(u[0], n-u[-1]):
            yield from extend(u+(x,))
    for a in range(1, (n-1)//2+1):
        yield from extend((a,))


def search():
    for k, max_n in ((6, 9), (8, 7), (10, 6)):
        count, best = 0, None
        for n in range(5, max_n+1):
            for u in tops(n, k):
                for t in range(1-min(u[::2]), min(u[1::2])):
                    if not t:
                        continue
                    for m in range(2, n//2+1):
                        z = ratio(n, m, u, t)
                        if u == u[:2]*(k//2):
                            assert z >= prism_bound(n, u, t) > 1
                        count += 1
                        if best is None or z < best[0]:
                            best = z, n, m, u, t
                        if z < 1:
                            raise ValueError(("counterexample", n, m, u, t, z))
        z, n, m, u, t = best
        assert direct(matrix(n, u, t), m) == z
        print(f"k={k} checks={count} min={z} N={n} M={m} u={u} t={t}", flush=True)


def integer_rows(B, m):
    k, n = len(B), sum(B[0])
    assert all(sum(row) == n for row in B) and all(sum(col) == n for col in zip(*B))
    scale, q = weights(n, m)
    edges = sum(b > 0 for row in B for b in row)
    # Remove the zero cells. Each retained factor has the same denominator.
    rows = []
    for row in B:
        cells = [(j, b) for j, b in enumerate(row) if b]
        def choices(idx, left, add, weight):
            if idx == len(cells):
                if not left:
                    yield tuple(add), weight
                return
            j, b = cells[idx]
            for a in range(min(b, left)+1):
                if q[b][a]:
                    add[j] = a
                    yield from choices(idx+1, left-a, add, weight*q[b][a])
            add[j] = 0
        rows.append(list(choices(0, m, [0]*k, 1)))
    remaining = [tuple(sum(B[i][j] for i in range(t, k)) for j in range(k))
                 for t in range(k+1)]
    @lru_cache(None)
    def visit(i, left):
        if i == k:
            return int(not any(left))
        ans = 0
        for a, w in rows[i]:
            new = tuple(y-x for x, y in zip(a, left))
            if all(0 <= x <= cap for x, cap in zip(new, remaining[i+1])):
                ans += w*visit(i+1, new)
        return ans
    return (Fraction(visit(0, (m,)*k), scale**edges)
            * Fraction(comb(n, m))**(edges-2*k))


def permutation_search():
    rng = Random(198423)
    for k in (5, 6, 7):
        best, count = None, 0
        for n in (7, 10, 17, 31):
            for rep in range(40):
                d = 3+rep%2
                cuts = [0, *sorted(rng.sample(range(1, n), d-1)), n]
                B = [[0]*k for _ in range(k)]
                for lo, hi in zip(cuts, cuts[1:]):
                    perm = list(range(k))
                    rng.shuffle(perm)
                    for i, j in enumerate(perm):
                        B[i][j] += hi-lo
                for m in (2, 3):
                    z = integer_rows(B, m)
                    count += 1
                    if z < 1:
                        raise ValueError(("counterexample", B, m, z))
                    if best is None or z < best[0]:
                        best = z, n, m, B
        z, n, m, B = best
        assert direct(B, m) == z
        print(f"perm k={k} checks={count} min={z} N={n} M={m} B={B}", flush=True)


if __name__ == "__main__":
    for n, m, u, t in [(9, 2, (2, 3)*3, 2), (9, 4, (2, 3)*3, 2),
                        (9, 3, (2, 4, 3, 2, 1, 3), 1)]:
        B = matrix(n, u, t)
        z = ratio(n, m, u, t)
        assert z == direct(B, m) == ratio(n, n-m, u, t)
        if u == u[:2]*(len(u)//2):
            assert z >= prism_bound(n, u, t) == Fraction(1003, 875)**3
        print(f"cross-check N={n} M={m} u={u} t={t}: {z}", flush=True)
    search()
    permutation_search()
