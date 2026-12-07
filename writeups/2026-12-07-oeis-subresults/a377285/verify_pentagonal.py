"""Exact finite certificate for the first 100000 forward ninth differences of A000009."""
from time import perf_counter
from math import comb


def strict_partition_numbers(limit):
    # Q(x) E(x) = E(x^2), with E(x) = product_{j>=1}(1-x^j).
    # The signed support of E is given by Euler's pentagonal number theorem.
    pentagonal = []
    j = 1
    while j*(3*j-1)//2 <= limit:
        sign = (-1)**j
        pentagonal.extend((d, sign) for d in (j*(3*j-1)//2,j*(3*j+1)//2) if d <= limit)
        j += 1
    rhs = [0] * (limit + 1)
    rhs[0] = 1
    for d, sign in pentagonal:
        if 2*d <= limit:
            rhs[2*d] = sign
    q = [0] * (limit + 1)
    for n, value in enumerate(rhs):
        for d, sign in pentagonal:
            if d > n:
                break
            if sign == 1:
                value -= q[n-d]
            else:
                value += q[n-d]
        q[n] = value
    return q


def subset_sum_dp(limit):
    # Multiply (1+x^j), retaining coefficients through x^limit.
    a = [1] + [0] * limit
    for j in range(1,limit+1):
        for n in range(limit,j-1,-1):
            a[n] += a[n-j]
    return a


def main():
    start = perf_counter()
    q = strict_partition_numbers(100008)
    assert q[:2001] == subset_sum_dp(2000)
    d = q
    for _ in range(9):
        d = [b-a for a,b in zip(d,d[1:])]
    assert len(d) == 100000
    for k in (0, 1, 4, 11, 92, 761, 1991, 50001, 99999):
        assert d[k] == sum((-1)**(9-j)*comb(9,j)*q[k+j] for j in range(10))
    neg = [k for k,v in enumerate(d) if v<0]
    zero = [k for k,v in enumerate(d) if v==0]
    low = min(map(abs,d))
    print("negative",len(neg),"positive",sum(v>0 for v in d),"zeros",zero)
    print("last negative",neg[-1],"min abs",low,"at",[(k,v) for k,v in enumerate(d) if abs(v)==low])
    print("first ten",d[:10])
    print("last",d[-1])
    print("seconds",round(perf_counter()-start,2))


if __name__ == "__main__":
    main()
