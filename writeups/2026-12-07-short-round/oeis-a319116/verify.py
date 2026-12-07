"""OEIS A319116, rigorous finite-prefix certificate. Run: python verify.py

Python 3.8+, standard library. All arithmetic uses integers. An interval
(L,H) denotes [L/F,H/F]. The analytic pole-tail estimate for k=n+1>=2,
|E_k|<2**(2-k), is proved in the accompanying result.md.
"""
from math import gcd


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def ceil_div(x, y):
    return -((-x) // y)


N = 10**20000
P = 2 * N.bit_length() + 256
F = 1 << P


def quotient(x, y):
    check(x[0] >= 0 and y[0] > 0, "positive interval division")
    return F * x[0] // y[1], ceil_div(F * x[1], y[0])


def series(a, b, sig):
    """Enclose atan(a/b) (sig=-1) or atanh(a/b) (sig=1)."""
    h = b.bit_length() - a.bit_length() - 1
    check(h >= 1 and (a << h) <= b, "series argument too large")
    # t<=2^-h. Tail from j=m is <= t^(2m+1)/(1-t*t) < 1/F.
    m = ceil_div(P + 2, 2 * h)
    num, den = sig * a * a, b * b

    def split(left, right):
        # Relative series terms v_0=1, v_(j+1)/v_j =
        # num*(2j+1)/(den*(2j+3)). Return product of ratio numerators
        # and denominators, and the relative partial sum times denominator.
        if right - left == 1:
            d = den * (2*left + 3)
            return num * (2*left + 1), d, d
        middle = (left + right) // 2
        p, q, t = split(left, middle)
        r, s, u = split(middle, right)
        return p*r, q*s, t*s + p*u

    _, denominator, total = split(0, m)
    lower = F * a * total // (b * denominator)
    return lower - 1, lower + 2


def angle(x, sig):
    """Use atan(h) addition/subtraction to evaluate an interval cheaply."""
    lo, hi = x
    check(0 <= lo <= hi < F // 3, "angle argument out of range")
    total_lo = total_hi = 0
    bits = 4
    while True:
        b = 1 << bits
        a = (lo * b) // F
        if a:
            common = gcd(a, b)
            a, b = a // common, b // common
            term_lo, term_hi = series(a, b, sig)
            total_lo += term_lo
            total_hi += term_hi
            # Remaining argument (x-a/b)/(1-sig*x*a/b) increases in x.
            lo = F * (b*lo - a*F) // (b*F - sig*a*lo)
            hi = ceil_div(F * (b*hi - a*F), b*F - sig*a*hi)
        if bits == P:
            # For 0<=t<=1/3, both atan(t) and atanh(t) lie in [0,2t].
            check(0 <= lo <= hi <= F // 3, "residual bound")
            return total_lo, total_hi + 2*hi
        bits = min(2 * bits, P)


def enclose_beta():
    a, b = series(1, 5, -1), series(1, 239, -1)
    # Machin's identity.
    pi = 16*a[0] - 4*b[1], 16*a[1] - 4*b[0]
    # log(pi/2) = 2 atanh((pi-2)/(pi+2)).
    w = quotient((pi[0]-2*F, pi[1]-2*F), (pi[0]+2*F, pi[1]+2*F))
    log_half = angle(w, 1)
    u = quotient((2*log_half[0], 2*log_half[1]), pi)
    v = angle(u, -1)
    z = quotient((2*v[0], 2*v[1]), pi)
    return F - z[1], F - z[0]


def determinant_certificate(beta, bound):
    # Continued fractions just find a coprime witness. Only checks on the
    # final p,q enter the proof, so the search does not require exact CF
    # digits of beta. Use the lower dyadic endpoint.
    x, y = beta[0], F
    p0, p, q0, q = 0, 1, 1, 0
    while y:
        digit, rem = divmod(x, y)
        x, y = y, rem
        p0, p = p, digit*p + p0
        q0, q = q, digit*q + q0
        if q > bound:
            err = max(abs(q*t - p*F) for t in beta)
            if 2*bound*err < F:
                check(gcd(p, q) == 1, "coprimality")
                # For 1<=k<=bound and m integral, |kp-mq|>=1 gives
                # |k*beta-m|>1/(2q). For k >= start this beats 2^(2-k).
                start = q.bit_length() + 3
                check(2*q <= (1 << (start-2)), "tail comparison")
                return start, q
    raise ArithmeticError("insufficient precision for a witness")


def main():
    beta = enclose_beta()
    check(0 < beta[0] < beta[1] < F, "beta enclosure")
    # beta>1/2 means pi/4 < theta < pi/2. For k=1,2,3 the
    # coefficients have signs +,-,- since a=pi/2>1. The cosines agree.
    check(2*beta[0] > F, "small-index angle")
    bound = 100000
    small, q_small = determinant_certificate(beta, bound)
    for k in range(4, small):
        L, H = k*beta[0], k*beta[1]
        # j is the greatest odd integer <= L/F.
        j = 2*((L//F - 1)//2) + 1
        distance = min(L - j*F, (j+2)*F - H)
        check((distance << (k-2)) > F, "small-index separation at k=%d" % k)
    large, q_large = determinant_certificate(beta, N)
    check(large <= bound+1, "gap between the two determinant certificates")
    print("beta interval width in units of 2^(-%d): %d" % (P, beta[1]-beta[0]))
    print("direct small cases: k=1..%d" % (small-1))
    print("q=%d: k=%d..%d" % (q_small, small, bound))
    print("q has %d bits: k=%d..10^20000" % (q_large.bit_length(), large))
    print("PASS: 0 <= n < 10^20000")


if __name__ == "__main__":
    main()
