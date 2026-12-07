"""Finite base of the quadratic-range theorem for 5*F_j*F_k (Python 3.8+)."""

from math import isqrt


def main():
    largest_j = 99
    largest_k = largest_j**2 // 2
    fib = [0, 1]
    for _ in range(2, largest_k + 1):
        fib.append(fib[-2] + fib[-1])

    tested = 0
    hits = 0
    for j in range(3, largest_j + 1):
        for k in range(j + 2, j**2 // 2 + 1, 2):
            value = 5 * fib[j] * fib[k] - 1
            root = isqrt(value)
            square = root * root == value
            expected = j % 2 == 1 and k == j + 2
            lucas = fib[j] + fib[j + 2]  # L_(j+1)
            if square != expected or (square and root != lucas):
                raise ValueError((j, k, root, square, expected))
            tested += 1
            hits += square
    print(f"PASS: {tested} pairs, {hits} squares, all in the stated family.")


if __name__ == "__main__":
    main()
