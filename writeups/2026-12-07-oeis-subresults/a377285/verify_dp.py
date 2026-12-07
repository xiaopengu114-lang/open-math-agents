from math import comb

bound = 10_008
counts = [1] + [0] * bound
for part in range(1, bound + 1):
    for total in range(bound, part - 1, -1):
        counts[total] += counts[total - part]
weights = [(-1) ** (9 - j) * comb(9, j) for j in range(10)]
diff = [sum(w * counts[k + j] for j, w in enumerate(weights))
        for k in range(10_000)]
neg = [k for k, value in enumerate(diff) if value < 0]
assert (diff.count(0), len(neg), neg[-1]) == (0, 611, 941)
assert (diff[0], diff[5], diff[941], diff[942]) == (64, 1, -349017, 5373599)
print(len(diff), diff.count(0), len(neg), neg[-1], diff[941:943])
