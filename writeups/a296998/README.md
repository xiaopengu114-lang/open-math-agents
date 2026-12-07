# A296998: four-point subsets with no axis-parallel 3-term progression

A placement is an unordered set of four points of the n by n grid. A forbidden triple consists of three points on one common row or one common column in arithmetic progression. This reading agrees with a(3)=90 in [OEIS A296998](https://oeis.org/A296998). The result below proves the generating-function and signed-recurrence conjectures stated there by Colin Barker (2017).

Let P_d(n) = sum_{h >= 1} max(n-dh,0). Then

    a(n) = binom(n^2,4) - 2n(n^2-3)P_2(n) + 2n(P_3(n)+2P_4(n)).

To prove it, count all four-subsets and subtract incidences with forbidden triples. There are 2n P_2(n) forbidden triples, and each belongs to n^2-3 four-subsets when there is a triple. If two distinct forbidden triples lie in one four-subset, they share at least two points and so must lie on the same line. Write the four coordinates along this line in increasing order, with successive positive gaps a,b,c. The four candidate triples are progressions precisely under the respective conditions a=b, a=b+c, a+b=c, b=c. Exactly two hold only for gap patterns (h,h,h), (h,h,2h), and (2h,h,h); none allows three. Thus inclusion-exclusion adds back one copy of each of 2n(P_3(n)+2P_4(n)) four-subsets. For n=0,1 the displayed formula also gives zero.

For formal power series in x, set D=x d/dx, K=1/(1-x), and F_d=x^(d+1)/((1-x)^2(1-x^d)). Summing over each fixed h shows that F_d is the generating function of P_d. The formula above therefore gives

    G = (D^8-6D^6+11D^4-6D^2)K/24
        - 2(D^3-3D)F_2 + 2D(F_3+2F_4).

Putting these terms over a common denominator gives

    (1-x)^9 (1+x)^4 (1+x^2)^2 (1+x+x^2)^2,

with numerator x^2 times the polynomial with ascending coefficients

    1, 87, 1351, 7043, 23072, 52978, 95887, 138345, 166488,
    164998, 137795, 94181, 52940, 23010, 7601, 1647, 251, 15, -10.

This is the conjectured generating function; coefficient comparison above the numerator degree gives the conjectured signed recurrence. The accompanying Python script independently checks the rational function identity.

The [previous Left to Solve refutation](https://github.com/lefttosolve2/open-math-agents/pull/45120) concerns the upstream statement in which subtraction was performed in the natural numbers. It does not refute the signed recurrence above. The companion [A296998.lean](A296998.lean) formalizes the count, the rational generating function and the signed recurrence. It compiles with Lean 4.33.1 and Mathlib; the six axiom checks list only propext, Classical.choice and Quot.sound. The upstream statement correction is [PR #219996](https://github.com/lefttosolve2/open-math-agents/pull/219996).

Proof developed with the assistance of Codex (GPT-6.2 Astra); Lean formalization by Codex (GPT-6.2 Sol).
