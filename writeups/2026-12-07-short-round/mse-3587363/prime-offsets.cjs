// node prime-offsets.cjs [upper bound, at most 150000]
// Check n! + p for every prime 3 < p < n and every exponent b >= 2.
"use strict";

const limit = Number(process.argv[2] ?? 150000);
if (!Number.isInteger(limit) || limit < 5 || limit > 150000) {
  throw new RangeError("Choose an integer from 5 to 150000");
}

function primesTo(bound) {
  const composite = new Uint8Array(bound + 1);
  const primes = [];
  for (let p = 2; p <= bound; ++p) {
    if (composite[p]) continue;
    primes.push(p);
    for (let j = p * p; j <= bound; j += p) composite[j] = 1;
  }
  return primes;
}

// Called only when p^2 divides (n!/p)+1. Increase precision until
// the first nonzero digit gives the exact valuation of n! + p.
function higherValuation(n, p) {
  const prime = BigInt(p);
  let modulus = prime * prime;
  for (let exponent = 3; ; ++exponent) {
    modulus *= prime;
    let unit = 1n;
    for (let j = 2; j <= n; ++j) {
      if (j !== p) unit = (unit * BigInt(j)) % modulus;
    }
    if (unit + 1n !== modulus) return exponent;
  }
}

function primeDivisors(number) {
  const result = [];
  for (let d = 2; d * d <= number; ++d) {
    if (number % d !== 0) continue;
    result.push(d);
    while (number % d === 0) number /= d;
  }
  if (number > 1) result.push(number);
  return result;
}

const testPrimes = primesTo(2000);
const tables = new Map();
function tablesFor(q, e) {
  const key = q + "," + e;
  if (tables.has(key)) return tables.get(key);
  const powers = new Uint8Array(q);
  for (let base = 0; base < q; ++base) {
    let power = 1;
    for (let j = 0; j < e; ++j) power = (power * base) % q;
    powers[power] = 1;
  }
  const fact = new Uint32Array(q);
  fact[0] = 1;
  for (let j = 1; j < q; ++j) fact[j] = (fact[j - 1] * j) % q;
  const result = {powers, fact};
  tables.set(key, result);
  return result;
}

function hasObstruction(n, p, e) {
  for (const q of testPrimes) {
    if ((q - 1) % e !== 0) continue;
    const {powers, fact} = tablesFor(q, e);
    const target = ((n >= q ? 0 : fact[n]) + p) % q;
    if (!powers[target]) return true;
  }
  return false;
}

const counts = {
  limit, pairs: 0, nAtLeastTwiceP: 0, valuationOne: 0,
  higherValuations: {}, exponentChecks: {}, unresolved: 0,
};
for (const p of primesTo(limit - 1)) {
  if (p < 5) continue;
  counts.pairs += limit - p;
  counts.nAtLeastTwiceP += Math.max(0, limit - 2 * p + 1);
  // n >= 2p implies v_p(n! + p) = 1, so only p < n < 2p remains.
  const modulus = p * p;
  // Every product before reduction is below limit^3 < 2^53.
  let unit = 1;
  for (let j = 2; j < p; ++j) unit = (unit * j) % modulus;
  for (let n = p + 1; n <= limit && n < 2 * p; ++n) {
    unit = (unit * n) % modulus; // n!/p modulo p^2
    if ((unit + 1) % p !== 0) {
      ++counts.valuationOne;
      continue;
    }
    const valuation = unit + 1 === modulus ? higherValuation(n, p) : 2;
    counts.higherValuations[valuation] = (counts.higherValuations[valuation] ?? 0) + 1;
    // Any admissible exponent has a prime divisor e dividing v_p(n! + p).
    for (const e of primeDivisors(valuation)) {
      counts.exponentChecks[e] = (counts.exponentChecks[e] ?? 0) + 1;
      if (!hasObstruction(n, p, e)) {
        ++counts.unresolved;
        console.log("UNRESOLVED", {n, p, e});
      }
    }
  }
}
const total = counts.nAtLeastTwiceP + counts.valuationOne +
  Object.values(counts.higherValuations).reduce((a, b) => a + b, 0);
if (total !== counts.pairs) throw new Error("Pair accounting failed");
console.log(JSON.stringify(counts, null, 2));
if (counts.unresolved) process.exitCode = 1;
