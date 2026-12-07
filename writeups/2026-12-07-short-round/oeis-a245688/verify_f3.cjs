// Reproduce the unrestricted-index sieve for 2 F_j F_k = n^2 + 1.
// Run with Node.js: node verify_f3.cjs
"use strict";
const assert = require("node:assert/strict");

const B = 5040;
const S = [-7, -5, -2, -1, 1, 2, 5, 7, 14];
const baseModuli = [2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 27, 29, 31,
  32, 41, 49, 61, 71, 83, 107, 167, 181, 211, 241, 281, 421, 503, 541,
  631, 911, 1009, 1427, 2161, 2521];
const lifts = [
  [5, [101, 151, 401, 601, 701, 1051, 1201]],
  [7, [97, 293, 491, 587, 1471, 3527, 3529, 5881, 7841, 8821, 65269]],
  [9, [53, 109, 271, 379, 647, 811, 1621, 2267, 2269, 3079, 4373, 4861, 5779, 6481]],
  [11, [43, 89, 197, 199, 263, 307, 331, 661, 881, 967, 991, 1321]],
  [13, [79, 103, 131, 233, 467, 521, 727, 1171, 1951, 2081, 2341]],
  [17, [67, 239, 409, 919, 1021, 1223, 1361, 1429, 1531, 1597, 2381, 3469, 5441]],
  [19, [37, 113, 191, 227, 229, 571, 683, 761, 797, 1063, 1367, 2281, 4787]],
  [23, [137, 139, 461, 643, 691, 827, 829, 1151, 1289, 1381, 2897, 3221, 3863]],
  [29, [59, 173, 347, 349, 1217, 1741, 2087, 2089, 5801, 6091, 6961]],
  [31, [311, 433, 557, 743, 1489, 1861, 2417, 2791, 3347, 4651, 5209, 5581, 11161]],
  [32, [47, 127, 223, 383, 449, 641, 769, 1087, 1103, 1601, 2687, 2689, 7681, 13441, 15361, 16127, 40961]],
  [37, [73, 149, 443, 887, 1481, 1553, 1999, 2221, 2591, 2663, 3109, 3331, 4441, 6661, 9323, 11987]],
  [41, [163, 739, 821, 983, 1231, 2789, 3691, 5741, 8117, 19681, 20663, 22961, 59369, 68881, 77491]],
  [43, [257, 431, 773, 1291, 1549, 1721, 3011, 4643, 5417, 5419, 6709, 7741, 10321]],
  [47, [563, 659, 941, 1129, 1973, 3761, 3947, 4231, 5641, 6581, 8461, 9871, 16921, 18049, 23689]],
  [53, [317, 953, 1061, 1483, 1907, 2969, 3181, 4241, 6361, 6679, 11131, 12721, 14627, 17491, 89041]],
  [59, [353, 709, 1181, 2477, 3541, 4721, 7433, 8969, 12391, 12743, 13687, 14867, 14869, 24781, 35401, 37171]],
  [61, [487, 853, 1097, 1709, 1831, 2441, 4271, 4513, 6101, 7321, 10247, 19763, 21961, 23057, 23059, 25621]],
];

function makeTest(q, indexPeriod) {
  // Recover the actual period, and verify that it divides the proposed period.
  let a = 0, b = 1;
  const f = [];
  do {
    f.push(a);
    [a, b] = [b, (a + b) % q];
    assert(f.length <= indexPeriod);
  } while (a !== 0 || b !== 1);
  const d = f.length;
  assert.equal(indexPeriod % d, 0);
  // The largest integer in any residue calculation is less than 2 q^2 + q.
  assert(Number.isSafeInteger(2 * q * q + q));
  const qr = new Uint8Array(q);
  for (let x = 0; x < q; x++) qr[x * x % q] = 1;
  return (j, k) => qr[(2 * f[j % d] * f[k % d] + q - 1) % q] === 1;
}

function checkProjection(pairs, indexPeriod) {
  const allowed = new Set(S.map(x => (x + indexPeriod / 2) % (indexPeriod / 2)));
  const observed = new Set();
  for (const [j, k] of pairs) {
    for (const r of [j, k]) {
      assert(allowed.has(r % (indexPeriod / 2)));
      observed.add(r);
    }
  }
  assert.equal(observed.size, 18);
  assert.equal(pairs.length, 84);
}

const tests = baseModuli.map(q => makeTest(q, B));
const allK = Array.from({length: B}, (_, i) => i);
const basePairs = [];
for (let j = 0; j < B; j++) {
  let ks = allK;
  for (const passes of tests) {
    ks = ks.filter(k => passes(j, k));
    if (!ks.length) break;
  }
  for (const k of ks) basePairs.push([j, k]);
}
checkProjection(basePairs, B);
// The two offset coordinates already determine a genuine signed-index
// square identity.  Verify the stronger joint restriction at the base.
const signedFib = new Map([[-7, 13], [-5, 5], [-2, -1], [-1, 1],
  [1, 1], [2, 1], [5, 5], [7, 13], [14, 377]]);
const knownRoots = [1, 3, 5, 7, 99];
const offset = x => S.find(s => (x - s) % (B / 2) === 0);
const patterns = new Set();
for (const [j, k] of basePairs) {
  const a = offset(j), b = offset(k);
  const v = 2 * signedFib.get(a) * signedFib.get(b) - 1;
  assert(knownRoots.some(x => x * x === v));
  patterns.add(`${a},${b}`);
}
assert.equal(patterns.size, 42);
console.log("base", B, "surviving ordered pairs", basePairs.length);

function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a;
}
let period = BigInt(B / 2);
for (const [h, moduli] of lifts) {
  const T = B * h;
  let pairs = [];
  for (const [j, k] of basePairs) {
    for (let a = j; a < T; a += B) {
      for (let b = k; b < T; b += B) pairs.push([a, b]);
    }
  }
  for (const q of moduli) {
    const passes = makeTest(q, T);
    pairs = pairs.filter(([j, k]) => passes(j, k));
  }
  checkProjection(pairs, T);
  const m = BigInt(T / 2);
  period = period / gcd(period, m) * m;
  console.log("lift", h, "surviving ordered pairs", pairs.length);
}
// The shared modulus B/2 distinguishes the elements of S, so each projection
// j = s mod (Bh/2) uses the same s for every h, and likewise for k.
assert.equal(new Set(S.map(x => (x + B / 2) % (B / 2))).size, S.length);
assert.equal(period, 14187202609233867210136339200n);
console.log("certified modulus", period.toString(), "offsets", S.join(", "));
