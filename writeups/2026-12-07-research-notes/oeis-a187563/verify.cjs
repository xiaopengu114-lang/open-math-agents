// Run with Node.js: node verify.cjs [optional path to OEIS b187563.txt]
"use strict";
const fs = require("node:fs");
const assert = require("node:assert/strict");
const limit = 10_000_000;
const composite = new Uint8Array(limit + 1);
for (let d = 2; d * d <= limit; d++) {
    if (composite[d]) continue;
    for (let j = d * d; j <= limit; j += d) composite[j] = 1;
}
const primes = [];
for (let n = 2; n <= limit; n++) {
    if (!composite[n]) primes.push(n);
}

// Test both endpoints by trial division. All centers used are at most limit^2.
function twin(center) {
    const lower = center - 1, upper = center + 1;
    assert(Number.isSafeInteger(upper) && upper <= limit * limit + 1);
    if (lower < 2) return false;
    for (const d of primes) {
        if (d * d > upper) break;
        const r = center % d;
        if ((r === 1 && lower !== d) || (r === d - 1 && upper !== d)) return false;
    }
    return true;
}

// Cache twin(6*j) over a low range by sieving both progressions.
// For d >= 5 prime, d = +/-1 (mod 6), so (d +/- 1)/6 gives one
// of the two roots of 6*j = +/-1 (mod d). The other root is its negative.
const cacheLimit = 50_000_000;
const dead = new Uint8Array(cacheLimit + 1);
for (const d of primes) {
    if (d < 5) continue;
    if (d * d > 6 * cacheLimit + 1) break;
    const root = Math.round(d / 6);
    for (const residue of [root, d - root]) {
        for (let j = residue; j <= cacheLimit; j += d) {
            const center = 6 * j;
            if (center - 1 !== d && center + 1 !== d) dead[j] = 1;
        }
    }
}
function twinAtIndex(j) {
    return j <= cacheLimit ? dead[j] === 0 : twin(6 * j);
}

let rows;
if (process.argv[2]) {
    rows = fs.readFileSync(process.argv[2], "utf8").trim().split(/\r?\n/)
        .filter(line => line.trim() && !line.trim().startsWith("#"))
        .map(line => line.trim().split(/\s+/).map(Number));
    assert.equal(rows.length, 25_000);
}
const exceptions = [];
let maxT = 0, recordPrime = 0;
for (const [i, p] of primes.entries()) {
    if (p < 5) {
        const k = p === 2 ? 0 : 1;
        assert(twin(p * (p - k)));
        for (let j = 0; j < k; j++) assert(!twin(p * (p - j)));
        if (rows) assert.deepEqual(rows[i], [i + 1, k]);
        continue;
    }
    const last = Math.floor(p / 6);
    let t = 1;
    while (t <= last && !twinAtIndex(p * t)) t++;
    if (t > last) exceptions.push(p);
    else if (t > maxT) { maxT = t; recordPrime = p; }
    if (rows && i < rows.length) {
        let s = last;
        while (s > 0 && !twin(p * 6 * s)) s--;
        assert.deepEqual(rows[i], [i + 1, s ? p - 6 * s : -1]);
    }
}
const expected = [5, 11, 13, 31, 37, 53, 61, 73, 79, 97, 127];
assert.deepEqual(exceptions, expected);
for (const p of expected) {
    for (let k = 0; k < p; k++) assert(!twin(p * (p - k)));
}
for (const [p, q] of [[3, 5], ...expected.map(p => [p, p === 5 ? 11 : p <= 37 ? 41 : 137])]) {
    assert(p < q && q + 2 < p * p && twin(q + 1));
}
console.log(JSON.stringify({limit, primeCount: primes.length, lastPrime: primes.at(-1),
    prime25000: primes[24999], exceptions, maxT, recordPrime,
    recordCenter: 6 * maxT * recordPrime, oeisRowsCompared: rows?.length ?? 0}, null, 2));
