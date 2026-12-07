// Run with Node.js: node interval.cjs
"use strict";
const assert = require("node:assert/strict");
const chain = [
    5n, 11n, 101n, 10007n, 1000037n,
    1324810241n,
    56104663581196289n,
    21260228605481278878055219068929n,
    158077912607504407798757165856564536161558681227957895169n,
    175926118118200850795600611689590724013976821592471227069193416890213115125156411944977814177275633991681n,
];

function gcd(x, y) {
    while (y !== 0n) [x, y] = [y, x % y];
    return x < 0n ? -x : x;
}
function modPower(base, exponent, n) {
    let result = 1n;
    while (exponent > 0n) {
        if (exponent % 2n) result = result * base % n;
        base = base * base % n;
        exponent /= 2n;
    }
    return result;
}
const smallPrimes = [];
for (let d = 2n; d <= 2000n; d++)
    if (smallPrimes.every(r => d % r !== 0n)) smallPrimes.push(d);

function provePrime(n) {
    if (n <= 2000n ** 2n) {
        assert(n >= 2n && smallPrimes.every(d => d * d > n || n % d !== 0n));
        return;
    }
    let remainder = n - 1n;
    const factors = [];
    for (const r of smallPrimes) {
        if (remainder % r !== 0n) continue;
        factors.push(r);
        do { remainder /= r; } while (remainder % r === 0n);
    }
    const knownPart = (n - 1n) / remainder;
    assert(knownPart * knownPart > n, "insufficient factored part");
    for (const r of factors) {
        let a = 2n;
        while (a < 50n) {
            if (modPower(a, n - 1n, n) === 1n &&
                gcd(modPower(a, (n - 1n) / r, n) - 1n, n) === 1n) break;
            a++;
        }
        assert(a < 50n, "missing order witness for factor " + r);
    }
}
let previous = 3n;
for (const q of chain) {
    provePrime(q);
    provePrime(q + 2n);
    assert(previous < q && q + 2n < previous * previous);
    previous = q;
}
assert(previous > 10n ** 104n);
console.log("Verified " + chain.length + " twin pairs. Every integer 3 <= x < " +
    previous + " admits a pair strictly inside (x, x^2).");
