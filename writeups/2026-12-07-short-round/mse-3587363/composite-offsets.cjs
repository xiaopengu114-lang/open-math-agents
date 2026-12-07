// node composite-offsets.cjs [N]   (integer 5 <= N <= 150000)
// For composite k < n, every prime exponent e of a putative power
// must also make k an e-th power. See result.md for the valuation proof.
'use strict';
const limit = Number(process.argv[2] ?? 150000);
if (!Number.isInteger(limit) || limit < 5 || limit > 150000)
  throw Error('limit must be an integer from 5 through 150000');

function prime(x) {
  if (x < 2) return false;
  for (let d = 2; d * d <= x; ++d)
    if (x % d === 0) return false;
  return true;
}

function makeModuli(e) {
  const tests = [];
  for (let q = limit + 1; tests.length < 32; ++q) {
    if ((q - 1) % e !== 0 || !prime(q)) continue;
    if (q * q > Number.MAX_SAFE_INTEGER) throw Error('unsafe modulus');
    const powers = new Uint8Array(q);
    for (let x = 0; x < q; ++x) {
      let y = 1;
      for (let j = 0; j < e; ++j) y = (y * x) % q;
      powers[y] = 1;
    }
    tests.push({q, powers, factorial: 1});
  }
  return tests;
}

let total = 0;
for (let e = 2; 2 ** e < limit; ++e) {
  if (!prime(e)) continue;
  const shifts = [];
  for (let c = 2; ; ++c) {
    let k = 1;
    for (let j = 0; j < e && k < limit; ++j) k *= c;
    if (k >= limit) break;
    shifts.push(k);
  }
  const tests = makeModuli(e);
  let tested = 0, maxTests = 0;
  for (let n = 1; n <= limit; ++n) {
    for (const t of tests) t.factorial = (t.factorial * n) % t.q;
    for (const k of shifts) {
      if (k >= n) break;
      let i = 0;
      while (i < tests.length) {
        const t = tests[i];
        if (!t.powers[(t.factorial + k) % t.q]) break;
        ++i;
      }
      if (i === tests.length) throw Error(`unresolved n=${n} k=${k} e=${e}`);
      maxTests = Math.max(maxTests, i + 1);
      ++tested;
    }
  }
  console.log(`e=${e}  excluded=${tested}  max_moduli_used=${maxTests}`);
  total += tested;
}
console.log(`PASS composite offsets through n=${limit}; excluded triples=${total}`);
