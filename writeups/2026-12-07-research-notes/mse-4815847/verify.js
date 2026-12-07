// Exact exclusion for one last-row index N. Requires Node.js, no packages.
// Usage: node verify.js N [depth] [firstBottomPrefix] [lastBottomPrefix]
"use strict";
const [N, depth = 32, first = 1, last = Math.floor((N - 1) / 2)] =
    process.argv.slice(2).map(Number);
if (![N, depth, first, last].every(Number.isSafeInteger) ||
    N < 2 || N > 32768 || depth < 1 || depth > 256 ||
    first < 1 || last > Math.floor((N - 1) / 2) || last < first - 1)
    throw Error("Invalid arguments");
const D = Math.min(depth, N - 2);
const rows = new Map();
function rowPrefix(r, k) {
    if (k <= 0) return 0n;
    const total = (1n << BigInt(r)) - 2n;
    if (k >= r - 1) return total;
    if (2 * k >= r) return total - rowPrefix(r, r - k - 1);
    if (!rows.has(r)) {
        const prefix = [0n];
        let coefficient = 1n;
        for (let i = 1; 2 * i < r; ++i) {
            coefficient = coefficient * BigInt(r - i + 1) / BigInt(i);
            prefix.push(prefix[i - 1] + coefficient);
        }
        rows.set(r, prefix);
    }
    return rows.get(r)[k];
}
function totalThrough(r) {
    return r < 2 ? 0n : (1n << BigInt(r + 1)) - BigInt(2 * r + 2);
}
const restBound = totalThrough(N - D - 1);
let candidatePairs = 0, deeperNodes = 0, unresolved = 0;
const examples = [];
function flag(t, path) {
    ++unresolved;
    if (examples.length < 5) examples.push({t, path: path.slice()});
}
// The strict open strip for row i is m_i < z_i < m_i+1, z_i=z_0+i*v.
// The fractions lo and hi bound v strictly. At row j>i, extrapolation gives
// the following integer bounds for floor(z_j). Using one strip suffices for
// sound bounds. Intersections of all strips are tested when adding a row.
function checkPath(t, path, loNum, loDen, hiNum, hiDen, need) {
    ++deeperNodes;
    const i = path.length - 1, m = path[i];
    if (need < 0n) return;
    function bounds(j) {
        const distance = j - i;
        return [m + Math.floor(distance * loNum / loDen),
                m + Math.ceil(distance * hiNum / hiDen)];
    }
    let minimum = 0n, maximum = 0n, exhausted = false;
    for (let j = i + 1; j <= D; ++j) {
        const [l, h] = bounds(j);
        if (h <= 0 && hiNum <= 0) { exhausted = true; break; }
        minimum += rowPrefix(N - j, l);
        if (minimum > need) return;
        maximum += rowPrefix(N - j, h);
    }
    if (!exhausted && !(hiNum <= 0 && bounds(D + 1)[1] <= 0))
        maximum += restBound;
    if (maximum < need) return;
    if (i === D || (exhausted && bounds(i + 1)[1] <= 0)) {
        flag(t, path);
        return;
    }
    const j = i + 1;
    const [low, high] = bounds(j);
    for (let k = low; k <= high; ++k) {
        let ln = loNum, ld = loDen, hn = hiNum, hd = hiDen;
        for (let a = 0; a < j; ++a) {
            const den = j - a, d = k - path[a];
            if ((d - 1) * ld > ln * den) { ln = d - 1; ld = den; }
            if ((d + 1) * hd < hn * den) { hn = d + 1; hd = den; }
        }
        if (ln * hd >= hn * ld) continue;
        path.push(k);
        checkPath(t, path, ln, ld, hn, hd, need - rowPrefix(N - j, k));
        path.pop();
    }
}
for (let t = first; t <= last; ++t) {
    // The two parity cases of the central bottom prefix are proved in result.md.
    if (t === Math.floor((N - 1) / 2)) continue;
    const m0 = N - t - 1;
    const target = rowPrefix(N, t) - BigInt(N - 1);
    // q is floor(z_1). For the two endpoint strips, the extrapolated
    // upper envelope is increasing in q, allowing a binary search.
    function upperCanReach(q) {
        const vmax = q + 1 - m0;
        let mass = 0n;
        for (let j = 1; j <= D; ++j) {
            const high = q + (j - 1) * vmax;
            if (high <= 0 && vmax <= 0) return false;
            mass += rowPrefix(N - j, high);
            if (mass >= target) return true;
        }
        return !(vmax <= 0 && q + D * vmax <= 0) && mass + restBound >= target;
    }
    let left = 1, right = N - 2;
    while (left < right) {
        const mid = Math.floor((left + right) / 2);
        if (upperCanReach(mid)) right = mid;
        else left = mid + 1;
    }
    for (let q = left; q <= N - 3; ++q) {
        // At odd N=2m+1, y_0<m<y_1 and t=m-1 give a discrete gap.
        if (N % 2 && t === (N - 3) / 2 && q <= t) continue;
        const firstMass = rowPrefix(N - 1, q);
        if (firstMass > target) break;
        const vmin = q - 1 - m0;
        let lowerMass = firstMass;
        for (let j = 2; j <= D && lowerMass <= target; ++j) {
            const low = q + (j - 1) * vmin;
            if (low <= 0 && vmin <= 0) break;
            lowerMass += rowPrefix(N - j, low);
        }
        if (lowerMass > target) break;
        ++candidatePairs;
        checkPath(t, [m0, q], vmin, 1, q + 1 - m0, 1, target - firstMass);
    }
}
console.log(JSON.stringify({N, depth: D, first, last, candidatePairs, deeperNodes, unresolved, examples}));
if (unresolved) process.exitCode = 2;
