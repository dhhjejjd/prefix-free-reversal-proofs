// Reconstruct the two input letters. The terminal is k and the sink is k+1.
"use strict";
const assert = require("node:assert/strict");

function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a;
}

function automaton(long, short, fixed) {
  const k = long + short + fixed;
  const rotate = Array.from({length: k + 2}, (_, i) => i);
  const bridge = rotate.slice();
  const offset = gcd(long, short);
  const shift = short === 3 ? 0 : 1;
  const port = offset === 1 ? 2 : 1;
  for (let x = 0; x < long; x++) rotate[x] = (x + 1) % long;
  for (let j = 0; j < short; j++) {
    rotate[long + j] = long + (j + 1) % short;
    bridge[long + j] = j === 0 || j === offset ? 1 : long + (j + shift) % short;
  }
  bridge[0] = k;
  bridge[1] = long + shift;
  if (fixed) {
    bridge[long + port] = long + short;
    for (let j = 0; j < fixed; j++)
      bridge[long + short + j] = j + 1 < fixed ? long + short + j + 1 : long + (port + shift) % short;
  }
  rotate[k] = bridge[k] = k + 1;
  return [rotate, bridge];
}

function checkInput(letters, k) {
  const states = letters[0].map((_, i) => i);
  const reached = new Set([0]);
  for (const q of reached) for (const f of letters) reached.add(f[q]);
  assert.equal(reached.size, states.length, "input accessibility");
  let block = states.map(i => Number(i === k));
  for (;;) {
    const ids = new Map();
    const refined = states.map(i => {
      const key = [block[i], ...letters.map(f => block[f[i]])].join(",");
      if (!ids.has(key)) ids.set(key, ids.size);
      return ids.get(key);
    });
    if (ids.size === new Set(block).size) {
      assert.equal(ids.size, states.length, "input minimality");
      return;
    }
    block = refined;
  }
}

// Split the target mask into two parts. Each table stores the exact preimage
// of one part under a single letter, including a zero contribution from sink.
function inverseTable(f, k, start, width) {
  const singleton = Array(width).fill(0);
  for (let q = 0; q < k; q++) {
    const bit = f[q] - start;
    if (bit >= 0 && bit < width) singleton[bit] |= 1 << q;
  }
  const table = new Int32Array(2 ** width);
  for (let mask = 1; mask < table.length; mask++)
    table[mask] = table[mask & (mask - 1)] | singleton[31 - Math.clz32(mask & -mask)];
  return table;
}

function verify(long, r, letters, allowed) {
  const k = long + r;
  assert.ok(k <= 22, "this replay is sized for the listed examples");
  checkInput(letters, k);
  const split = Math.floor(k / 2);
  const lowMask = 2 ** split - 1;
  const tables = letters.map(f => [
    inverseTable(f, k, 0, split), inverseTable(f, k, split, k - split)
  ]);
  const seen = new Uint8Array(2 ** k);
  const queue = new Int32Array(seen.length);
  let length = 0;
  function insert(mask) {
    if (!seen[mask]) { seen[mask] = 1; queue[length++] = mask; }
  }
  for (const f of letters) {
    let seed = 0;
    for (let q = 0; q < k; q++) if (f[q] === k) seed |= 1 << q;
    insert(seed);
  }
  for (let i = 0; i < length; i++) {
    const mask = queue[i];
    for (const [lo, hi] of tables) insert(lo[mask & lowMask] | hi[mask >>> split]);
  }
  const longMask = 2 ** long - 1;
  for (let mask = 0; mask < seen.length; mask++)
    if (Boolean(seen[mask]) !== allowed(longMask ^ (mask & longMask)))
      throw Error("unexpected reachable status for mask " + mask);
  return length + 1; // initial reverse singleton {terminal}
}

for (const [long, short, fixed] of [[7,3,0],[8,3,0],[8,3,1],[7,3,2],[8,3,3],[7,5,0],[8,5,2],[10,7,2],[12,9,0],[12,9,1]]) {
  const count = verify(long, short + fixed, automaton(long, short, fixed), holes => holes !== 0);
  assert.equal(count, 1 + (2 ** long - 1) * 2 ** (short + fixed));
  console.log("odd-ring", long, short, fixed, count);
}

// Three permutations in the fixed (long=8, r=4, spacing=4) family.
const permutations = [[0,1,2,3,4,5,6,7],[0,2,3,1,4,5,6,7],[0,4,2,3,1,5,6,7]];
for (const [i, pi] of permutations.entries()) {
  const [p, b] = automaton(8,3,1);
  for (let j = 0; j < 8; j++) b[j] = pi[j];
  b[0] = 12; b[4] = 8; b[8] = b[9] = pi[4];
  const count = verify(8, 4, [p,b], holes => {
    const support = [0,1,2,3].filter(j => holes & (17 << j)).length;
    return support >= [4,2,1][i];
  });
  assert.equal(count, [1297,3889,4081][i]);
  console.log("twisted", i, count);
}
