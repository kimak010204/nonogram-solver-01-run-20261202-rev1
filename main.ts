// Nonogram solver.
// Strategy: belief propagation over the row/column constraints (weighted
// forward-backward marginals per line, iterated to a fixed point) gives a
// probability for every cell. Cells the propagation is confident about are
// fixed, and an exact depth-first search (line solving to a fixed point,
// single-cell probing, branching on the most constrained line's placements)
// finishes the rest. If a confidence threshold fails, a lower one is tried;
// if propagation is not enough, the search runs on its own. Deterministic:
// fixed iteration counts, fixed orders, fixed work budgets, no wall clock,
// no randomness. Node 22, built-ins only, no dependencies, no network.
//
// Usage: MAKEFUN_INPUT_DIR=<dir> MAKEFUN_OUTPUT_DIR=<dir> node main.ts
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;
const INF = 1e9;
const NEG = -1e100;

// ---------- puzzle parsing ----------
function parsePuzzle(text) {
  const lines = text.split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => {
    const t = (l || '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]));
  return { width, height, rows, cols };
}

function clueOf(cells) {
  const out = [];
  let run = 0;
  for (const c of cells) {
    if (c) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}

const sameClue = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);

// Independent check that a 0/1 grid satisfies every clue.
function verifyGrid(puzzle, g) {
  const { width: W, height: H, rows, cols } = puzzle;
  for (let y = 0; y < H; y++) {
    const row = [];
    for (let x = 0; x < W; x++) row.push(g[y * W + x] === 1);
    if (!sameClue(clueOf(row), rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    const col = [];
    for (let y = 0; y < H; y++) col.push(g[y * W + x] === 1);
    if (!sameClue(clueOf(col), cols[x])) return false;
  }
  return true;
}

// ---------- exact line analysis ----------
// Analyse one line of length n with the given clues against known cells
// (array of UNKNOWN/FILLED/EMPTY). `buf` holds reusable scratch arrays.
// Returns null on contradiction, else { canFill, canEmpty, count } where
// canFill[i] is 1 when cell i may be filled in some placement consistent
// with the known cells, canEmpty[i] likewise, and count is the number of
// consistent placements (capped at INF). Runs in O(n * k) time.
function analyseLine(clues, known, n, buf) {
  const k = clues.length;
  const W = k + 1;
  const { fwd, bwd, cnt, pref, diff } = buf;
  for (let i = 0; i < n; i++) pref[i + 1] = pref[i] + (known[i] === EMPTY ? 1 : 0);
  const blockOk = (s, e) => pref[e + 1] - pref[s] === 0;

  fwd.fill(0, 0, (n + 1) * W);
  cnt.fill(0, 0, (n + 1) * W);
  fwd[0] = 1;
  cnt[0] = 1;
  for (let i = 1; i <= n; i++) {
    const row = i * W;
    const prev = (i - 1) * W;
    if (known[i - 1] !== FILLED) {
      fwd[row] = fwd[prev];
      cnt[row] = cnt[prev];
    }
    for (let j = 1; j <= k; j++) {
      const c = clues[j - 1];
      let ok = 0;
      let ways = 0;
      if (known[i - 1] !== FILLED) {
        if (fwd[prev + j]) ok = 1;
        ways += cnt[prev + j];
      }
      if (i >= c && blockOk(i - c, i - 1)) {
        if (i - c === 0) {
          if (j === 1) { ok = 1; ways += 1; }
        } else if (known[i - c - 1] !== FILLED && fwd[(i - c - 1) * W + j - 1]) {
          ok = 1;
          ways += cnt[(i - c - 1) * W + j - 1];
        }
      }
      fwd[row + j] = ok;
      cnt[row + j] = ways > INF ? INF : ways;
    }
  }
  const total = cnt[n * W + k];
  if (total === 0) return null;

  bwd.fill(0, 0, (n + 1) * W);
  bwd[n * W + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const row = i * W;
    const next = (i + 1) * W;
    if (known[i] !== FILLED) bwd[row + k] = bwd[next + k];
    for (let j = 0; j < k; j++) {
      const c = clues[j];
      let ok = 0;
      if (known[i] !== FILLED && bwd[next + j]) ok = 1;
      if (i + c <= n && blockOk(i, i + c - 1)) {
        if (i + c === n) {
          if (j === k - 1) ok = 1;
        } else if (known[i + c] !== FILLED && bwd[(i + c + 1) * W + j + 1]) {
          ok = 1;
        }
      }
      bwd[row + j] = ok;
    }
  }

  const canFill = buf.canFill;
  const canEmpty = buf.canEmpty;
  canFill.fill(0, 0, n);
  canEmpty.fill(0, 0, n);
  for (let p = 0; p < n; p++) {
    if (known[p] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[p * W + j] && bwd[(p + 1) * W + j]) { canEmpty[p] = 1; break; }
    }
  }
  diff.fill(0, 0, n + 1);
  for (let j = 0; j < k; j++) {
    const c = clues[j];
    for (let s = 0; s + c <= n; s++) {
      if (!blockOk(s, s + c - 1)) continue;
      if (s === 0) {
        if (j !== 0) continue;
      } else if (!fwd[(s - 1) * W + j] || known[s - 1] === FILLED) {
        continue;
      }
      if (s + c === n) {
        if (j !== k - 1) continue;
      } else if (known[s + c] === FILLED || !bwd[(s + c + 1) * W + j + 1]) {
        continue;
      }
      diff[s]++;
      diff[s + c]--;
    }
  }
  let run = 0;
  for (let p = 0; p < n; p++) {
    run += diff[p];
    if (run > 0) canFill[p] = 1;
  }
  return { canFill, canEmpty, count: total };
}

// ---------- exact solver state ----------
function makeSolver(puzzle) {
  const { width: W, height: H, rows, cols } = puzzle;
  const grid = new Int8Array(W * H);
  const maxN = Math.max(W, H);
  let maxK = 0;
  for (const c of rows) maxK = Math.max(maxK, c.length);
  for (const c of cols) maxK = Math.max(maxK, c.length);
  const size = (maxN + 1) * (maxK + 1);
  const buf = {
    fwd: new Uint8Array(size),
    bwd: new Uint8Array(size),
    cnt: new Float64Array(size),
    pref: new Int32Array(maxN + 1),
    diff: new Int32Array(maxN + 1),
    canFill: new Uint8Array(maxN),
    canEmpty: new Uint8Array(maxN),
  };
  return { W, H, rows, cols, grid, buf, lineKnown: new Uint8Array(maxN) };
}

function solveLineInto(s, isRow, idx, changed) {
  const { W, H, rows, cols, grid, buf, lineKnown } = s;
  const clues = isRow ? rows[idx] : cols[idx];
  const n = isRow ? W : H;
  for (let i = 0; i < n; i++) {
    lineKnown[i] = grid[isRow ? idx * W + i : i * W + idx];
  }
  const res = analyseLine(clues, lineKnown, n, buf);
  if (res === null) return -1;
  let any = 0;
  for (let i = 0; i < n; i++) {
    const pos = isRow ? idx * W + i : i * W + idx;
    if (grid[pos] !== UNKNOWN) continue;
    if (!res.canFill[i] && !res.canEmpty[i]) return -1;
    if (!res.canFill[i]) {
      grid[pos] = EMPTY;
      changed.push(pos);
      any = 1;
    } else if (!res.canEmpty[i]) {
      grid[pos] = FILLED;
      changed.push(pos);
      any = 1;
    }
  }
  return any;
}

// Propagate to a fixed point. Returns 'solved' | 'stuck' | 'contradiction'.
// The queue must drain fully before 'solved' is reported, so a grid that
// violates a clue is never mistaken for a solution.
function propagate(s, work) {
  const { W, H, grid } = s;
  const totalLines = H + W;
  const inQueue = new Uint8Array(totalLines);
  const queue = [];
  for (let i = 0; i < totalLines; i++) { queue.push(i); inQueue[i] = 1; }
  let head = 0;
  const changed = [];
  let unknown = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknown++;
  while (head < queue.length) {
    const key = queue[head++];
    inQueue[key] = 0;
    const isRow = key < H;
    const idx = isRow ? key : key - H;
    changed.length = 0;
    work.n++;
    const r = solveLineInto(s, isRow, idx, changed);
    if (r === -1) return 'contradiction';
    if (r === 1) {
      unknown -= changed.length;
      for (const pos of changed) {
        const y = (pos / W) | 0;
        const x = pos % W;
        if (!inQueue[y]) { queue.push(y); inQueue[y] = 1; }
        const ck = H + x;
        if (!inQueue[ck]) { queue.push(ck); inQueue[ck] = 1; }
      }
    }
  }
  return unknown === 0 ? 'solved' : 'stuck';
}

function isSolved(s) {
  for (let i = 0; i < s.grid.length; i++) if (s.grid[i] === UNKNOWN) return false;
  return true;
}

function linePlacementCount(s, isRow, idx, work) {
  const { W, H, rows, cols, grid, buf, lineKnown } = s;
  const clues = isRow ? rows[idx] : cols[idx];
  const n = isRow ? W : H;
  for (let i = 0; i < n; i++) {
    lineKnown[i] = grid[isRow ? idx * W + i : i * W + idx];
  }
  work.n++;
  const res = analyseLine(clues, lineKnown, n, buf);
  if (res === null) return -1;
  return res.count;
}

// Enumerate all placements of a line consistent with known cells, calling
// `cb(mask)` for each (mask: Uint8Array length n, 1 = filled). Stops early
// if cb returns false. Deterministic order: leftmost block starts first.
function enumPlacements(clues, known, n, cb) {
  const k = clues.length;
  const mask = new Uint8Array(n);
  const pref = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) pref[i + 1] = pref[i] + (known[i] === EMPTY ? 1 : 0);
  const blockOk = (a, b) => pref[b + 1] - pref[a] === 0;
  const gapOk = (a, b) => {
    for (let i = a; i <= b; i++) if (known[i] === FILLED) return false;
    return true;
  };
  function rec(j, pos) {
    // Cell pos-1 is the separator after the previous block: it must be empty.
    if (pos > 0 && known[pos - 1] === FILLED) return true;
    if (j === k) {
      if (!gapOk(pos, n - 1)) return true;
      return cb(mask);
    }
    const c = clues[j];
    let rest = 0;
    for (let t = j + 1; t < k; t++) rest += clues[t] + 1;
    const lastStart = n - c - rest;
    for (let st = pos; st <= lastStart; st++) {
      if (st > pos && known[st - 1] === FILLED) break;
      if (!gapOk(pos, st - 1)) break;
      if (!blockOk(st, st + c - 1)) continue;
      for (let i = st; i < st + c; i++) mask[i] = 1;
      const go = rec(j + 1, st + c + 1);
      for (let i = st; i < st + c; i++) mask[i] = 0;
      if (go === false) return false;
    }
    return true;
  }
  rec(0, 0);
}

// Pick the undecided line with the fewest placements (>1). Returns
// { isRow, idx, count }, null when no undecided line has 1 < count <= cap,
// or { bad: true } when a line contradicts.
function pickBranchLine(s, work, cap) {
  const { W, H, grid } = s;
  let best = null;
  for (let r = 0; r < H; r++) {
    let undecided = false;
    for (let x = 0; x < W; x++) if (grid[r * W + x] === UNKNOWN) { undecided = true; break; }
    if (!undecided) continue;
    const c = linePlacementCount(s, true, r, work);
    if (c === -1) return { bad: true };
    if (c > 1 && c <= cap && (best === null || c < best.count)) {
      best = { isRow: true, idx: r, count: c };
      if (c === 2) return best;
    }
  }
  for (let cIdx = 0; cIdx < W; cIdx++) {
    let undecided = false;
    for (let y = 0; y < H; y++) if (grid[y * W + cIdx] === UNKNOWN) { undecided = true; break; }
    if (!undecided) continue;
    const c = linePlacementCount(s, false, cIdx, work);
    if (c === -1) return { bad: true };
    if (c > 1 && c <= cap && (best === null || c < best.count)) {
      best = { isRow: false, idx: cIdx, count: c };
      if (c === 2) return best;
    }
  }
  return best;
}

// Try to fix unknown cells by probing: set a cell, propagate a copy; a
// contradiction proves the opposite value. Bounded by `budget`.
function probe(s, work, budget) {
  const { W, H, grid } = s;
  const branch = pickBranchLine(s, work, INF);
  if (branch && branch.bad) return 'contradiction';
  const cells = [];
  if (branch) {
    const n = branch.isRow ? W : H;
    for (let i = 0; i < n; i++) {
      const pos = branch.isRow ? branch.idx * W + i : i * W + branch.idx;
      if (grid[pos] === UNKNOWN) cells.push(pos);
    }
  }
  if (cells.length === 0) {
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) cells.push(i);
  }
  let fixed = 0;
  for (const pos of cells) {
    if (work.n > budget) return fixed > 0 ? 'progress' : 'stuck';
    if (grid[pos] !== UNKNOWN) continue;
    for (const val of [FILLED, EMPTY]) {
      if (work.n > budget) return fixed > 0 ? 'progress' : 'stuck';
      const copy = { ...s, grid: grid.slice() };
      copy.grid[pos] = val;
      const st = propagate(copy, work);
      if (st === 'solved') {
        s.grid.set(copy.grid);
        return 'solved';
      }
      if (st === 'contradiction') {
        grid[pos] = val === FILLED ? EMPTY : FILLED;
        fixed++;
        const st2 = propagate(s, work);
        if (st2 === 'solved') return 'solved';
        if (st2 === 'contradiction') return 'contradiction';
        break;
      }
    }
    if (fixed >= 8) return 'progress';
  }
  return fixed > 0 ? 'progress' : 'stuck';
}

// Depth-first search with propagation. Probing runs only at shallow depth.
// Returns the solved solver state, or null when the budget is exhausted.
function search(s, work, budget, depth) {
  work.nodes++;
  if (work.n > budget) return null;
  const st = propagate(s, work);
  if (st === 'solved') return s;
  if (st === 'contradiction') return null;
  if (work.n > budget) return null;
  if (depth <= 1) {
    const pr = probe(s, work, budget);
    if (pr === 'solved') return s;
    if (pr === 'contradiction') return null;
    if (pr === 'progress') return search(s, work, budget, depth);
  }
  if (work.n > budget) return null;
  const branch = pickBranchLine(s, work, 64);
  if (branch && branch.bad) return null;
  if (branch) {
    const { W, H, rows, cols, grid, lineKnown } = s;
    const clues = branch.isRow ? rows[branch.idx] : cols[branch.idx];
    const n = branch.isRow ? W : H;
    for (let i = 0; i < n; i++) {
      lineKnown[i] = grid[branch.isRow ? branch.idx * W + i : i * W + branch.idx];
    }
    const knownCopy = lineKnown.slice(0, n);
    let answer = null;
    enumPlacements(clues, knownCopy, n, (mask) => {
      if (answer) return false;
      if (work.n > budget) return false;
      const child = { ...s, grid: grid.slice() };
      for (let i = 0; i < n; i++) {
        const pos = branch.isRow ? branch.idx * W + i : i * W + branch.idx;
        child.grid[pos] = mask[i] ? FILLED : EMPTY;
      }
      const got = search(child, work, budget, depth + 1);
      if (got) { answer = got; return false; }
      return true;
    });
    return answer;
  }
  const g = s.grid;
  let pos = -1;
  for (let i = 0; i < g.length; i++) if (g[i] === UNKNOWN) { pos = i; break; }
  if (pos === -1) return isSolved(s) ? s : null;
  for (const val of [FILLED, EMPTY]) {
    if (work.n > budget) return null;
    const child = { ...s, grid: g.slice() };
    child.grid[pos] = val;
    const got = search(child, work, budget, depth + 1);
    if (got) return got;
  }
  return null;
}

// ---------- belief propagation ----------
// Weighted forward-backward for one line: w0[i]/w1[i] are the per-cell
// weights for empty/filled (the other direction's messages). Fills marg1
// with P(cell i filled | line constraint, weights). `sc` holds reusable
// scratch arrays. Returns false when no placement has positive weight.
function lineMarginals(clues, w0, w1, n, sc) {
  const k = clues.length;
  const W = k + 1;
  const { f, b, lw0, lw1, pref1, diff1, marg1 } = sc;
  for (let i = 0; i < n; i++) {
    lw0[i] = Math.log(w0[i] < 1e-9 ? 1e-9 : w0[i] > 1 - 1e-9 ? 1 - 1e-9 : w0[i]);
    lw1[i] = Math.log(w1[i] < 1e-9 ? 1e-9 : w1[i] > 1 - 1e-9 ? 1 - 1e-9 : w1[i]);
  }
  pref1[0] = 0;
  for (let i = 0; i < n; i++) pref1[i + 1] = pref1[i] + lw1[i];
  const blockW = (s, e) => pref1[e + 1] - pref1[s];
  const lse = (a, b2) => {
    if (a === NEG) return b2;
    if (b2 === NEG) return a;
    const m = a > b2 ? a : b2;
    return m + Math.log(Math.exp(a - m) + Math.exp(b2 - m));
  };
  f.fill(NEG, 0, (n + 1) * W);
  f[0] = 0;
  for (let i = 1; i <= n; i++) {
    const row = i * W;
    const prev = (i - 1) * W;
    for (let j = 0; j <= k; j++) {
      if (f[prev + j] !== NEG) f[row + j] = f[prev + j] + lw0[i - 1];
    }
    for (let j = 1; j <= k; j++) {
      const c = clues[j - 1];
      if (i < c) continue;
      let base;
      if (i - c === 0) {
        if (j !== 1) continue;
        base = 0;
      } else {
        if (f[(i - c - 1) * W + j - 1] === NEG) continue;
        base = f[(i - c - 1) * W + j - 1] + lw0[i - c - 1];
      }
      f[row + j] = lse(f[row + j], base + blockW(i - c, i - 1));
    }
  }
  const logZ = f[n * W + k];
  if (logZ === NEG) return false;
  b.fill(NEG, 0, (n + 1) * W);
  b[n * W + k] = 0;
  for (let i = n - 1; i >= 0; i--) {
    const row = i * W;
    const next = (i + 1) * W;
    for (let j = 0; j <= k; j++) {
      if (b[next + j] !== NEG) b[row + j] = b[next + j] + lw0[i];
    }
    for (let j = 0; j < k; j++) {
      const c = clues[j];
      if (i + c > n) continue;
      let base;
      if (i + c === n) {
        if (j !== k - 1) continue;
        base = 0;
      } else {
        if (b[(i + c + 1) * W + j + 1] === NEG) continue;
        base = b[(i + c + 1) * W + j + 1] + lw0[i + c];
      }
      b[row + j] = lse(b[row + j], base + blockW(i, i + c - 1));
    }
  }
  // P(cell = 1): sum over block placements covering it, via range adds.
  diff1.fill(0, 0, n + 1);
  for (let j = 0; j < k; j++) {
    const c = clues[j];
    for (let s = 0; s + c <= n; s++) {
      let before;
      if (s === 0) {
        if (j !== 0) continue;
        before = 0;
      } else {
        if (f[(s - 1) * W + j] === NEG) continue;
        before = f[(s - 1) * W + j] + lw0[s - 1];
      }
      let after;
      if (s + c === n) {
        if (j !== k - 1) continue;
        after = 0;
      } else {
        if (b[(s + c + 1) * W + j + 1] === NEG) continue;
        after = b[(s + c + 1) * W + j + 1] + lw0[s + c];
      }
      const wgt = Math.exp(before + blockW(s, s + c - 1) + after - logZ);
      diff1[s] += wgt;
      diff1[s + c] -= wgt;
    }
  }
  let run = 0;
  for (let p = 0; p < n; p++) {
    run += diff1[p];
    marg1[p] = run;
  }
  // P(cell = 0): sum over block counts of the gap path through the cell.
  for (let p = 0; p < n; p++) {
    let s0 = 0;
    for (let j = 0; j <= k; j++) {
      if (f[p * W + j] === NEG || b[(p + 1) * W + j] === NEG) continue;
      s0 += Math.exp(f[p * W + j] + lw0[p] + b[(p + 1) * W + j] - logZ);
    }
    const p1 = marg1[p];
    marg1[p] = p1 / (p1 + s0);
  }
  return true;
}

// One belief-propagation run. `init` optionally carries messages to warm
// start from ({ msgR, msgC }). `bud` is a work counter ({ used, cap }):
// each line marginal costs 4 units, and the run stops early when the budget
// is spent (returning the beliefs so far). Runs at most `iters` sweeps,
// stopping early when beliefs stop changing (deterministic rule, not wall
// clock). Returns { belief, msgR, msgC, fail }.
function runBP(puzzle, iters, damp, init, bud, fixed) {
  const { width: W, height: H, rows, cols } = puzzle;
  const N = W * H;
  const msgR = init ? init.msgR.slice() : new Float64Array(N).fill(0.5);
  const msgC = init ? init.msgC.slice() : new Float64Array(N).fill(0.5);
  // `fixed` holds cells already decided (1 filled, 2 empty): their messages
  // stay clamped to that value, so later rounds treat them as hard facts.
  if (fixed) {
    for (let i = 0; i < N; i++) {
      if (fixed[i] === 1) { msgR[i] = 1 - 1e-6; msgC[i] = 1 - 1e-6; }
      else if (fixed[i] === 2) { msgR[i] = 1e-6; msgC[i] = 1e-6; }
    }
  }
  const newMsgR = new Float64Array(N);
  const newMsgC = new Float64Array(N);
  let maxK = 0;
  for (const c of rows) maxK = Math.max(maxK, c.length);
  for (const c of cols) maxK = Math.max(maxK, c.length);
  const maxN = Math.max(W, H);
  const size = (maxN + 1) * (maxK + 1);
  const sc = {
    f: new Float64Array(size),
    b: new Float64Array(size),
    lw0: new Float64Array(maxN),
    lw1: new Float64Array(maxN),
    pref1: new Float64Array(maxN + 1),
    diff1: new Float64Array(maxN + 1),
    marg1: new Float64Array(maxN),
  };
  const w0 = new Float64Array(maxN);
  const w1 = new Float64Array(maxN);
  const clamp = (v) => (v < 1e-6 ? 1e-6 : v > 1 - 1e-6 ? 1 - 1e-6 : v);
  for (let it = 0; it < iters; it++) {
    if (bud && (bud.used >= bud.cap || bud.g.used >= bud.g.cap)) break;
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) {
        const m = clamp(msgC[y * W + x]);
        w1[x] = m;
        w0[x] = 1 - m;
      }
      if (bud) { bud.used += 4; bud.g.used += 4; }
      if (!lineMarginals(rows[y], w0, w1, W, sc)) return { fail: true };
      for (let x = 0; x < W; x++) {
        const m = clamp(msgC[y * W + x]);
        const p1 = sc.marg1[x];
        const out = p1 / m;
        const out0 = (1 - p1) / (1 - m);
        newMsgR[y * W + x] = damp * msgR[y * W + x] + (1 - damp) * clamp(out / (out + out0));
      }
    }
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) {
        const m = clamp(msgR[y * W + x]);
        w1[y] = m;
        w0[y] = 1 - m;
      }
      if (bud) { bud.used += 4; bud.g.used += 4; }
      if (!lineMarginals(cols[x], w0, w1, H, sc)) return { fail: true };
      for (let y = 0; y < H; y++) {
        const m = clamp(msgR[y * W + x]);
        const p1 = sc.marg1[y];
        const out = p1 / m;
        const out0 = (1 - p1) / (1 - m);
        newMsgC[y * W + x] = damp * msgC[y * W + x] + (1 - damp) * clamp(out / (out + out0));
      }
    }
    let maxCh = 0;
    for (let i = 0; i < N; i++) {
      const a = newMsgR[i];
      const c = newMsgC[i];
      const nb = (a * c) / (a * c + (1 - a) * (1 - c));
      const oa = msgR[i];
      const oc = msgC[i];
      const ob = (oa * oc) / (oa * oc + (1 - oa) * (1 - oc));
      const d = nb > ob ? nb - ob : ob - nb;
      if (d > maxCh) maxCh = d;
    }
    msgR.set(newMsgR);
    msgC.set(newMsgC);
    if (fixed) {
      for (let i = 0; i < N; i++) {
        if (fixed[i] === 1) { msgR[i] = 1 - 1e-6; msgC[i] = 1 - 1e-6; }
        else if (fixed[i] === 2) { msgR[i] = 1e-6; msgC[i] = 1e-6; }
      }
    }
    if (maxCh < 1e-4) break;
  }
  const belief = new Float64Array(N);
  for (let i = 0; i < N; i++) {
    const a = msgR[i];
    const c = msgC[i];
    belief[i] = (a * c) / (a * c + (1 - a) * (1 - c));
  }
  return { belief, msgR, msgC, fail: false };
}

// ---------- decimation ----------
// Fix cells in rounds: run belief propagation, fix the most confident cells
// (a batch per round), validate each small group with exact propagation
// (a contradicting group is banned, not the whole batch), then re-run
// propagation with the new facts as hard constraints. Only belief-fixed
// cells are recorded, so a batch can be popped cleanly if the final search
// fails. Returns { grid, solved: true } on success, null otherwise.
function solveDecimation(puzzle, bud, spend, left) {
  const { width: W, height: H } = puzzle;
  const N = W * H;
  const fixed = new Int8Array(N); // 1 filled, 2 empty (beliefs only)
  const banned = new Uint8Array(N);
  const batchStack = [];
  let bp = left() > 20000 ? runBP(puzzle, 40, 0.5, null, bud, null) : null;
  if (!bp || bp.fail) return null;
  for (let round = 0; round < 15; round++) {
    if (left() < 20000) break;
    const cands = [];
    for (let i = 0; i < N; i++) {
      if (fixed[i] !== 0 || banned[i]) continue;
      const p = bp.belief[i];
      const conf = p > 0.5 ? p : 1 - p;
      if (conf >= 0.99) cands.push([conf, i, p > 0.5 ? 1 : 2]);
    }
    if (cands.length === 0) {
      for (let i = 0; i < N; i++) {
        if (fixed[i] !== 0 || banned[i]) continue;
        const p = bp.belief[i];
        const conf = p > 0.5 ? p : 1 - p;
        if (conf >= 0.95) cands.push([conf, i, p > 0.5 ? 1 : 2]);
      }
    }
    cands.sort((a, b) => b[0] - a[0] || a[1] - b[1]);
    const batch = cands.slice(0, 200);
    if (batch.length === 0) break;
    const roundFixed = [];
    let solvedHere = null;
    for (let g0 = 0; g0 < batch.length; g0 += 25) {
      const group = batch.slice(g0, g0 + 25);
      for (const [, i, v] of group) { fixed[i] = v; roundFixed.push(i); }
      const s = makeSolver(puzzle);
      for (let i = 0; i < N; i++) if (fixed[i] !== 0) s.grid[i] = fixed[i];
      const work = { n: 0, nodes: 0 };
      const st = propagate(s, work);
      spend(work.n);
      if (st === 'contradiction') {
        for (const [, i] of group) { fixed[i] = 0; banned[i] = 1; }
        for (let k = roundFixed.length - 1; k >= 0; k--) {
          if (banned[roundFixed[k]]) roundFixed.splice(k, 1);
        }
      } else if (st === 'solved') {
        const g01 = new Uint8Array(N);
        for (let i = 0; i < N; i++) g01[i] = s.grid[i] === FILLED ? 1 : 0;
        if (verifyGrid(puzzle, g01)) solvedHere = g01;
        break;
      }
    }
    if (solvedHere) return { grid: solvedHere, solved: true };
    batchStack.push(roundFixed);
    if (left() < 20000) break;
    bp = runBP(puzzle, 40, 0.5, null, bud, fixed);
    if (!bp || bp.fail) break;
  }
  // Search on the fixed grid; pop recent batches and retry on failure.
  for (let pop = 0; pop <= 4; pop++) {
    if (left() < 5000) break;
    const s = makeSolver(puzzle);
    for (let i = 0; i < N; i++) if (fixed[i] !== 0) s.grid[i] = fixed[i];
    const work = { n: 0, nodes: 0 };
    const got = search(s, work, Math.min(60000, left()), 0);
    spend(work.n);
    if (got) {
      const g01 = new Uint8Array(N);
      for (let i = 0; i < N; i++) g01[i] = got.grid[i] === FILLED ? 1 : 0;
      if (verifyGrid(puzzle, g01)) return { grid: g01, solved: true };
    }
    if (batchStack.length === 0) break;
    const last = batchStack.pop();
    for (const i of last) { fixed[i] = 0; banned[i] = 1; }
  }
  return null;
}

// ---------- per-puzzle solving ----------
// Solve one puzzle. `G` is the shared global work budget { used, cap }.
// Returns { grid, solved } where grid holds 0/1 values. Work is counted in
// units (a belief-propagation line marginal costs 4, an exact line analysis
// costs 1); a per-puzzle cap and the global cap keep the whole set inside
// the wall budget even if a puzzle turns out much harder than practice.
function solvePuzzle(puzzle, G) {
  const { width: W, height: H } = puzzle;
  const N = W * H;
  const bud = { used: 0, cap: 400000, g: G };
  const spend = (n) => { bud.used += n; G.used += n; };
  const left = () => Math.min(bud.cap - bud.used, G.cap - G.used);
  const thresholds = [0.95, 0.99, 0.999, 0.9999];
  // Phase 1: belief propagation, then decimate + exact search per threshold.
  // A wrong confident cell makes the puzzle unsatisfiable, so a threshold
  // attempt gets only a small search budget: a right one solves fast.
  let bp = left() > 20000 ? runBP(puzzle, 40, 0.5, null, bud) : null;
  for (let phase = 0; phase < 2 && bp && !bp.fail; phase++) {
    for (const thr of thresholds) {
      const room = left();
      if (room < 5000) break;
      const s = makeSolver(puzzle);
      for (let i = 0; i < N; i++) {
        const p = bp.belief[i];
        if (p > thr) s.grid[i] = FILLED;
        else if (p < 1 - thr) s.grid[i] = EMPTY;
      }
      const work = { n: 0, nodes: 0 };
      const got = search(s, work, Math.min(30000, room), 0);
      spend(work.n);
      if (got) {
        const g01 = new Uint8Array(N);
        for (let i = 0; i < N; i++) g01[i] = got.grid[i] === FILLED ? 1 : 0;
        if (verifyGrid(puzzle, g01)) return { grid: g01, solved: true };
      }
    }
    // Continue propagation from the current messages and try again.
    if (left() > 20000) bp = runBP(puzzle, 40, 0.5, bp, bud);
    else break;
  }
  // The two extra fallbacks (variant damping, decimation) share one budget
  // slice, so a puzzle that needs the long search below is not starved by
  // them: a correct threshold solves in a few thousand work units, so the
  // slice is spent on genuinely different approaches, not thrash.
  const newPhaseStart = bud.used;
  const newPhaseLeft = () => 150000 - (bud.used - newPhaseStart);
  // Phase 2.5: a different damping can converge to a different (correct)
  // fixed point when the first one is confidently wrong. Longer run, weaker
  // damping. Only reached when the first phases failed, so it costs nothing
  // on puzzles that already solve.
  if (left() > 30000 && newPhaseLeft() > 30000) {
    const bp2 = runBP(puzzle, 120, 0.7, null, bud);
    if (bp2 && !bp2.fail) {
      for (const thr of thresholds) {
        const room = Math.min(left(), newPhaseLeft());
        if (room < 5000) break;
        const s = makeSolver(puzzle);
        for (let i = 0; i < N; i++) {
          const p = bp2.belief[i];
          if (p > thr) s.grid[i] = FILLED;
          else if (p < 1 - thr) s.grid[i] = EMPTY;
        }
        const work = { n: 0, nodes: 0 };
        const got = search(s, work, Math.min(15000, room), 0);
        spend(work.n);
        if (got) {
          const g01 = new Uint8Array(N);
          for (let i = 0; i < N; i++) g01[i] = got.grid[i] === FILLED ? 1 : 0;
          if (verifyGrid(puzzle, g01)) return { grid: g01, solved: true };
        }
      }
      // Note: bp is deliberately NOT replaced by bp2 here. The long search
      // below starts from the damp-0.5 beliefs, which are the ones that
      // solved this puzzle class before; the damp-0.7 beliefs are only for
      // this phase's own attempts.
    }
  }
  // Phase 3: iterative decimation (fix the most confident cells, re-run
  // propagation with them as hard facts, repeat), then search on the fixed
  // grid with batch backtracking.
  if (left() > 30000 && newPhaseLeft() > 30000) {
    const dec = solveDecimation(puzzle, bud, spend, () => Math.min(left(), newPhaseLeft()));
    if (dec && dec.solved) return dec;
  }
  // Phase 4: one long search at the strictest threshold.
  if (bp && !bp.fail && left() > 20000) {
    const s = makeSolver(puzzle);
    for (let i = 0; i < N; i++) {
      const p = bp.belief[i];
      if (p > 0.9999) s.grid[i] = FILLED;
      else if (p < 0.0001) s.grid[i] = EMPTY;
    }
    const work = { n: 0, nodes: 0 };
    const got = search(s, work, Math.min(400000, left()), 0);
    spend(work.n);
    if (got) {
      const g01 = new Uint8Array(N);
      for (let i = 0; i < N; i++) g01[i] = got.grid[i] === FILLED ? 1 : 0;
      if (verifyGrid(puzzle, g01)) return { grid: g01, solved: true };
    }
  }
  // Phase 5: plain exact search from scratch (no beliefs), then best effort.
  {
    const s = makeSolver(puzzle);
    const work = { n: 0, nodes: 0 };
    let got = null;
    if (left() > 20000) {
      got = search(s, work, Math.min(300000, left()), 0);
      spend(work.n);
    } else {
      // No budget left: only propagate the line solver for a partial grid.
      propagate(s, work);
      spend(work.n);
    }
    if (got) {
      const g01 = new Uint8Array(N);
      for (let i = 0; i < N; i++) g01[i] = got.grid[i] === FILLED ? 1 : 0;
      if (verifyGrid(puzzle, g01)) return { grid: g01, solved: true };
    }
    // Best effort: the line solver's partial grid, unknowns left empty.
    const g01 = new Uint8Array(N);
    for (let i = 0; i < N; i++) g01[i] = s.grid[i] === FILLED ? 1 : 0;
    return { grid: g01, solved: false };
  }
}

function gridText(puzzle, grid) {
  const { width: W, height: H } = puzzle;
  const lines = [];
  for (let y = 0; y < H; y++) {
    let row = '';
    for (let x = 0; x < W; x++) row += grid[y * W + x] === 1 ? '#' : '.';
    lines.push(row);
  }
  return lines.join('\n') + '\n';
}

// ---------- main ----------
function main() {
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(inputDir).sort();
  const puzzles = [];
  for (const id of ids) {
    const text = readFileSync(join(inputDir, id, 'puzzle.txt'), 'utf8');
    const puzzle = parsePuzzle(text);
    puzzles.push({ id, puzzle, cells: puzzle.width * puzzle.height });
  }
  // Smallest first: cheap wins banked, most work reserved for the big grids.
  puzzles.sort((a, b) => a.cells - b.cells);
  const G = { used: 0, cap: 700000 };
  for (const { id, puzzle } of puzzles) {
    const { grid } = solvePuzzle(puzzle, G);
    mkdirSync(join(outputDir, id), { recursive: true });
    writeFileSync(join(outputDir, id, 'solution.txt'), gridText(puzzle, grid));
  }
}

main();
