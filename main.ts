// Nonogram solver — written from scratch for make.fun competition
// nonogram-solver-01-run-20261202.
//
// Textbook methods, re-implemented from knowledge:
//  1. Exact line solver: forward/backward DP over block placements; a cell is
//     forced when every consistent placement agrees on it.
//  2. Probing: trial assignments on the most-constrained line, harvested for
//     forced cells and contradictions.
//  3. DFS with propagation, branching on the most-constrained line.
// Budget is by WORK (line solves), never by the clock: the program is fully
// deterministic — same input bytes give same output bytes, every run.
//
// Node 22, zero dependencies, Node built-ins only.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Line solver
// ---------------------------------------------------------------------------
//
// A line has length n and block clues c[0..k-1] (empty clue = no blocks).
// vals: Int8Array(n), UNKNOWN/FILLED/EMPTY.
// Returns -1 on contradiction, 0 if nothing changed, 1 if vals changed
// (changed cell indices are appended to `changed`).

// Reusable scratch buffers (max line 70, max blocks ~36).
const FWD = new Uint8Array(72 * 40);
const BWD = new Uint8Array(72 * 40);
const CANFILL = new Uint8Array(72);
const CANEMPTY = new Uint8Array(72);
const LINEBUF = new Int8Array(72);
const BLOCKOK = new Uint8Array(72); // prefix sums of "cell can be filled"

function solveLine(clue, vals, n, changed) {
  const k = clue.length;
  const stride = k + 1;
  // Empty clue: everything must be empty.
  if (k === 0) {
    let any = false;
    for (let i = 0; i < n; i++) {
      if (vals[i] === FILLED) return -1;
      if (vals[i] === UNKNOWN) {
        vals[i] = EMPTY;
        changed.push(i);
        any = true;
      }
    }
    return any ? 1 : 0;
  }

  // Prefix sums: BLOCKOK[i+1] = # of cells in [0..i) that cannot be filled.
  BLOCKOK[0] = 0;
  for (let i = 0; i < n; i++) BLOCKOK[i + 1] = BLOCKOK[i] + (vals[i] === EMPTY ? 1 : 0);

  // fwd[i][j]: first j blocks fit within cells [0..i).
  FWD.fill(0, 0, (n + 1) * stride);
  FWD[0] = 1;
  for (let i = 1; i <= n; i++) {
    for (let j = 0; j <= k; j++) {
      let v = 0;
      // Cell i-1 empty: prefix [0..i-1) already fits j blocks.
      if (vals[i - 1] !== FILLED && FWD[(i - 1) * stride + j]) v = 1;
      // Block j-1 ends exactly at i (occupies [i-len..i)).
      if (!v && j > 0) {
        const len = clue[j - 1];
        if (len <= i && BLOCKOK[i] - BLOCKOK[i - len] === 0) {
          const s = i - len;
          if (s === 0) {
            if (FWD[j - 1]) v = 1; // FWD[0][j-1]
          } else if (vals[s - 1] !== FILLED && FWD[(s - 1) * stride + (j - 1)]) {
            v = 1;
          }
        }
      }
      FWD[i * stride + j] = v;
    }
  }
  if (!FWD[n * stride + k]) return -1;

  // bwd[i][j]: blocks j..k-1 fit within cells [i..n).
  BWD.fill(0, 0, (n + 1) * stride);
  BWD[n * stride + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    for (let j = k; j >= 0; j--) {
      let v = 0;
      // Cell i empty: suffix [i+1..n) already fits blocks j...
      if (vals[i] !== FILLED && BWD[(i + 1) * stride + j]) v = 1;
      // Block j starts exactly at i (occupies [i..i+len)).
      if (!v && j < k) {
        const len = clue[j];
        if (i + len <= n && BLOCKOK[i + len] - BLOCKOK[i] === 0) {
          const e = i + len;
          if (e === n) {
            if (BWD[n * stride + (j + 1)]) v = 1;
          } else if (vals[e] !== FILLED && BWD[(e + 1) * stride + (j + 1)]) {
            v = 1;
          }
        }
      }
      BWD[i * stride + j] = v;
    }
  }

  // canFill[p]: some consistent placement covers p with a block.
  // Block j at [s..s+len): first j blocks fit in [0..s-1) with cell s-1 empty
  // (or s == 0 and j == 0); rest fits after the separator at s+len.
  CANFILL.fill(0, 0, n);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= n; s++) {
      let pre = false;
      if (s === 0) {
        pre = j === 0;
      } else if (vals[s - 1] !== FILLED && FWD[(s - 1) * stride + j]) {
        pre = true;
      }
      if (!pre) continue;
      if (BLOCKOK[s + len] - BLOCKOK[s] > 0) continue;
      const e = s + len;
      let suf = false;
      if (e === n) {
        suf = j + 1 === k;
      } else if (vals[e] !== FILLED && BWD[(e + 1) * stride + (j + 1)]) {
        suf = true;
      }
      if (!suf) continue;
      for (let t = s; t < s + len; t++) CANFILL[t] = 1;
    }
  }
  // canEmpty[p]: some consistent placement leaves p empty.
  CANEMPTY.fill(0, 0, n);
  for (let p = 0; p < n; p++) {
    if (vals[p] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (FWD[p * stride + j] && BWD[(p + 1) * stride + j]) {
        CANEMPTY[p] = 1;
        break;
      }
    }
  }

  let any = false;
  for (let p = 0; p < n; p++) {
    const cf = CANFILL[p] === 1;
    const ce = CANEMPTY[p] === 1;
    if (!cf && !ce) return -1;
    if (vals[p] === UNKNOWN) {
      if (cf && !ce) {
        vals[p] = FILLED;
        changed.push(p);
        any = true;
      } else if (ce && !cf) {
        vals[p] = EMPTY;
        changed.push(p);
        any = true;
      }
    } else if (vals[p] === FILLED && !cf) {
      return -1;
    } else if (vals[p] === EMPTY && !ce) {
      return -1;
    }
  }
  return any ? 1 : 0;
}

// ---------------------------------------------------------------------------
// CDCL SAT solver — fallback for propagation-resistant mid-tier puzzles
// (added 3 Dec 2026; cracks i005, which no DFS variant could).
//
// Idea: boolean variables are the CELLS (true = FILLED). The exact line
// solver (the same forward/backward DP as solveLine above) acts as the
// theory propagator: it derives forced cells and detects line
// contradictions. On a contradiction we run 1-UIP conflict analysis over
// the implication graph — a propagated cell's reason is a SMALL traced
// set of blocking cells (whyFwd traces the contradiction backward
// through the DP; typically a handful, not the whole line state) — learn
// the clause, backjump, and assert. Learned clauses also participate in
// unit propagation via watched literals, so the same conflict is never
// re-derived. Branching is VSIDS with phase saving; restarts are
// geometric by conflict count. The budget is counted in WORK (line
// solves), never the clock, so the solver is fully deterministic.
// ---------------------------------------------------------------------------

// Literal encoding: lit = 2*v means "cell v is FILLED", 2*v+1 means
// "cell v is EMPTY". Negation flips the low bit.
const litVar = (l) => l >> 1;
const litVal = (l) => (l & 1) ? EMPTY : FILLED;
const litOf = (v, value) => (v << 1) | (value === FILLED ? 0 : 1);
const litNeg = (l) => l ^ 1;

// ---------------------------------------------------------------------------
// Minimal line explanations from the DP.
//
// The line solver's FWD/BWD tables tell us *whether* a line is
// satisfiable, but not *why*.  whyFwd traces a contradiction backward
// through the DP: FWD[i][j] = 0 means both ways to reach (i, j) fail —
// the empty path and the block path — so the reason is the union of the
// reasons for each failing path, where a path fails because of one
// blocking assigned cell or a recursive DP failure.  The result is a
// small set of assigned cells that already makes the line impossible
// (typically a handful, not the whole line state).
// ---------------------------------------------------------------------------

// Fill the shared FWD/BWD tables for (clue, vals, n). Returns true iff
// some placement is consistent (FWD[n][k]).
function fillDP(clue, vals, n) {
  const k = clue.length;
  const stride = k + 1;
  BLOCKOK[0] = 0;
  for (let i = 0; i < n; i++) BLOCKOK[i + 1] = BLOCKOK[i] + (vals[i] === EMPTY ? 1 : 0);
  FWD.fill(0, 0, (n + 1) * stride);
  FWD[0] = 1;
  for (let i = 1; i <= n; i++) {
    for (let j = 0; j <= k; j++) {
      let v = 0;
      if (vals[i - 1] !== FILLED && FWD[(i - 1) * stride + j]) v = 1;
      if (!v && j > 0) {
        const len = clue[j - 1];
        if (len <= i && BLOCKOK[i] - BLOCKOK[i - len] === 0) {
          const s = i - len;
          if (s === 0) {
            if (FWD[j - 1]) v = 1;
          } else if (vals[s - 1] !== FILLED && FWD[(s - 1) * stride + (j - 1)]) {
            v = 1;
          }
        }
      }
      FWD[i * stride + j] = v;
    }
  }
  return FWD[n * stride + k] === 1;
}

// Trace why FWD[i][j] = 0. Returns a Set of assigned cell indices whose
// values already make it impossible, or null if the trace hits an
// inconsistency (defensive fallback signal).
function whyFwd(clue, vals, n, i, j, memo) {
  const k = clue.length;
  const stride = k + 1;
  if (FWD[i * stride + j]) return null; // satisfiable: no reason exists
  if (i === 0) return new Set(); // structural: j > 0 blocks cannot fit in 0 cells
  const key = i * stride + j;
  if (memo[key]) return memo[key];
  const reason = new Set();
  // Empty path: cell i-1 must be empty.
  if (vals[i - 1] === FILLED) {
    reason.add(i - 1);
  } else {
    const r = whyFwd(clue, vals, n, i - 1, j, memo);
    if (r === null) return null;
    for (const x of r) reason.add(x);
  }
  // Block path: block j-1 ends exactly at i.
  if (j > 0) {
    const L = clue[j - 1];
    if (L <= i) {
      let blockedBy = -1;
      for (let t = i - L; t < i; t++) {
        if (vals[t] === EMPTY) { blockedBy = t; break; }
      }
      if (blockedBy !== -1) {
        reason.add(blockedBy);
      } else if (i - L > 0 && vals[i - L - 1] === FILLED) {
        reason.add(i - L - 1);
      } else if (i - L === 0) {
        if (j - 1 > 0) {
          // FWD[0][j-1] = 0 structurally: contributes nothing.
        } else {
          return null; // block path would succeed: inconsistent trace
        }
      } else {
        if (!FWD[(i - L - 1) * stride + (j - 1)]) {
          const r = whyFwd(clue, vals, n, i - L - 1, j - 1, memo);
          if (r === null) return null;
          for (const x of r) reason.add(x);
        } else {
          return null; // block path would succeed: inconsistent trace
        }
      }
    }
    // else L > i: block too long, structurally impossible, contributes nothing.
  }
  memo[key] = reason;
  return reason;
}

// Small set of assigned cell indices that already make the line
// unsatisfiable (vals is the line state). Returns null if the line is
// satisfiable or the trace fails (caller falls back to the whole line).
function contradictionReason(clue, vals, n) {
  if (fillDP(clue, vals, n)) return null; // satisfiable
  const memo = [];
  return whyFwd(clue, vals, n, n, clue.length, memo);
}

// ---------------------------------------------------------------------------
// CDCL solver state.
// ---------------------------------------------------------------------------

function blocksOf(cells) {
  const out = [];
  let run = 0;
  for (let i = 0; i < cells.length; i++) {
    if (cells[i] === FILLED) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}

function sameArr(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

// Independent check: does the grid satisfy every row and column clue?
function verifyGrid(puzzle, grid) {
  const { w, h, rows, cols } = puzzle;
  const line = new Int8Array(72);
  for (let r = 0; r < h; r++) {
    for (let c = 0; c < w; c++) line[c] = grid[r * w + c];
    if (!sameArr(blocksOf(line.subarray(0, w)), rows[r])) return false;
  }
  for (let c = 0; c < w; c++) {
    for (let r = 0; r < h; r++) line[r] = grid[r * w + c];
    if (!sameArr(blocksOf(line.subarray(0, h)), cols[c])) return false;
  }
  return true;
}

function createSolver(puzzle, budget) {
  const { w, h, rows, cols } = puzzle;
  const N = w * h;
  const nLines = h + w; // line codes 0..h-1 rows, h..h+w-1 cols
  const lineIsRow = (lc) => lc < h;
  const lineIndex = (lc) => (lc < h ? lc : lc - h);
  const lineLen = (lc) => (lc < h ? w : h);
  const lineClue = (lc) => (lc < h ? rows[lc] : cols[lc - h]);

  const grid = new Int8Array(N); // the assignment: UNKNOWN/FILLED/EMPTY
  const lvl = new Int32Array(N).fill(-1); // decision level of each assignment
  // reason: 0 none, 1 decision, 2 line, 3 clause
  const reasonKind = new Uint8Array(N);
  const reasonLine = new Int32Array(N).fill(-1);
  const reasonClause = new Int32Array(N).fill(-1);
  const trailCall = new Int32Array(N).fill(-1); // line-solver call id that forced v
  const trailPos = new Int32Array(N).fill(-1);
  const trail = new Int32Array(N);
  let trailLen = 0;
  const trailLim = [0]; // trailLim[level] = trail length at start of that level
  const decisionVar = new Int32Array(N + 2).fill(-1);
  let curLevel = 0;
  let callSeq = 0;
  let work = 0; // line solves (the budget unit)
  let conflicts = 0;
  let qhead = 0; // next trail index to process for clause watches

  // Dirty-line tracking for the line propagator.
  const dirtyR = new Uint8Array(h);
  const dirtyC = new Uint8Array(w);
  const stackR = [];
  const stackC = [];

  // Learned clauses: { lits: Int32Array, w0, w1 } (w0/w1 = watched literals).
  const clauses = [];
  const watchList = [];
  for (let i = 0; i < 2 * N; i++) watchList.push([]);

  // VSIDS.
  const activity = new Float64Array(N);
  let varInc = 1;
  const phase = new Int8Array(N); // last assigned value, 0 = none
  // Static tie-break order: cells on lines with more blocks first.
  const staticScore = new Float64Array(N);
  for (let r = 0; r < h; r++) {
    for (let c = 0; c < w; c++) staticScore[r * w + c] = rows[r].length + cols[c].length;
  }
  const staticRank = new Int32Array(N);
  {
    const order = [];
    for (let v = 0; v < N; v++) order.push(v);
    order.sort((a, b) => staticScore[b] - staticScore[a] || a - b);
    for (let i = 0; i < N; i++) staticRank[order[i]] = i;
  }
  // Lazy max-heap of vars keyed by (activity desc, staticRank asc).
  // Entries are [activity, staticRank, var]; stale entries are discarded
  // on pop (activity mismatch or var already assigned).
  const heap = [];
  function heapCmp(a, b) {
    if (a[0] !== b[0]) return a[0] - b[0];
    return b[1] - a[1];
  }
  function heapPush(act, v) {
    heap.push([act, staticRank[v], v]);
    let i = heap.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (heapCmp(heap[i], heap[p]) <= 0) break;
      const t = heap[i]; heap[i] = heap[p]; heap[p] = t;
      i = p;
    }
  }
  function heapPop() {
    while (heap.length > 0) {
      const top = heap[0];
      const last = heap.pop();
      if (heap.length > 0) {
        heap[0] = last;
        let i = 0;
        for (;;) {
          const l = 2 * i + 1, r = l + 1;
          let m = i;
          if (l < heap.length && heapCmp(heap[l], heap[m]) > 0) m = l;
          if (r < heap.length && heapCmp(heap[r], heap[m]) > 0) m = r;
          if (m === i) break;
          const t = heap[i]; heap[i] = heap[m]; heap[m] = t;
          i = m;
        }
      }
      const v = top[2];
      if (grid[v] === UNKNOWN && activity[v] === top[0]) return v;
    }
    return -1;
  }
  for (let v = 0; v < N; v++) heapPush(0, v);

  function bumpVar(v) {
    activity[v] += varInc;
    if (activity[v] > 1e100) {
      for (let i = 0; i < N; i++) activity[i] *= 1e-100;
      varInc *= 1e-100;
    }
    heapPush(activity[v], v);
  }

  // Best partial grid (most determined cells) for the abort case.
  let bestDetermined = -1;
  let bestGrid = null;
  function updateBest() {
    if (trailLen > bestDetermined) {
      bestDetermined = trailLen;
      bestGrid = grid.slice();
    }
  }

  function markDirtyCell(v) {
    const r = Math.floor(v / w);
    const c = v - r * w;
    if (!dirtyR[r]) { dirtyR[r] = 1; stackR.push(r); }
    if (!dirtyC[c]) { dirtyC[c] = 1; stackC.push(c); }
  }

  function assign(v, value, level, kind, lineCode, clauseIdx) {
    grid[v] = value;
    lvl[v] = level;
    reasonKind[v] = kind;
    reasonLine[v] = kind === 2 ? lineCode : -1;
    reasonClause[v] = kind === 3 ? clauseIdx : -1;
    trailCall[v] = -1;
    trailPos[v] = trailLen;
    trail[trailLen++] = v;
    phase[v] = value;
  }

  // Reason of a propagated literal l (an assigned-TRUE literal): the set
  // of assigned-TRUE literals that forced it.
  //  - line-forced: a SMALL traced reason — flip the cell to the opposite
  //    value in the line state as of just before it was forced and trace
  //    why that state is contradictory; the blocking cells (minus the
  //    flipped cell) are the reason. Falls back to the whole line state
  //    if the trace fails.
  //  - clause-forced: negations of the other literals of its reason clause.
  // Returns an array of literals.
  function wholeLineReason(l) {
    const v = litVar(l);
    const lc = reasonLine[v];
    const myPos = trailPos[v];
    const myCall = trailCall[v];
    const out = [];
    const isRow = lineIsRow(lc);
    const idx = lineIndex(lc);
    const len = lineLen(lc);
    for (let i = 0; i < len; i++) {
      const cell = isRow ? idx * w + i : i * w + idx;
      if (cell === v) continue;
      if (grid[cell] === UNKNOWN) continue;
      if (trailPos[cell] >= myPos) continue;
      if (trailCall[cell] >= myCall) continue;
      out.push(litOf(cell, grid[cell]));
    }
    return out;
  }

  function tracedLineReason(l) {
    const v = litVar(l);
    const lc = reasonLine[v];
    const isRow = lineIsRow(lc);
    const idx = lineIndex(lc);
    const len = lineLen(lc);
    const clue = lineClue(lc);
    const myPos = trailPos[v];
    const myCall = trailCall[v];
    const posOfCell = isRow ? v - idx * w : Math.floor(v / w);
    const vals = new Int8Array(len);
    for (let i = 0; i < len; i++) {
      const cell = isRow ? idx * w + i : i * w + idx;
      if (cell === v) { vals[i] = UNKNOWN; continue; }
      if (grid[cell] === UNKNOWN) { vals[i] = UNKNOWN; continue; }
      if (trailPos[cell] >= myPos) { vals[i] = UNKNOWN; continue; }
      if (trailCall[cell] >= myCall) { vals[i] = UNKNOWN; continue; }
      vals[i] = grid[cell];
    }
    vals[posOfCell] = grid[v] === FILLED ? EMPTY : FILLED;
    const reason = contradictionReason(clue, vals, len);
    if (reason === null) return null;
    reason.delete(posOfCell);
    const out = [];
    for (const p of reason) {
      const cell = isRow ? idx * w + p : p * w + idx;
      out.push(litOf(cell, grid[cell]));
    }
    return out;
  }

  function reasonLits(l) {
    const v = litVar(l);
    const kind = reasonKind[v];
    if (kind === 2) {
      const traced = tracedLineReason(l);
      if (traced !== null) return traced;
      return wholeLineReason(l);
    }
    if (kind === 3) {
      const cl = clauses[reasonClause[v]];
      const out = [];
      for (let i = 0; i < cl.lits.length; i++) {
        const m = cl.lits[i];
        if (m !== l) out.push(litNeg(m));
      }
      return out;
    }
    return []; // decision: no reason (should not be resolved)
  }

  // Line propagation to a fixed point over the dirty stacks.
  // Returns null, or a conflict { type: 'line', line: lineCode }.
  const changed = [];
  function propagateLines() {
    while (stackR.length > 0 || stackC.length > 0) {
      while (stackR.length > 0) {
        const r = stackR.pop();
        dirtyR[r] = 0;
        const base = r * w;
        for (let c = 0; c < w; c++) LINEBUF[c] = grid[base + c];
        changed.length = 0;
        work++;
        const myCall = ++callSeq;
        const res = solveLine(rows[r], LINEBUF, w, changed);
        if (res === -1) return { type: 'line', line: r };
        if (res === 1) {
          for (const c of changed) {
            const v = base + c;
            grid[v] = LINEBUF[c];
            lvl[v] = curLevel;
            reasonKind[v] = 2;
            reasonLine[v] = r;
            reasonClause[v] = -1;
            trailCall[v] = myCall;
            trailPos[v] = trailLen;
            trail[trailLen++] = v;
            phase[v] = LINEBUF[c];
            if (!dirtyC[c]) { dirtyC[c] = 1; stackC.push(c); }
          }
        }
      }
      while (stackC.length > 0) {
        const c = stackC.pop();
        dirtyC[c] = 0;
        for (let r = 0; r < h; r++) LINEBUF[r] = grid[r * w + c];
        changed.length = 0;
        work++;
        const myCall = ++callSeq;
        const res = solveLine(cols[c], LINEBUF, h, changed);
        if (res === -1) return { type: 'line', line: h + c };
        if (res === 1) {
          for (const r of changed) {
            const v = r * w + c;
            grid[v] = LINEBUF[r];
            lvl[v] = curLevel;
            reasonKind[v] = 2;
            reasonLine[v] = h + c;
            reasonClause[v] = -1;
            trailCall[v] = myCall;
            trailPos[v] = trailLen;
            trail[trailLen++] = v;
            phase[v] = LINEBUF[r];
            if (!dirtyR[r]) { dirtyR[r] = 1; stackR.push(r); }
          }
        }
      }
    }
    return null;
  }

  function litIsTrue(l) {
    return grid[litVar(l)] === litVal(l);
  }
  function litIsFalse(l) {
    const v = litVar(l);
    return grid[v] !== UNKNOWN && grid[v] !== litVal(l);
  }

  // Watched-literal propagation over learned clauses, for the trail
  // entries since qhead. Returns null, or { type: 'clause', clause: idx }.
  function propagateClauses() {
    while (qhead < trailLen) {
      const v = trail[qhead++];
      const val = grid[v];
      const falseLit = litOf(v, val === FILLED ? EMPTY : FILLED);
      const wl = watchList[falseLit];
      let i = 0;
      while (i < wl.length) {
        const ci = wl[i];
        const cl = clauses[ci];
        if (cl.w1 === falseLit) {
          const t = cl.w0; cl.w0 = cl.w1; cl.w1 = t;
        }
        if (cl.w0 !== falseLit) { i++; continue; } // clause moved on already
        if (litIsTrue(cl.w1)) { i++; continue; } // satisfied
        // Look for a replacement watch: a literal that is not false.
        let found = -1;
        for (let j = 0; j < cl.lits.length; j++) {
          const l = cl.lits[j];
          if (l !== cl.w0 && l !== cl.w1 && !litIsFalse(l)) { found = l; break; }
        }
        if (found !== -1) {
          cl.w0 = found;
          wl[i] = wl[wl.length - 1];
          wl.pop();
          watchList[found].push(ci);
          // do not advance i: a new clause was swapped into slot i
        } else if (litIsFalse(cl.w1)) {
          return { type: 'clause', clause: ci }; // empty clause: conflict
        } else {
          // Unit: propagate the other watched literal.
          const l = cl.w1;
          const u = litVar(l);
          assign(u, litVal(l), curLevel, 3, -1, ci);
          markDirtyCell(u);
          i++;
        }
      }
    }
    return null;
  }

  // Full propagation: line solver + learned clauses to a fixed point.
  function propagate() {
    for (;;) {
      const c1 = propagateLines();
      if (c1) return c1;
      const c2 = propagateClauses();
      if (c2) return c2;
      if (stackR.length === 0 && stackC.length === 0 && qhead >= trailLen) return null;
    }
  }

  function markAllDirty() {
    for (let r = 0; r < h; r++) if (!dirtyR[r]) { dirtyR[r] = 1; stackR.push(r); }
    for (let c = 0; c < w; c++) if (!dirtyC[c]) { dirtyC[c] = 1; stackC.push(c); }
  }

  // Undo the trail back to the start of level `toLevel` (keep levels
  // 0..toLevel). trailLim[L] = trail length at the start of level L.
  function backjump(toLevel) {
    const target = toLevel + 1 <= curLevel ? trailLim[toLevel + 1] : trailLen;
    for (let i = trailLen - 1; i >= target; i--) {
      const v = trail[i];
      markDirtyCell(v);
      grid[v] = UNKNOWN;
      lvl[v] = -1;
      reasonKind[v] = 0;
      reasonLine[v] = -1;
      reasonClause[v] = -1;
      trailCall[v] = -1;
      trailPos[v] = -1;
    }
    trailLen = target;
    if (qhead > trailLen) qhead = trailLen;
    curLevel = toLevel;
  }

  // Traced reason for a line conflict: the small set of assigned cells
  // that already makes the line unsatisfiable. Returns null if the
  // trace fails (caller falls back to the whole line state).
  function tracedLineConflict(lc) {
    const isRow = lineIsRow(lc);
    const idx = lineIndex(lc);
    const len = lineLen(lc);
    const clue = lineClue(lc);
    const vals = new Int8Array(len);
    for (let i = 0; i < len; i++) {
      const cell = isRow ? idx * w + i : i * w + idx;
      vals[i] = grid[cell];
    }
    const reason = contradictionReason(clue, vals, len);
    if (reason === null) return null;
    const out = [];
    for (const p of reason) {
      const cell = isRow ? idx * w + p : p * w + idx;
      out.push(litOf(cell, grid[cell]));
    }
    return out;
  }

  // 1-UIP conflict analysis. Returns null on UNSAT (empty clause), else
  // { clause: Int32Array of literals, backLevel, assertLit }.
  const seenStamp = new Int32Array(2 * N);
  let stamp = 1;
  function analyze(conflict) {
    stamp++;
    const S = []; // assigned-TRUE literals, the set being resolved
    const inS = (l) => seenStamp[l] === stamp;
    const addS = (l) => {
      if (!inS(l)) {
        seenStamp[l] = stamp;
        S.push(l);
      }
    };
    if (conflict.type === 'line') {
      const lc = conflict.line;
      const traced = tracedLineConflict(lc);
      if (traced !== null) {
        for (const l of traced) addS(l);
      } else {
        const isRow = lineIsRow(lc);
        const idx = lineIndex(lc);
        const len = lineLen(lc);
        for (let i = 0; i < len; i++) {
          const cell = isRow ? idx * w + i : i * w + idx;
          if (grid[cell] !== UNKNOWN) addS(litOf(cell, grid[cell]));
        }
      }
    } else {
      const cl = clauses[conflict.clause];
      for (let i = 0; i < cl.lits.length; i++) addS(litNeg(cl.lits[i]));
    }
    if (S.length === 0) return null;
    let curCount = 0;
    for (const l of S) if (lvl[litVar(l)] === curLevel) curCount++;
    // Resolve away current-level literals until exactly one remains.
    while (curCount > 1) {
      // Latest-in-trail current-level literal in S (never a decision:
      // the decision is earliest in its level, so if it were latest,
      // curCount would be 1).
      let pick = -1;
      let pickPos = -1;
      for (const l of S) {
        const v = litVar(l);
        if (lvl[v] === curLevel && trailPos[v] > pickPos) {
          pickPos = trailPos[v];
          pick = l;
        }
      }
      if (pick === -1) break; // defensive; should not happen
      if (reasonKind[litVar(pick)] === 1) break; // decision: cannot resolve
      // Remove pick from S.
      seenStamp[pick] = 0;
      for (let i = 0; i < S.length; i++) {
        if (S[i] === pick) { S[i] = S[S.length - 1]; S.pop(); break; }
      }
      curCount--;
      for (const m of reasonLits(pick)) {
        if (!inS(m)) {
          addS(m);
          if (lvl[litVar(m)] === curLevel) curCount++;
        }
      }
    }
    if (S.length === 0) return null;
    // UIP = the single current-level literal left in S (if any).
    let uip = -1;
    for (const l of S) if (lvl[litVar(l)] === curLevel) { uip = l; break; }
    if (uip === -1) {
      // Conflict does not involve the current level: the learned clause
      // is already falsified at a lower level — treat as UNSAT at root
      // only if curLevel is 0; otherwise backjump to the max level in S.
      let backLevel = 0;
      for (const l of S) backLevel = Math.max(backLevel, lvl[litVar(l)]);
      const clause = new Int32Array(S.length);
      for (let i = 0; i < S.length; i++) clause[i] = litNeg(S[i]);
      return { clause, backLevel, assertLit: -1 };
    }
    const clause = new Int32Array(S.length);
    for (let i = 0; i < S.length; i++) clause[i] = litNeg(S[i]);
    let backLevel = 0;
    for (const l of S) {
      if (l !== uip) backLevel = Math.max(backLevel, lvl[litVar(l)]);
    }
    return { clause, backLevel, assertLit: litNeg(uip) };
  }

  function addClause(lits, assertLit) {
    let w1 = -1;
    let bestLvl = -1;
    for (let i = 0; i < lits.length; i++) {
      const l = lits[i];
      if (l === assertLit) continue;
      const lv = lvl[litVar(l)];
      if (lv > bestLvl) { bestLvl = lv; w1 = l; }
    }
    if (w1 === -1) w1 = lits.length > 1 ? lits[1] : assertLit;
    const ci = clauses.length;
    clauses.push({ lits, w0: assertLit, w1 });
    watchList[assertLit].push(ci);
    if (w1 !== assertLit) watchList[w1].push(ci);
    return ci;
  }

  function pickBranchVar() {
    const v = heapPop();
    if (v !== -1) return v;
    for (let i = 0; i < N; i++) if (grid[i] === UNKNOWN) return i;
    return -1;
  }

  function solve() {
    const DEBUG = process.env.CDCL_DEBUG === '1';
    const debugLog = () => {
      if (!DEBUG) return;
      let tot = 0;
      for (let i = 0; i < clauses.length; i++) tot += clauses[i].lits.length;
      console.error(`[cdcl] conflicts=${conflicts} work=${work} trail=${trailLen} best=${bestDetermined} clauses=${clauses.length} avgLen=${clauses.length ? (tot / clauses.length).toFixed(1) : '0'} level=${curLevel}`);
    };
    markAllDirty();
    let conf = propagate();
    if (conf) return { solved: false, unsat: true, grid: grid.slice(), work, conflicts };
    updateBest();
    let restartLimit = 100;
    for (;;) {
      if (work > budget) {
        return { solved: false, aborted: true, grid: bestGrid ?? grid.slice(), work, conflicts };
      }
      if (trailLen === N) {
        const g = grid.slice();
        return { solved: verifyGrid(puzzle, g), grid: g, work, conflicts };
      }
      if (conflicts >= restartLimit) {
        backjump(0);
        restartLimit = Math.floor(restartLimit * 1.5);
        conf = propagate();
        if (conf) return { solved: false, unsat: true, grid: grid.slice(), work, conflicts };
        updateBest();
      }
      const v = pickBranchVar();
      if (v === -1) {
        const g = grid.slice();
        return { solved: verifyGrid(puzzle, g), grid: g, work, conflicts };
      }
      const val = phase[v] || FILLED;
      curLevel++;
      trailLim[curLevel] = trailLen;
      decisionVar[curLevel] = v;
      assign(v, val, curLevel, 1, -1, -1);
      markDirtyCell(v);
      conf = propagate();
      while (conf) {
        conflicts++;
        if (conflicts % 1000 === 0) debugLog();
        if (curLevel === 0) {
          return { solved: false, unsat: true, grid: grid.slice(), work, conflicts };
        }
        const res = analyze(conf);
        if (!res) return { solved: false, unsat: true, grid: grid.slice(), work, conflicts };
        for (let i = 0; i < res.clause.length; i++) bumpVar(litVar(res.clause[i]));
        varInc *= 1.05;
        if (res.assertLit === -1) {
          // Conflict independent of the current decision: the learned
          // clause is falsified below this level. That cannot happen
          // for a sound propagator (every conflict involves a literal
          // from the current level), so fail safe as UNSAT rather than
          // loop.
          return { solved: false, unsat: true, grid: grid.slice(), work, conflicts };
        }
        const ci = addClause(res.clause, res.assertLit);
        backjump(res.backLevel);
        const av = litVar(res.assertLit);
        assign(av, litVal(res.assertLit), res.backLevel, 3, -1, ci);
        markDirtyCell(av);
        conf = propagate();
        updateBest();
      }
      updateBest();
    }
  }

  return { solve, get work() { return work; }, get conflicts() { return conflicts; } };
}

// CDCL wrapper: same shape as solvePuzzle (DFS) — { grid, solved, work, aborted }.
function solvePuzzleCDCL(puzzle, budget) {
  const solver = createSolver(puzzle, budget);
  const res = solver.solve();
  return {
    grid: res.grid,
    solved: res.solved === true,
    work: res.work,
    aborted: res.aborted === true,
  };
}

// ---------------------------------------------------------------------------
// Puzzle + propagation
// ---------------------------------------------------------------------------

function parsePuzzle(text) {
  const lines = text.split('\n');
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const rows = [];
  const cols = [];
  for (let r = 0; r < h; r++) {
    const s = (lines[1 + r] ?? '0').trim();
    rows.push(s === '0' || s === '' ? [] : s.split(/\s+/).map(Number));
  }
  for (let c = 0; c < w; c++) {
    const s = (lines[1 + h + c] ?? '0').trim();
    cols.push(s === '0' || s === '' ? [] : s.split(/\s+/).map(Number));
  }
  return { w, h, rows, cols };
}

// Grid: Int8Array(w*h), row-major. Work counter shared per puzzle.
function makeState(puzzle) {
  return {
    w: puzzle.w,
    h: puzzle.h,
    rows: puzzle.rows,
    cols: puzzle.cols,
    grid: new Int8Array(puzzle.w * puzzle.h),
    work: 0,
    budget: 0,
    aborted: false,
  };
}

function countUnknown(st) {
  let u = 0;
  const g = st.grid;
  for (let i = 0; i < g.length; i++) if (g[i] === UNKNOWN) u++;
  return u;
}

function countDetermined(st) {
  let d = 0;
  const g = st.grid;
  for (let i = 0; i < g.length; i++) if (g[i] !== UNKNOWN) d++;
  return d;
}

// Propagate line solving to a fixed point. Returns false on contradiction.
// initR/initC are the initially dirty lines (null = all lines, used at root).
// Only dirty lines are solved; a deduction marks the crossing lines dirty.
// Callers guarantee the grid is already at a fixed point except for the
// initially dirty lines (true: root starts all-unknown, trials change one cell).
function propagate(st, initR, initC) {
  const { w, h, grid } = st;
  const dirtyR = new Uint8Array(h);
  const dirtyC = new Uint8Array(w);
  const stackR = [];
  const stackC = [];
  if (initR === null) {
    for (let r = 0; r < h; r++) { dirtyR[r] = 1; stackR.push(r); }
  } else {
    for (const r of initR) if (!dirtyR[r]) { dirtyR[r] = 1; stackR.push(r); }
  }
  if (initC === null) {
    for (let c = 0; c < w; c++) { dirtyC[c] = 1; stackC.push(c); }
  } else {
    for (const c of initC) if (!dirtyC[c]) { dirtyC[c] = 1; stackC.push(c); }
  }
  const changed = [];
  while (stackR.length > 0 || stackC.length > 0) {
    while (stackR.length > 0) {
      const r = stackR.pop();
      dirtyR[r] = 0;
      const base = r * w;
      for (let c = 0; c < w; c++) LINEBUF[c] = grid[base + c];
      changed.length = 0;
      st.work++;
      const res = solveLine(st.rows[r], LINEBUF, w, changed);
      if (res === -1) return false;
      if (res === 1) {
        for (const c of changed) {
          grid[base + c] = LINEBUF[c];
          if (!dirtyC[c]) { dirtyC[c] = 1; stackC.push(c); }
        }
      }
    }
    while (stackC.length > 0) {
      const c = stackC.pop();
      dirtyC[c] = 0;
      for (let r = 0; r < h; r++) LINEBUF[r] = grid[r * w + c];
      changed.length = 0;
      st.work++;
      const res = solveLine(st.cols[c], LINEBUF, h, changed);
      if (res === -1) return false;
      if (res === 1) {
        for (const r of changed) {
          grid[r * w + c] = LINEBUF[r];
          if (!dirtyR[r]) { dirtyR[r] = 1; stackR.push(r); }
        }
      }
    }
  }
  return true;
}

// Most-constrained line: returns {isRow, index, unknowns, cells:[positions]}.
// Cells are grid indices of unknown cells on that line, in order.
function mostConstrainedLine(st) {
  const { w, h, grid } = st;
  let bestU = Infinity;
  let best = null;
  for (let r = 0; r < h; r++) {
    let u = 0;
    const base = r * w;
    for (let c = 0; c < w; c++) if (grid[base + c] === UNKNOWN) u++;
    if (u > 0 && u < bestU) {
      bestU = u;
      best = { isRow: true, index: r, unknowns: u };
      if (u === 1) break;
    }
  }
  for (let c = 0; c < w; c++) {
    let u = 0;
    for (let r = 0; r < h; r++) if (grid[r * w + c] === UNKNOWN) u++;
    if (u > 0 && u < bestU) {
      bestU = u;
      best = { isRow: false, index: c, unknowns: u };
      if (u === 1) break;
    }
  }
  return best;
}

function lineUnknownCells(st, line) {
  const { w, h, grid } = st;
  const cells = [];
  if (line.isRow) {
    const base = line.index * w;
    for (let c = 0; c < w; c++) if (grid[base + c] === UNKNOWN) cells.push(base + c);
  } else {
    for (let r = 0; r < h; r++) if (grid[r * w + line.index] === UNKNOWN) cells.push(r * w + line.index);
  }
  return cells;
}

// ---------------------------------------------------------------------------
// Probing
// ---------------------------------------------------------------------------
//
// Probe the unknown cells of the most-constrained line: each cell tried both
// ways with propagation. A trial that contradicts forces the opposite value;
// cells both trials agree on are harvested. Returns:
//   -1 contradiction, 0 no harvest, 1 harvested something (grid changed).
// Trial budget is charged to st.work via propagate().

function probe(st, maxTrials) {
  let trials = 0;
  let harvestedAny = false;
  for (;;) {
    const line = mostConstrainedLine(st);
    if (!line) return harvestedAny ? 1 : 0; // solved
    const cells = lineUnknownCells(st, line);
    if (cells.length === 0) return harvestedAny ? 1 : 0;
    let roundHarvest = false;
    for (const cell of cells) {
      if (trials + 2 > maxTrials) return harvestedAny || roundHarvest ? 1 : 0;
      const r = Math.floor(cell / st.w);
      const c = cell - r * st.w;
      // Trial FILLED.
      const snap = st.grid.slice();
      st.grid[cell] = FILLED;
      let okF = propagate(st, [r], [c]);
      let gridF = null;
      if (okF) gridF = st.grid.slice();
      st.grid.set(snap);
      trials++;
      // Trial EMPTY.
      st.grid[cell] = EMPTY;
      let okE = propagate(st, [r], [c]);
      let gridE = null;
      if (okE) gridE = st.grid.slice();
      st.grid.set(snap);
      trials++;
      if (!okF && !okE) return -1;
      if (!okF) {
        st.grid[cell] = EMPTY;
        if (!propagate(st, [r], [c])) return -1;
        roundHarvest = true;
        harvestedAny = true;
        break; // restart: grid changed, re-pick the line
      }
      if (!okE) {
        st.grid[cell] = FILLED;
        if (!propagate(st, [r], [c])) return -1;
        roundHarvest = true;
        harvestedAny = true;
        break;
      }
      // Both ok: harvest agreements.
      let agreed = false;
      const rows = new Set();
      const cols = new Set();
      for (let i = 0; i < st.grid.length; i++) {
        if (st.grid[i] === UNKNOWN && gridF[i] !== UNKNOWN && gridF[i] === gridE[i]) {
          st.grid[i] = gridF[i];
          rows.add(Math.floor(i / st.w));
          cols.add(i % st.w);
          agreed = true;
        }
      }
      if (agreed) {
        if (!propagate(st, [...rows], [...cols])) return -1;
        roundHarvest = true;
        harvestedAny = true;
        break; // restart with the new grid
      }
    }
    if (!roundHarvest) return harvestedAny ? 1 : 0;
    if (st.work > st.budget) { st.aborted = true; return harvestedAny ? 1 : 0; }
  }
}

// ---------------------------------------------------------------------------
// DFS
// ---------------------------------------------------------------------------

function dfs(st, depth, best, dR, dC) {
  if (st.aborted) return null;
  if (st.work > st.budget) { st.aborted = true; return null; }
  if (!propagate(st, dR, dC)) return null;
  if (st.work > st.budget) { st.aborted = true; return null; }
  const u = countUnknown(st);
  if (u === 0) return st.grid.slice();
  const det = countDetermined(st);
  if (det > best.determined) {
    best.determined = det;
    best.grid = st.grid.slice();
  }
  // Probe at every node while the grid is still large enough for it to pay:
  // trials are cheap now that propagation is incremental.
  const pr = probe(st, depth <= 1 ? 400 : 200);
  if (pr === -1) return null;
  if (st.aborted) return null;
  if (pr === 1) {
    const u2 = countUnknown(st);
    if (u2 === 0) return st.grid.slice();
    const det2 = countDetermined(st);
    if (det2 > best.determined) {
      best.determined = det2;
      best.grid = st.grid.slice();
    }
  }
  if (st.work > st.budget) { st.aborted = true; return null; }
  const line = mostConstrainedLine(st);
  if (!line) return st.grid.slice();
  const cells = lineUnknownCells(st, line);
  const cell = cells[0];
  const r = Math.floor(cell / st.w);
  const c = cell - r * st.w;
  for (const val of [FILLED, EMPTY]) {
    const snap = st.grid.slice();
    st.grid[cell] = val;
    const found = dfs(st, depth + 1, best, [r], [c]);
    if (found) return found;
    if (st.aborted) return null;
    st.grid.set(snap);
  }
  return null;
}

function solvePuzzle(puzzle, budget) {
  const st = makeState(puzzle);
  st.budget = budget;
  const best = { determined: -1, grid: null };
  const found = dfs(st, 0, best, null, null);
  if (found) return { grid: found, solved: true, work: st.work, aborted: false };
  const grid = best.grid ?? st.grid;
  return { grid, solved: false, work: st.work, aborted: st.aborted };
}

// ---------------------------------------------------------------------------
// Driver
// ---------------------------------------------------------------------------

function gridToText(grid, w, h) {
  const out = [];
  for (let r = 0; r < h; r++) {
    let s = '';
    for (let c = 0; c < w; c++) s += grid[r * w + c] === FILLED ? '#' : '.';
    out.push(s);
  }
  return out.join('\n') + '\n';
}

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort().filter((id) => {
    try {
      return readFileSync(join(I, id, 'puzzle.txt'), 'utf8').length >= 0;
    } catch {
      return false;
    }
  });
  // Solve in increasing-size order so cheap wins bank first.
  const puzzles = ids.map((id) => {
    const p = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
    p.id = id;
    return p;
  });
  puzzles.sort((a, b) => a.w * a.h - b.w * b.h);

  // Per-puzzle work budgets (line solves). Small puzzles are nearly free.
  // Mid tier: DFS gets a small share (i006 solves at ~10k; i005 never
  // falls to DFS at any budget, so a large DFS share only burns wall) and
  // the CDCL fallback gets the bulk. The big four get a bounded DFS share
  // only (they do not fall at 350k either; CDCL there is out of reach and
  // would only burn wall). Budget by work, not clock — fully deterministic.
  const budgetFor = (p) => {
    const n = p.w * p.h;
    if (n <= 600) return 20000;
    if (n <= 1000) return 40000;
    if (n <= 2200) return 20000;
    return 10000;
  };
  // CDCL fallback budget for the propagation-resistant mid tier only
  // (1500–2500 cells: i005 cracks at ~417k work). Big four excluded.
  // 450k keeps a ~33k margin over the 417k crack point while trimming
  // worst-case wall: a fresh draw with two hard mids ran 57.4s at 500k
  // (limit 60s) — the trim buys ~4s of headroom.
  const cdclBudgetFor = (p) => {
    const n = p.w * p.h;
    if (n >= 1500 && n <= 2500) return 450000;
    return 0;
  };

  for (const p of puzzles) {
    const res = solvePuzzle(p, budgetFor(p));
    let grid = res.grid;
    let solved = res.solved;
    if (!solved) {
      const cb = cdclBudgetFor(p);
      if (cb > 0) {
        const cres = solvePuzzleCDCL(p, cb);
        if (cres.solved) {
          grid = cres.grid;
          solved = true;
        } else {
          // Keep the more-determined grid as the best-effort output.
          let detRes = 0;
          let detC = 0;
          for (let i = 0; i < grid.length; i++) if (grid[i] !== UNKNOWN) detRes++;
          for (let i = 0; i < cres.grid.length; i++) if (cres.grid[i] !== UNKNOWN) detC++;
          if (detC > detRes) grid = cres.grid;
        }
      }
    }
    mkdirSync(join(O, p.id), { recursive: true });
    writeFileSync(join(O, p.id, 'solution.txt'), gridToText(grid, p.w, p.h));
  }
}

main();
