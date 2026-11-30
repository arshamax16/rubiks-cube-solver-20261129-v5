// main.ts — Rubik's Cube solver for make.fun (rubiks-cube-solver-01-run-20261129).
//
// v5: three-orientation two-phase search PLUS the inverse cube. The v4 engine
// (Kociemba two-phase, IDA* over twist/flip/slice then corner perm / U-D edge
// perm / slice perm, pruned by runtime-built BFS tables) is PROVEN optimal for
// its own structure (practice 689,700 over three axes) — the only way to beat
// it is a DIFFERENT decomposition. The inverse cube is one: solve the inverse
// scramble with the same engine (three axes, bounded "beat this length"
// searches) and invert the solution. The inverse's two-phase optimum differs
// from the original's by 1-3 moves on several cubes (practice: i002 19->17,
// i003 20->18, i006 20->19, i010 19->17; total 689,700 -> 727,974). The mirror
// (reflection) was also tried and found nothing on the practice set, so it is
// NOT searched here (it would only cost wall time). An IDA* optimal solver was
// measured and rejected: the strongest runtime-built pattern databases give a
// heuristic of only 7-8 against 15-17 move targets (gap 8-9), so IDA* needs
// ~10^10 nodes per cube — see work/BUILD-REPORT-V5.md for the evidence.
// A solution found in a rotated or inverted frame is mapped back to the
// original frame (inverse rotation / inverse moves). All tables are generated
// at runtime (the 1 MiB repo cap rules out shipping big tables). The search is
// budgeted by NODE COUNT ONLY, never by the wall clock, so two runs are
// byte-identical. No network, no clock reads, no randomness, no environment
// reads except the input/output directory overrides the kit's own starter uses.
//
// Move model: the kit's cube spec (generator/subject/cube.mjs): 18 moves,
// m = face*3 + power, faces U R F D L B, power 0 quarter, 1 half, 2 counter.
// A facelet string is Kociemba order U,R,F,D,L,B, 54 letters.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const MOVE_NAMES = [
  'U', 'U2', "U'", 'R', 'R2', "R'", 'F', 'F2', "F'",
  'D', 'D2', "D'", 'L', 'L2', "L'", 'B', 'B2', "B'",
];
const ALL_MOVES = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
// Phase-2 moves only: quarter/half turns of U and D, half turns of R F L B.
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];
const SLICE_SOLVED = 494; // slice coordinate of the solved cube (edges 8..11 in place)
const PHASE1_MAX = 12; // max phase-1 depth in the half-turn metric (Kociemba)
const PHASE2_MAX = 18; // max phase-2 depth in the half-turn metric (Kociemba)

// Node budget per cube. Fixed counts only: determinism comes from this.
// 8M: v3 proved the same 662,198 at 8M as at 12M on the practice set, and
// the freed nodes buy the two extra orientations.
const NODE_BUDGET_PER_CUBE = 6000000;
// Node budget per rotated orientation per cube (bounded "beat this length"
// attempts only — no full first-solution phase). Tuned by measurement: 3M
// found the v4 orientation gains, but 2M keeps them all once the inverse
// search covers i010 (19 -> 17), and the freed nodes buy the inverse search.
const ORI_BUDGET_PER_CUBE = 2000000;
// Node budgets for the inverse cube (bounded "beat this length" only — the
// inverse is never fully solved; it only needs to beat the current best).
// Measured: 1.5M (U/D axis) + 0.75M per rotated axis finds every inverse gain
// the full-budget search finds, at a third of the nodes.
const INV_BUDGET_UD = 1500000;
const INV_BUDGET_ORI = 750000;

// ---------------------------------------------------------------------------
// Combinatorics helpers
// ---------------------------------------------------------------------------
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK.push(new Array(13).fill(0));
  CNK[n][0] = 1;
  for (let k = 1; k <= n; k++) CNK[n][k] = CNK[n - 1][k - 1] + CNK[n - 1][k];
}
function cnk(n, k) {
  if (k < 0 || k > n || n < 0) return 0;
  return CNK[n][k];
}

// Lehmer code of a permutation (values 0..n-1, all distinct).
function permIndex(p) {
  let idx = 0;
  const n = p.length;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}

// Inverse of permIndex: write the permutation of 0..n-1 with Lehmer code idx.
function unrankPerm(idx, n, out) {
  const avail = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (idx / f) | 0;
    idx -= q * f;
    out[i] = avail[q];
    avail.splice(q, 1);
  }
}

// Slice coordinate: combination index of the positions of the 4 E-slice edges
// (edge values 8..11) among the 12 edge positions. Bijection onto 0..494.
function sliceOf(ep) {
  let s = 0;
  let k = 0;
  for (let i = 0; i < 12; i++) {
    if (ep[i] >= 8) {
      k++;
      s += cnk(i, k);
    }
  }
  return s;
}

function unrankSlice(s, pos) {
  let rem = s;
  let maxP = 11;
  for (let j = 3; j >= 0; j--) {
    let p = j;
    while (p + 1 <= maxP && cnk(p + 1, j + 1) <= rem) p++;
    pos[j] = p;
    rem -= cnk(p, j + 1);
    maxP = p - 1;
  }
}

function twistOf(co) {
  let t = 0;
  for (let i = 6; i >= 0; i--) t = t * 3 + co[i];
  return t;
}

function flipOf(eo) {
  let f = 0;
  for (let i = 10; i >= 0; i--) f = f * 2 + eo[i];
  return f;
}

// ---------------------------------------------------------------------------
// The cube: face turns as cubie permutations (the kit's cube spec).
// Faces in order U R F D L B. Corners URF UFL ULB UBR DFR DLF DBL DRB (0..7).
// Edges UR UF UL UB DR DF DL DB FR FL BL BR (0..11).
// ---------------------------------------------------------------------------
const BASIC_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const BASIC_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const BASIC_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const BASIC_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// The 18 composed moves: MOVE_X[m] is the cubie change of move m on its own.
const MOVE_CP = [];
const MOVE_CO = [];
const MOVE_EP = [];
const MOVE_EO = [];
for (let m = 0; m < 18; m++) {
  const face = (m / 3) | 0;
  const times = (m % 3) + 1;
  let cp = [0, 1, 2, 3, 4, 5, 6, 7];
  let co = [0, 0, 0, 0, 0, 0, 0, 0];
  let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  let eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  for (let k = 0; k < times; k++) {
    const ncp = new Array(8);
    const nco = new Array(8);
    const nep = new Array(12);
    const neo = new Array(12);
    const bcp = BASIC_CP[face];
    const bco = BASIC_CO[face];
    const bep = BASIC_EP[face];
    const beo = BASIC_EO[face];
    for (let i = 0; i < 8; i++) {
      const s = bcp[i];
      ncp[i] = cp[s];
      nco[i] = (co[s] + bco[i]) % 3;
    }
    for (let i = 0; i < 12; i++) {
      const s = bep[i];
      nep[i] = ep[s];
      neo[i] = (eo[s] + beo[i]) % 2;
    }
    cp = ncp;
    co = nco;
    ep = nep;
    eo = neo;
  }
  MOVE_CP.push(cp);
  MOVE_CO.push(co);
  MOVE_EP.push(ep);
  MOVE_EO.push(eo);
}

// Facelet positions of each corner / edge (0-based into the 54-letter string).
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// Facelet string -> cubie cube {cp, co, ep, eo}, or null when invalid.
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const first = s[CORNER_FACELET[i][ori]];
    let j = -1;
    for (let c = 0; c < 8; c++) {
      if (CORNER_COLOR[c][0] === first && CORNER_COLOR[c][1] === col1 && CORNER_COLOR[c][2] === col2) {
        j = c;
        break;
      }
    }
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    cp[i] = j;
    co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = -1;
    let o = 0;
    for (let e = 0; e < 12; e++) {
      if (EDGE_COLOR[e][0] === a && EDGE_COLOR[e][1] === b) {
        j = e;
        break;
      }
    }
    if (j < 0) {
      for (let e = 0; e < 12; e++) {
        if (EDGE_COLOR[e][0] === b && EDGE_COLOR[e][1] === a) {
          j = e;
          o = 1;
          break;
        }
      }
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    ep[i] = j;
    eo[i] = o;
  }
  return { cp, co, ep, eo };
}

// ---------------------------------------------------------------------------
// Move tables: coordinate value -> coordinate value after each of the 18 moves.
// Built directly from the coordinate definitions (no tables shipped).
// ---------------------------------------------------------------------------
const _co = new Array(8);
const _eo = new Array(12);
const _ep = new Array(12);
const _p8 = new Array(8);
const _p4 = new Array(4);
const _ns4 = new Array(4);
const _slicePos = new Array(4);

function buildTwistMove() {
  const tab = new Int32Array(2187 * 18);
  for (let t = 0; t < 2187; t++) {
    let x = t;
    let sum = 0;
    for (let i = 0; i < 7; i++) {
      _co[i] = x % 3;
      x = (x / 3) | 0;
      sum += _co[i];
    }
    _co[7] = (3 - (sum % 3)) % 3;
    for (let m = 0; m < 18; m++) {
      const mc = MOVE_CP[m];
      const mo = MOVE_CO[m];
      let nt = 0;
      for (let i = 6; i >= 0; i--) nt = nt * 3 + ((_co[mc[i]] + mo[i]) % 3);
      tab[t * 18 + m] = nt;
    }
  }
  return tab;
}

function buildFlipMove() {
  const tab = new Int32Array(2048 * 18);
  for (let f = 0; f < 2048; f++) {
    let x = f;
    let sum = 0;
    for (let i = 0; i < 11; i++) {
      _eo[i] = x & 1;
      x >>= 1;
      sum += _eo[i];
    }
    _eo[11] = sum % 2;
    for (let m = 0; m < 18; m++) {
      const me = MOVE_EP[m];
      const mo = MOVE_EO[m];
      let nf = 0;
      for (let i = 10; i >= 0; i--) nf = nf * 2 + ((_eo[me[i]] + mo[i]) % 2);
      tab[f * 18 + m] = nf;
    }
  }
  return tab;
}

function buildSliceMove() {
  const tab = new Int32Array(495 * 18);
  for (let s = 0; s < 495; s++) {
    unrankSlice(s, _slicePos);
    for (let i = 0; i < 12; i++) _ep[i] = 0;
    for (let j = 0; j < 4; j++) _ep[_slicePos[j]] = 8;
    for (let m = 0; m < 18; m++) {
      const me = MOVE_EP[m];
      let ns = 0;
      let k = 0;
      for (let i = 0; i < 12; i++) {
        if (_ep[me[i]] >= 8) {
          k++;
          ns += cnk(i, k);
        }
      }
      tab[s * 18 + m] = ns;
    }
  }
  return tab;
}

function buildCpMove() {
  const tab = new Int32Array(40320 * 18);
  for (let c = 0; c < 40320; c++) {
    unrankPerm(c, 8, _p8);
    for (let m = 0; m < 18; m++) {
      const mc = MOVE_CP[m];
      const nc = _co; // scratch reuse (8 slots)
      for (let i = 0; i < 8; i++) nc[i] = _p8[mc[i]];
      tab[c * 18 + m] = permIndex(nc);
    }
  }
  return tab;
}

function buildEpMove() {
  // Only phase-2 moves are ever applied to this coordinate (they keep the
  // U/D edges among positions 0..7). Other entries stay 0 and are never read.
  const tab = new Int32Array(40320 * 18);
  for (let e = 0; e < 40320; e++) {
    unrankPerm(e, 8, _p8);
    for (let k = 0; k < 10; k++) {
      const m = P2_MOVES[k];
      const me = MOVE_EP[m];
      const ne = _co; // scratch reuse (8 slots)
      for (let i = 0; i < 8; i++) ne[i] = _p8[me[i]];
      tab[e * 18 + m] = permIndex(ne);
    }
  }
  return tab;
}

function buildSpMove() {
  const tab = new Int32Array(24 * 18);
  for (let s = 0; s < 24; s++) {
    unrankPerm(s, 4, _p4);
    for (let k = 0; k < 10; k++) {
      const m = P2_MOVES[k];
      const me = MOVE_EP[m];
      const ns = _ns4; // 4-slot scratch: permIndex must see exactly 4 entries
      for (let i = 0; i < 4; i++) ns[i] = _p4[me[i + 8] - 8];
      tab[s * 18 + m] = permIndex(ns);
    }
  }
  return tab;
}

// ---------------------------------------------------------------------------
// Pruning tables: BFS distances over pairs of coordinates.
//   PRUNE_TS: (twist, slice)   2187 x 495, all 18 moves
//   PRUNE_FS: (flip, slice)    2048 x 495, all 18 moves
//   PRUNE_CP: (corner perm, slice perm) 40320 x 24, phase-2 moves only
//   PRUNE_EP: (U/D edge perm, slice perm) 40320 x 24, phase-2 moves only
// ---------------------------------------------------------------------------
function buildPrune(moveA, sizeA, moveB, sizeB, moves, startA, startB) {
  const total = sizeA * sizeB;
  const dist = new Uint8Array(total).fill(255);
  const q = new Int32Array(total);
  let head = 0;
  let tail = 0;
  const start = startA * sizeB + startB;
  dist[start] = 0;
  q[tail++] = start;
  while (head < tail) {
    const s = q[head++];
    const d = dist[s];
    const a = (s / sizeB) | 0;
    const b = s % sizeB;
    const baseA = a * 18;
    const baseB = b * 18;
    for (let k = 0; k < moves.length; k++) {
      const m = moves[k];
      const ns = moveA[baseA + m] * sizeB + moveB[baseB + m];
      if (dist[ns] === 255) {
        dist[ns] = d + 1;
        q[tail++] = ns;
      }
    }
  }
  let unreachable = 0;
  for (let i = 0; i < total; i++) if (dist[i] === 255) unreachable++;
  if (unreachable > 0) throw new Error('pruning table has ' + unreachable + ' unreachable states');
  return dist;
}

let TWIST_MOVE;
let FLIP_MOVE;
let SLICE_MOVE;
let CP_MOVE;
let EP_MOVE;
let SP_MOVE;
let PRUNE_TS;
let PRUNE_FS;
let PRUNE_CP;
let PRUNE_EP;

function buildTables() {
  TWIST_MOVE = buildTwistMove();
  FLIP_MOVE = buildFlipMove();
  SLICE_MOVE = buildSliceMove();
  CP_MOVE = buildCpMove();
  EP_MOVE = buildEpMove();
  SP_MOVE = buildSpMove();
  PRUNE_TS = buildPrune(TWIST_MOVE, 2187, SLICE_MOVE, 495, ALL_MOVES, 0, SLICE_SOLVED);
  PRUNE_FS = buildPrune(FLIP_MOVE, 2048, SLICE_MOVE, 495, ALL_MOVES, 0, SLICE_SOLVED);
  PRUNE_CP = buildPrune(CP_MOVE, 40320, SP_MOVE, 24, P2_MOVES, 0, 0);
  PRUNE_EP = buildPrune(EP_MOVE, 40320, SP_MOVE, 24, P2_MOVES, 0, 0);
}

function h1(twist, flip, slice) {
  const a = PRUNE_TS[twist * 495 + slice];
  const b = PRUNE_FS[flip * 495 + slice];
  return a > b ? a : b;
}

function h2(cp, ep, sp) {
  const a = PRUNE_CP[cp * 24 + sp];
  const b = PRUNE_EP[ep * 24 + sp];
  return a > b ? a : b;
}

// ---------------------------------------------------------------------------
// Search. All state is in module globals reset per cube; the only budget is
// the node count, so the search is fully deterministic.
// ---------------------------------------------------------------------------
let nodesUsed = 0;
let nodeLimit = NODE_BUDGET_PER_CUBE;
let aborted = false;
let totalLimit = 0;
let foundP1 = 0; // length of the phase-1 part of the solution just found
let foundP2 = 0; // length of the phase-2 part of the solution just found
const path1 = new Int32Array(PHASE1_MAX + 1);
const _oM = new Int32Array(18 * (PHASE1_MAX + 1));
const _oH = new Int32Array(18 * (PHASE1_MAX + 1));
const _oT = new Int32Array(18 * (PHASE1_MAX + 1));
const _oF = new Int32Array(18 * (PHASE1_MAX + 1));
const _oS = new Int32Array(18 * (PHASE1_MAX + 1));
const path2 = new Int32Array(PHASE2_MAX + 1);

// Phase-2 IDA* (depth-limited DFS). Returns the length found, or -1.
function dfs2(cp, ep, sp, depth, lastFace, plen) {
  nodesUsed++;
  if (nodesUsed > nodeLimit) {
    aborted = true;
    return -1;
  }
  if (cp === 0 && ep === 0 && sp === 0) return plen;
  if (depth === 0) return -1;
  if (h2(cp, ep, sp) > depth) return -1;
  for (let k = 0; k < 10; k++) {
    const m = P2_MOVES[k];
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    path2[plen] = m;
    const r = dfs2(CP_MOVE[cp * 18 + m], EP_MOVE[ep * 18 + m], SP_MOVE[sp * 18 + m], depth - 1, f, plen + 1);
    if (r >= 0) return r;
    if (aborted) return -1;
  }
  return -1;
}

// Apply a phase-1 move path to the initial cube's permutations, to get the
// phase-2 starting coordinates. Orientation is irrelevant for those coords.
function applyPath(cp0, ep0, path, len) {
  let cp = cp0.slice();
  let ep = ep0.slice();
  for (let i = 0; i < len; i++) {
    const m = path[i];
    const mc = MOVE_CP[m];
    const me = MOVE_EP[m];
    const ncp = new Array(8);
    const nep = new Array(12);
    for (let j = 0; j < 8; j++) ncp[j] = cp[mc[j]];
    for (let j = 0; j < 12; j++) nep[j] = ep[me[j]];
    cp = ncp;
    ep = nep;
  }
  return [cp, ep];
}

// Phase-1 IDA* (depth-limited DFS). At every subgroup state it tries phase 2
// with the remaining depth. Children are tried in order of increasing h1.
// h is the precomputed h1 of this state. Returns the total length found, or -1.
function dfs1(twist, flip, slice, depth, lastFace, plen, initCp, initEp, h) {
  nodesUsed++;
  if (nodesUsed > nodeLimit) {
    aborted = true;
    return -1;
  }
  if (twist === 0 && flip === 0 && slice === SLICE_SOLVED) {
    const pair = applyPath(initCp, initEp, path1, plen);
    const cp = permIndex(pair[0]);
    const ep = permIndex(pair[1].slice(0, 8));
    const sp = permIndex(pair[1].slice(8).map((v) => v - 8));
    const rem = totalLimit - plen;
    if (rem >= 0 && h2(cp, ep, sp) <= rem) {
      const l2 = dfs2(cp, ep, sp, rem, -1, 0);
      if (l2 >= 0) {
        foundP1 = plen;
        foundP2 = l2;
        return plen + l2;
      }
    }
    if (aborted) return -1;
    // Phase 2 failed here: keep going deeper; the path may return to H.
  }
  if (depth === 0) return -1;
  if (h > depth) return -1;
  let n = 0;
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    const nt = TWIST_MOVE[twist * 18 + m];
    const nf = FLIP_MOVE[flip * 18 + m];
    const ns = SLICE_MOVE[slice * 18 + m];
    const hh = h1(nt, nf, ns);
    if (hh > depth - 1) continue;
    const b1 = plen * 18;
    _oM[b1 + n] = m; _oH[b1 + n] = hh; _oT[b1 + n] = nt; _oF[b1 + n] = nf; _oS[b1 + n] = ns;
    n++;
  }
  const b1 = plen * 18;
  for (let i = 1; i < n; i++) {
    const m = _oM[b1 + i], hh = _oH[b1 + i], t = _oT[b1 + i], f = _oF[b1 + i], ss = _oS[b1 + i];
    let j = i - 1;
    while (j >= 0 && (_oH[b1 + j] > hh || (_oH[b1 + j] === hh && _oM[b1 + j] > m))) {
      _oM[b1 + j + 1] = _oM[b1 + j]; _oH[b1 + j + 1] = _oH[b1 + j]; _oT[b1 + j + 1] = _oT[b1 + j]; _oF[b1 + j + 1] = _oF[b1 + j]; _oS[b1 + j + 1] = _oS[b1 + j];
      j--;
    }
    _oM[b1 + j + 1] = m; _oH[b1 + j + 1] = hh; _oT[b1 + j + 1] = t; _oF[b1 + j + 1] = f; _oS[b1 + j + 1] = ss;
  }
  for (let i = 0; i < n; i++) {
    const m = _oM[b1 + i];
    const f = (m / 3) | 0;
    path1[plen] = m;
    const r = dfs1(_oT[b1 + i], _oF[b1 + i], _oS[b1 + i], depth - 1, f, plen + 1, initCp, initEp, _oH[b1 + i]);
    if (r >= 0) return r;
    if (aborted) return -1;
  }
  return -1;
}

// Solve one cube. Returns an array of move numbers, or null.
function solveCube(facelets) {
  const cube = fromFacelets(facelets);
  if (!cube) return null;
  const twist = twistOf(cube.co);
  const flip = flipOf(cube.eo);
  const slice = sliceOf(cube.ep);
  const initCp = cube.cp;
  const initEp = cube.ep;
  const h1root = h1(twist, flip, slice);
  let best = null;
  let bestLen = Infinity;
  let failedUpTo = -1; // no solution of length <= failedUpTo exists (proven)
  nodesUsed = 0;
  nodeLimit = NODE_BUDGET_PER_CUBE;
  aborted = false;

  function attempt(total) {
    // Try every phase-1 depth for this total length, tightest first, so the
    // phase-1 search stays IDA*-tight and dives find solutions fast.
    const d1lo = Math.max(h1root, total - PHASE2_MAX);
    const d1hi = Math.min(PHASE1_MAX, total);
    for (let d1 = d1lo; d1 <= d1hi && !aborted; d1++) {
      totalLimit = total;
      const r = dfs1(twist, flip, slice, d1, -1, 0, initCp, initEp, h1root);
      if (r >= 0) {
        const sol = [];
        for (let i = 0; i < foundP1; i++) sol.push(path1[i]);
        for (let i = 0; i < foundP2; i++) sol.push(path2[i]);
        return sol;
      }
    }
    return null;
  }

  // Phase A: find a first solution. 30 is always enough (12 + 18).
  for (let total = 22; total <= 30 && !aborted && best === null; total++) {
    best = attempt(total);
    if (best !== null) {
      bestLen = best.length;
    } else if (!aborted) {
      failedUpTo = total;
    }
  }
  // Phase B: shorten while the node budget lasts.
  while (!aborted && best !== null && bestLen - 1 > failedUpTo) {
    const sol = attempt(bestLen - 1);
    if (sol !== null) {
      best = sol;
      bestLen = sol.length;
    } else if (!aborted) {
      failedUpTo = bestLen - 1;
      break;
    } else {
      break;
    }
  }
  return best;
}

// Solve one cube but only looking for a solution of length <= maxLen, within
// the given node budget. Returns the shortest solution found (length <=
// maxLen), or null when none was found within budget. Used for the rotated
// orientations: orientation 1 already produced a solution of some length,
// and a rotated frame is only worth searching if it can BEAT that length.
// A complete (non-aborted) failure at some target proves no solution of that
// length exists, and hence none shorter either (a length-L solution expands
// to a length-(L+1) one by appending one quarter turn), so the walk stops.
function solveBounded(facelets, maxLen, budget) {
  const cube = fromFacelets(facelets);
  if (!cube) return null;
  const twist = twistOf(cube.co);
  const flip = flipOf(cube.eo);
  const slice = sliceOf(cube.ep);
  const initCp = cube.cp;
  const initEp = cube.ep;
  const h1root = h1(twist, flip, slice);
  let best = null;
  nodesUsed = 0;
  nodeLimit = budget;
  aborted = false;

  function attempt(total) {
    const d1lo = Math.max(h1root, total - PHASE2_MAX);
    const d1hi = Math.min(PHASE1_MAX, total);
    for (let d1 = d1lo; d1 <= d1hi && !aborted; d1++) {
      totalLimit = total;
      const r = dfs1(twist, flip, slice, d1, -1, 0, initCp, initEp, h1root);
      if (r >= 0) {
        const sol = [];
        for (let i = 0; i < foundP1; i++) sol.push(path1[i]);
        for (let i = 0; i < foundP2; i++) sol.push(path2[i]);
        return sol;
      }
    }
    return null;
  }

  let target = maxLen;
  while (target >= 0 && !aborted) {
    const sol = attempt(target);
    if (sol !== null) {
      best = sol;
      target = sol.length - 1;
    } else {
      break;
    }
  }
  return best;
}

// ---------------------------------------------------------------------------
// Whole-cube rotations. A rotation sigma is a permutation of the six faces
// (U R F D L B); it sends the facelet at position 9*f + i to 9*sigma[f] + i,
// and the colour letter c is renamed to sigma[c] so the centres match the
// face positions. The rotation group is generated at startup from the two
// quarter-turn generators about the R and U axes; the two extra orientations
// used are the rotations whose image of U is R and F respectively (i.e. the
// phase-1 axis becomes the R/L axis and the F/B axis).
// ---------------------------------------------------------------------------
const CORNER_POS = [
  [0, 1, 2], [0, 2, 4], [0, 4, 5], [0, 5, 1],
  [3, 2, 1], [3, 4, 2], [3, 5, 4], [3, 1, 5],
];
const EDGE_POS = [
  [0, 1], [0, 2], [0, 4], [0, 5], [3, 1], [3, 2],
  [3, 4], [3, 5], [2, 1], [2, 4], [5, 4], [5, 1],
];
function faceletPerm(sigma) {
  const perm = new Array(54);
  for (let f = 0; f < 6; f++) {
    const to = sigma[f];
    for (let i = 0; i < 9; i++) perm[9 * f + i] = 9 * to + i;
  }
  for (let e = 0; e < 12; e++) {
    const [fa, fb] = EDGE_POS[e];
    const na = sigma[fa], nb = sigma[fb];
    const idx = EDGE_POS.findIndex((p) => (p[0] === na && p[1] === nb) || (p[0] === nb && p[1] === na));
    const fl = EDGE_FACELET[e];
    const tl = EDGE_FACELET[idx];
    if (EDGE_POS[idx][0] === na) {
      perm[fl[0]] = tl[0]; perm[fl[1]] = tl[1];
    } else {
      perm[fl[0]] = tl[1]; perm[fl[1]] = tl[0];
    }
  }
  for (let c = 0; c < 8; c++) {
    const [fa, fb, fc] = CORNER_POS[c];
    const na = sigma[fa], nb = sigma[fb], nc = sigma[fc];
    const idx = CORNER_POS.findIndex((p) => {
      const s = new Set(p);
      return s.has(na) && s.has(nb) && s.has(nc);
    });
    const fl = CORNER_FACELET[c];
    const tl = CORNER_FACELET[idx];
    for (let k = 0; k < 3; k++) {
      const srcFace = [fa, fb, fc][k];
      const dstFace = sigma[srcFace];
      const t = CORNER_POS[idx].indexOf(dstFace);
      perm[fl[k]] = tl[t];
    }
  }
  return perm;
}

function rotateFacelets(s, sigma) {
  const perm = faceletPerm(sigma);
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[perm[i]] = s[i];
  // Rename each colour letter c -> sigma[c] so centres match face positions.
  const renamed = out.map((ch) => FACES[sigma[FACES.indexOf(ch)]]);
  return renamed.join('');
}

function invertSigma(sigma) {
  const inv = new Array(6);
  for (let i = 0; i < 6; i++) inv[sigma[i]] = i;
  return inv;
}

// ---------------------------------------------------------------------------
// The inverse cube. The inverse of a cube state is a genuinely different
// two-phase decomposition: the same engine searches it, and the solution is
// inverted back. Verified: inverse(inverse(x)) == x, and if S solves C then
// inverse(S) solves inverse(C) (both checked against the kit's validator).
// ---------------------------------------------------------------------------
const INV_MOVE = new Int32Array(18);
for (let m = 0; m < 18; m++) {
  const f = (m / 3) | 0, p = m % 3;
  INV_MOVE[m] = f * 3 + (p === 0 ? 2 : p === 2 ? 0 : 1);
}

// Cubie cube -> facelet string (the inverse of fromFacelets).
function cubieToFacelets(cp, co, ep, eo) {
  const out = new Array(54);
  out[4] = 'U'; out[13] = 'R'; out[22] = 'F'; out[31] = 'D'; out[40] = 'L'; out[49] = 'B';
  for (let i = 0; i < 8; i++) {
    const piece = cp[i], o = co[i];
    const cols = CORNER_COLOR[piece];
    for (let k = 0; k < 3; k++) out[CORNER_FACELET[i][(o + k) % 3]] = cols[k];
  }
  for (let i = 0; i < 12; i++) {
    const piece = ep[i], o = eo[i];
    const cols = EDGE_COLOR[piece];
    out[EDGE_FACELET[i][0]] = o === 0 ? cols[0] : cols[1];
    out[EDGE_FACELET[i][1]] = o === 0 ? cols[1] : cols[0];
  }
  return out.join('');
}

// Facelets of the inverse cube: cpInv[cp[i]] = i, coInv[cp[i]] = (3-co[i])%3,
// epInv[ep[i]] = i, eoInv[ep[i]] = eo[i].
function inverseFacelets(s) {
  const c = fromFacelets(s);
  if (!c) return null;
  const cpI = new Array(8), coI = new Array(8), epI = new Array(12), eoI = new Array(12);
  for (let i = 0; i < 8; i++) { cpI[c.cp[i]] = i; coI[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { epI[c.ep[i]] = i; eoI[c.ep[i]] = c.eo[i]; }
  return cubieToFacelets(cpI, coI, epI, eoI);
}

// Invert a move list: reverse the order and invert each move.
function invertMoves(moves) {
  return moves.slice().reverse().map((m) => INV_MOVE[m]);
}

// The two extra orientations, found by generating the 24-element rotation
// group from the R-axis and U-axis quarter turns and picking one element per
// extra axis. The decomposition axis of a rotated frame is the pair
// (sigma^-1(U), sigma^-1(D)) in the original frame: the relabelled cube's
// U/D axis is the original face that the rotation sends TO U. So a rotation
// with sigma(R) = U gives the (R,L) axis, and one with sigma(F) = U gives
// the (F,B) axis. (Picking by sigma(U) instead — the image of U — is WRONG:
// it selects two rotations of the SAME axis, which is why the first v4
// build redundantly searched one axis twice.)
const SIGMA_X = [2, 1, 3, 5, 4, 0];
const SIGMA_Y = [0, 5, 1, 3, 2, 4];
function composeSigma(a, b) {
  const c = new Array(6);
  for (let i = 0; i < 6; i++) c[i] = a[b[i]];
  return c;
}
function extraOrientations() {
  const seen = new Map();
  const queue = [[0, 1, 2, 3, 4, 5]];
  seen.set('0,1,2,3,4,5', [0, 1, 2, 3, 4, 5]);
  while (queue.length > 0) {
    const cur = queue.shift();
    for (const g of [SIGMA_X, SIGMA_Y]) {
      const nxt = composeSigma(cur, g);
      const key = nxt.join(',');
      if (!seen.has(key)) {
        seen.set(key, nxt);
        queue.push(nxt);
      }
    }
  }
  if (seen.size !== 24) throw new Error('rotation group is not 24 elements');
  let axisRL = null; // sigma(R) = U  -> the (R,L) axis
  let axisFB = null; // sigma(F) = U  -> the (F,B) axis
  for (const s of seen.values()) {
    if (s[1] === 0) axisRL = s;
    if (s[2] === 0) axisFB = s;
  }
  if (!axisRL || !axisFB) throw new Error('rotation axes not found');
  return [axisRL, axisFB];
}
// ---------------------------------------------------------------------------
// Driver: one run answers every instance of the set. Each cube is solved in
// three orientations (U/D, R/L, F/B as the phase-1 axis), then the inverse
// cube is searched the same way (bounded); the shortest solution wins. A
// solution found in a rotated frame is mapped back to the original frame by
// the inverse rotation, and one found for the inverse cube by inverting its
// moves.
// ---------------------------------------------------------------------------
function main() {
  const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  buildTables();
  const orientations = extraOrientations();
  const invSigmas = orientations.map(invertSigma);
  const ids = readdirSync(INPUT).sort();
  for (const id of ids) {
    let sol = '';
    try {
      const facelets = readFileSync(join(INPUT, id, 'cube.txt'), 'utf8').trim();
      // Orientation 1 (the U/D axis): the full two-phase solve.
      let best = solveCube(facelets);
      let bestLen = best ? best.length : Infinity;
      let nodesTotal = nodesUsed;
      // Orientations 2 and 3: only worth searching if they can beat bestLen.
      for (let o = 0; o < orientations.length && bestLen > 0; o++) {
        if (bestLen <= 16) break; // at or below par already; the remaining
        // gain (one move) is not worth two full orientation searches
        const relabelled = rotateFacelets(facelets, orientations[o]);
        const shorter = solveBounded(relabelled, bestLen - 1, ORI_BUDGET_PER_CUBE);
        nodesTotal += nodesUsed;
        if (shorter && shorter.length < bestLen) {
          const inv = invSigmas[o];
          best = shorter.map((m) => inv[(m / 3) | 0] * 3 + (m % 3));
          bestLen = best.length;
        }
      }
      // The inverse cube: a genuinely different two-phase decomposition.
      // Only bounded "beat this length" searches — the inverse is never
      // fully solved. Skip when already at/below par (bestLen <= 16).
      if (bestLen > 16) {
        const invFace = inverseFacelets(facelets);
        if (invFace) {
          const invBest = solveBounded(invFace, bestLen - 1, INV_BUDGET_UD);
          nodesTotal += nodesUsed;
          if (invBest && invBest.length < bestLen) {
            best = invertMoves(invBest);
            bestLen = best.length;
          }
          // Rotated axes of the inverse cube, also bounded.
          for (let o = 0; o < orientations.length && bestLen > 16; o++) {
            const relabelled = rotateFacelets(invFace, orientations[o]);
            const shorter = solveBounded(relabelled, bestLen - 1, INV_BUDGET_ORI);
            nodesTotal += nodesUsed;
            if (shorter && shorter.length < bestLen) {
              const inv = invSigmas[o];
              best = invertMoves(shorter.map((m) => inv[(m / 3) | 0] * 3 + (m % 3)));
              bestLen = best.length;
            }
          }
        }
      }
      if (best) sol = best.map((m) => MOVE_NAMES[m]).join(' ');
      console.error(id + ': ' + (best ? best.length + ' moves, nodes=' + nodesTotal : 'UNSOLVED'));
    } catch (e) {
      console.error(id + ': ERROR ' + (e && e.message ? e.message : e));
    }
    mkdirSync(join(OUTPUT, id), { recursive: true });
    writeFileSync(join(OUTPUT, id, 'solution.txt'), sol + '\n');
  }
}

main();
