// Rubik's Cube solver: Kociemba two-phase with deterministic work budget.
// Phase 1 drives twist/flip/slice coordinates into subgroup G1; phase 2
// solves inside G1. Several phase-1 solutions are enumerated (increasing
// depth) and the shortest total (after merging the phase boundary) wins.
// All pruning tables are generated at startup; search budgets count nodes,
// never the clock, so two runs write identical bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
// Corner order URF UFL ULB UBR DFR DLF DBL DRB; edge order UR UF UL UB DR DF DL DB FR FL BL BR.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
const f = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [f('U', 9), f('R', 1), f('F', 3)], [f('U', 7), f('F', 1), f('L', 3)],
  [f('U', 1), f('L', 1), f('B', 3)], [f('U', 3), f('B', 1), f('R', 3)],
  [f('D', 3), f('F', 9), f('R', 7)], [f('D', 1), f('L', 9), f('F', 7)],
  [f('D', 7), f('B', 9), f('L', 7)], [f('D', 9), f('R', 9), f('B', 7)],
];
const EDGE_FACELET = [
  [f('U', 6), f('R', 2)], [f('U', 8), f('F', 2)], [f('U', 4), f('L', 2)], [f('U', 2), f('B', 2)],
  [f('D', 6), f('R', 8)], [f('D', 2), f('F', 8)], [f('D', 4), f('L', 8)], [f('D', 8), f('B', 8)],
  [f('F', 6), f('R', 4)], [f('F', 4), f('L', 6)], [f('B', 6), f('L', 4)], [f('B', 4), f('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function identity() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function cloneCube(c) { return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() }; }
function multiply(c, m) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 8; to++) { const from = m.cp[to]; cp[to] = c.cp[from]; co[to] = (c.co[from] + m.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { const from = m.ep[to]; ep[to] = c.ep[from]; eo[to] = (c.eo[from] + m.eo[to]) % 2; }
  c.cp = cp; c.co = co; c.ep = ep; c.eo = eo;
  return c;
}
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = identity();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); c.cp[i] = j; c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); c.ep[i] = j; c.eo[i] = o;
  }
  return c;
}

// 18 move cubies: face*3+power (power 0 quarter, 1 half, 2 counter-quarter).
const MOVES = [];
for (let face = 0; face < 6; face++) {
  for (let power = 0; power < 3; power++) {
    const c = identity();
    for (let k = 0; k <= power; k++) multiply(c, BASIC[face]);
    MOVES.push(c);
  }
}
const PHASE2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16]; // U U2 U' D D2 D' R2 L2 F2 B2
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---- coordinates ----
const BINOM = [];
for (let n = 0; n <= 12; n++) { BINOM.push(new Array(13).fill(0)); BINOM[n][0] = 1; for (let k = 1; k <= n; k++) BINOM[n][k] = BINOM[n - 1][k - 1] + (BINOM[n - 1][k] || 0); }
function getTwist(c) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + c.co[i]; return t; }
function getFlip(c) { let t = 0; for (let i = 0; i < 11; i++) t = t * 2 + c.eo[i]; return t; }
function getSlice(c) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (c.ep[i] >= 8) pos.push(i);
  let r = 0;
  for (let k = 0; k < 4; k++) r += BINOM[pos[k]][k + 1];
  return r; // solved cube: pos [8,9,10,11] -> 494
}
const SLICE_GOAL = 494;
function permRank(p) {
  const n = p.length;
  let r = 0;
  for (let i = 0; i < n; i++) {
    let smaller = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) smaller++;
    r = r * (n - i) + smaller;
  }
  return r;
}
function permUnrank(rank, n) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  const out = new Array(n);
  let r = rank;
  const fact = [1];
  for (let i = 1; i <= n; i++) fact.push(fact[i - 1] * i);
  for (let i = 0; i < n; i++) {
    const idx = Math.floor(r / fact[n - 1 - i]);
    r -= idx * fact[n - 1 - i];
    out[i] = avail.splice(idx, 1)[0];
  }
  return out;
}
function getCorner(c) { return permRank(c.cp); }
function getEdge8(c) { return permRank(c.ep.slice(0, 8)); }
function getSlicePerm(c) { return permRank([c.ep[8] - 8, c.ep[9] - 8, c.ep[10] - 8, c.ep[11] - 8]); }

function twistRep(t) {
  const c = identity();
  let x = t, sum = 0;
  for (let i = 6; i >= 0; i--) { c.co[i] = x % 3; sum += c.co[i]; x = (x / 3) | 0; }
  c.co[7] = (3 - (sum % 3)) % 3;
  return c;
}
function flipRep(t) {
  const c = identity();
  let x = t, sum = 0;
  for (let i = 10; i >= 0; i--) { c.eo[i] = x % 2; sum += c.eo[i]; x = (x / 2) | 0; }
  c.eo[11] = sum % 2;
  return c;
}
function sliceRep(r) {
  const c = identity();
  const pos = [0, 0, 0, 0];
  let rem = r;
  for (let k = 3; k >= 0; k--) {
    let p = k;
    while (BINOM[p + 1][k + 1] <= rem) p++;
    pos[k] = p;
    rem -= BINOM[p][k + 1];
  }
  const isSlicePos = new Array(12).fill(false);
  for (const p of pos) isSlicePos[p] = true;
  let si = 8, ui = 0;
  for (let i = 0; i < 12; i++) c.ep[i] = isSlicePos[i] ? si++ : ui++;
  return c;
}
function cornerRep(r) { const c = identity(); c.cp = permUnrank(r, 8); return c; }
function edgeRep(r) { const c = identity(); const p = permUnrank(r, 8); for (let i = 0; i < 8; i++) c.ep[i] = p[i]; return c; }
function slicePermRep(r) { const c = identity(); const p = permUnrank(r, 4); for (let i = 0; i < 4; i++) c.ep[8 + i] = p[i] + 8; return c; }

// ---- move tables ----
const twistMove = new Uint16Array(2187 * 18);
const flipMove = new Uint16Array(2048 * 18);
const sliceMove = new Uint16Array(495 * 18);
const cornerMove = new Uint32Array(40320 * 10);
const edgeMove = new Uint32Array(40320 * 10);
const slicePermMove = new Uint8Array(24 * 10);
function buildMoveTables() {
  for (let t = 0; t < 2187; t++) { const rep = twistRep(t); for (let m = 0; m < 18; m++) { const c = cloneCube(rep); multiply(c, MOVES[m]); twistMove[t * 18 + m] = getTwist(c); } }
  for (let t = 0; t < 2048; t++) { const rep = flipRep(t); for (let m = 0; m < 18; m++) { const c = cloneCube(rep); multiply(c, MOVES[m]); flipMove[t * 18 + m] = getFlip(c); } }
  for (let t = 0; t < 495; t++) { const rep = sliceRep(t); for (let m = 0; m < 18; m++) { const c = cloneCube(rep); multiply(c, MOVES[m]); sliceMove[t * 18 + m] = getSlice(c); } }
  for (let t = 0; t < 40320; t++) { const rep = cornerRep(t); for (let pi = 0; pi < 10; pi++) { const c = cloneCube(rep); multiply(c, MOVES[PHASE2_MOVES[pi]]); cornerMove[t * 10 + pi] = getCorner(c); } }
  for (let t = 0; t < 40320; t++) { const rep = edgeRep(t); for (let pi = 0; pi < 10; pi++) { const c = cloneCube(rep); multiply(c, MOVES[PHASE2_MOVES[pi]]); edgeMove[t * 10 + pi] = getEdge8(c); } }
  for (let t = 0; t < 24; t++) { const rep = slicePermRep(t); for (let pi = 0; pi < 10; pi++) { const c = cloneCube(rep); multiply(c, MOVES[PHASE2_MOVES[pi]]); slicePermMove[t * 10 + pi] = getSlicePerm(c); } }
}

// ---- pruning tables (BFS) ----
function bfsPrune(sizeA, sizeB, goalA, goalB, moveA, moveB, nMoves, aStride) {
  const table = new Uint8Array(sizeA * sizeB).fill(255);
  const queue = new Int32Array(sizeA * sizeB);
  let qh = 0, qt = 0;
  const start = goalA * sizeB + goalB;
  table[start] = 0; queue[qt++] = start;
  while (qh < qt) {
    const cur = queue[qh++];
    const a = (cur / sizeB) | 0, b = cur % sizeB;
    const d = table[cur] + 1;
    for (let m = 0; m < nMoves; m++) {
      const na = moveA[a * aStride + m];
      const nb = moveB[b * aStride + m];
      const nidx = na * sizeB + nb;
      if (table[nidx] === 255) { table[nidx] = d; queue[qt++] = nidx; }
    }
  }
  return table;
}
let pruneTwistSlice, pruneFlipSlice, pruneCornerSlice, pruneEdgeSlice;
function buildPruneTables() {
  pruneTwistSlice = bfsPrune(2187, 495, 0, SLICE_GOAL, twistMove, sliceMove, 18, 18);
  pruneFlipSlice = bfsPrune(2048, 495, 0, SLICE_GOAL, flipMove, sliceMove, 18, 18);
  pruneCornerSlice = bfsPrune(40320, 24, 0, 0, cornerMove, slicePermMove, 10, 10);
  pruneEdgeSlice = bfsPrune(40320, 24, 0, 0, edgeMove, slicePermMove, 10, 10);
}

// ---- search ----
let nodeCount = 0;
let p2Start = 0;
let p2Limit = Infinity;

function solvePhase2(corner, edge, sp, maxDepth, nodeLimit) {
  // iterative deepening from heuristic to maxDepth; returns move array or null
  const h0 = Math.max(pruneCornerSlice[corner * 24 + sp], pruneEdgeSlice[edge * 24 + sp]);
  p2Start = nodeCount;
  p2Limit = nodeLimit;
  const path = [];
  for (let limit = h0; limit <= maxDepth; limit++) {
    path.length = 0;
    if (dfs2(corner, edge, sp, limit, -1, path)) return path.slice();
    if (nodeCount - p2Start > p2Limit) return null;
  }
  return null;
}
function dfs2(corner, edge, sp, remaining, lastFace, path) {
  nodeCount++;
  if (remaining === 0) return corner === 0 && edge === 0 && sp === 0;
  const h = Math.max(pruneCornerSlice[corner * 24 + sp], pruneEdgeSlice[edge * 24 + sp]);
  if (h > remaining) return false;
  if (corner === 0 && edge === 0 && sp === 0) return true;
  for (let pi = 0; pi < 10; pi++) {
    const m = PHASE2_MOVES[pi];
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    // Opposite faces commute: keep same-axis runs in increasing face order.
    if (lastFace >= 0 && (face % 3) === (lastFace % 3) && face < lastFace) continue;
    path.push(m);
    if (dfs2(cornerMove[corner * 10 + pi], edgeMove[edge * 10 + pi], slicePermMove[sp * 10 + pi], remaining - 1, face, path)) return true;
    path.pop();
    if (nodeCount - p2Start > p2Limit) return false;
  }
  return false;
}

function simplify(moves) {
  const out = [];
  for (const m of moves) {
    const face = (m / 3) | 0, pow = (m % 3) + 1; // quarter turns 1..3
    if (out.length > 0 && ((out[out.length - 1] / 3) | 0) === face) {
      const prev = out.pop();
      const np = ((prev % 3) + 1 + pow) % 4;
      if (np !== 0) out.push(face * 3 + (np - 1));
    } else out.push(m);
  }
  return out;
}

function solveCube(start) {
  if (isSolved(start)) return [];
  const t0 = getTwist(start), f0 = getFlip(start), s0 = getSlice(start);
  const h1 = Math.max(pruneTwistSlice[t0 * 495 + s0], pruneFlipSlice[f0 * 495 + s0]);
  // Integrated search: enumerate phase-1 solutions depth by depth; at each
  // G1 state run phase 2 bounded by the best total so far. All budgets count
  // search nodes, so the result is deterministic.
  nodeCount = 0;
  const TOTAL_CAP = 30000000;
  const PER_CALL = 1000000;
  let best = null;
  const p1path = [];
  const tryLeaf = () => {
    const c = cloneCube(start);
    for (const m of p1path) multiply(c, MOVES[m]);
    const corner = getCorner(c), edge = getEdge8(c), sp = getSlicePerm(c);
    const h2 = Math.max(pruneCornerSlice[corner * 24 + sp], pruneEdgeSlice[edge * 24 + sp]);
    const bestLen = best === null ? 100 : best.length;
    if (p1path.length + h2 >= bestLen + 2) return;
    const maxP2 = best === null ? 30 : bestLen - p1path.length;
    if (maxP2 < 0) return;
    const perCall = h2 <= 6 ? 3000000 : h2 <= 8 ? 1000000 : 400000;
    const p2 = solvePhase2(corner, edge, sp, maxP2, perCall);
    if (p2 !== null) {
      const total = simplify([...p1path, ...p2]);
      if (best === null || total.length < best.length) best = total;
    }
  };
  const dfs1 = (twist, flip, slice, remaining, lastFace) => {
    nodeCount++;
    if (nodeCount > TOTAL_CAP) return;
    if (remaining === 0) {
      if (twist === 0 && flip === 0 && slice === SLICE_GOAL) tryLeaf();
      return;
    }
    const h = Math.max(pruneTwistSlice[twist * 495 + slice], pruneFlipSlice[flip * 495 + slice]);
    if (h > remaining) return;
    // Even a perfect phase 2 cannot beat best if phase 1 alone is too long.
    if (best !== null && p1path.length + h >= best.length + 2) return;
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      if (face === lastFace) continue;
      if (lastFace >= 0 && (face % 3) === (lastFace % 3) && face < lastFace) continue;
      p1path.push(m);
      dfs1(twistMove[twist * 18 + m], flipMove[flip * 18 + m], sliceMove[slice * 18 + m], remaining - 1, face);
      p1path.pop();
      if (nodeCount > TOTAL_CAP) return;
    }
  };
  for (let depth = h1; depth <= 13; depth++) {
    if (best !== null && depth >= best.length + 2) break;
    p1path.length = 0;
    dfs1(t0, f0, s0, depth, -1);
    if (nodeCount > TOTAL_CAP) break;
  }
  if (best === null) {
    // Fallback: first phase-1 solution at any depth + unbounded phase 2.
    let found = false;
    const dfs1f = (twist, flip, slice, remaining, lastFace) => {
      if (found) return;
      if (remaining === 0) {
        if (twist === 0 && flip === 0 && slice === SLICE_GOAL) {
          const c = cloneCube(start);
          for (const m of p1path) multiply(c, MOVES[m]);
          const p2 = solvePhase2(getCorner(c), getEdge8(c), getSlicePerm(c), 30, Infinity);
          if (p2 !== null) { best = simplify([...p1path, ...p2]); found = true; }
        }
        return;
      }
      const h = Math.max(pruneTwistSlice[twist * 495 + slice], pruneFlipSlice[flip * 495 + slice]);
      if (h > remaining) return;
      for (let m = 0; m < 18; m++) {
        const face = (m / 3) | 0;
        if (face === lastFace) continue;
        if (lastFace >= 0 && (face % 3) === (lastFace % 3) && face < lastFace) continue;
        p1path.push(m);
        dfs1f(twistMove[twist * 18 + m], flipMove[flip * 18 + m], sliceMove[slice * 18 + m], remaining - 1, face);
        p1path.pop();
        if (found) return;
      }
    };
    for (let depth = h1; depth <= 12 && !found; depth++) {
      p1path.length = 0;
      dfs1f(t0, f0, s0, depth, -1);
    }
  }
  return best === null ? [] : best;
}

buildMoveTables();
buildPruneTables();

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  let text = '';
  try { text = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim(); } catch { text = ''; }
  let answer = '\n';
  const cube = text ? fromFacelets(text) : null;
  if (cube) {
    const sol = solveCube(cube);
    answer = sol.length === 0 ? '\n' : sol.map(moveName).join(' ') + '\n';
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), answer);
}
