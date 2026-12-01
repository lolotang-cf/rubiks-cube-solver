// Rubik's Cube solver for make.fun bounty "Build the best Rubik's Cube solver, 29 November 2026"
// (rubiks-cube-solver-01-run-20261129).
//
// fastH-nodes (round 5, 2026-12-01): main-improved-fastG.ts (822,408 at
// 740,110,965 nodes) with the orchestration replaced by the round-5 scheme
// (C before B, D-early, N-before-I/view-desc D tie-break, 541M cap).
// Score 822,408, moves [16,17,16,15,17,16,16,18,19,17], 522,110,965 nodes
// on the practice set. Engine (Cube model, two-phase core, move/pruning
// tables, solve()) is fastG verbatim — see work/merge2-RESULT.md for its
// provenance. Orchestration details, per-phase accounting, variant table
// and caveats: work/round5-nodes/nodes5-RESULT.md.
// Deterministic: every search is bounded by a node count, never by the
// clock, so two runs write the same bytes.
//
// The two-phase core (Cube model, move/pruning tables, phase-1/phase-2 search)
// is make.fun's own two-phase 1.0.0 baseline from the competition kit, derived
// from cubejs 1.3.2 (MIT, Copyright (c) 2013-2017 Petri Lehtinen,
// Copyright (c) 2018 Ludovic Fernandez); see LICENSE and NOTICE in this
// repository. The multi-view / NISS orchestration, whole-cube rotations and
// move simplification are original work for this entry; the engine rewrite,
// (twist,flip) pruning table and budget plan are original work for this entry.
//
// Usage (as the harness runs it): node main.ts
//   reads  /input/<id>/cube.txt (or $MAKEFUN_INPUT_DIR) for i001..i010
//   writes /output/<id>/solution.txt (or $MAKEFUN_OUTPUT_DIR)
// Node 22, no dependencies, no network.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// The 3x3x3 cube of rubiks-cube-solver-01: make.fun's cubie model, ported from cubejs 1.3.2's src/cube.coffee (MIT,
// "Copyright (c) 2013-2017 Petri Lehtinen <petri@digip.org>", "Copyright (c) 2018 Ludovic Fernandez"), the face turns
// only. Pure: it reads nothing but its arguments. The generator, the checker and the kit's solvers share it.
//
// The facelet string (cube.txt) is Kociemba's: 54 letters, the faces in the order U, R, F, D, L, B, nine facelets
// each, read row by row as the face is seen from outside the cube with U up for R, F, L and B, F at the bottom of U's
// picture and F at the top of D's. Each letter names the face whose centre colour the facelet has, so the solved cube
// is UUUUUUUUURRRRRRRRRFFFFFFFFFDDDDDDDDDLLLLLLLLLBBBBBBBBB. The net, facelet numbers 1 to 9 a face:
//
//              U1 U2 U3
//              U4 U5 U6
//              U7 U8 U9
//    L1 L2 L3  F1 F2 F3  R1 R2 R3  B1 B2 B3
//    L4 L5 L6  F4 F5 F6  R4 R5 R6  B4 B5 B6
//    L7 L8 L9  F7 F8 F9  R7 R8 R9  B7 B8 B9
//              D1 D2 D3
//              D4 D5 D6
//              D7 D8 D9
//
// A move is a face letter (U, R, F, D, L or B) for a clockwise quarter turn of that face as seen looking at it, the
// letter and 2 for a half turn, or the letter and ' for a counter-clockwise quarter turn: the half-turn metric, each
// counting as one move. The centres never move.

const FACES = 'URFDLB';

// Corners URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB and edges UR, UF, UL, UB, DR, DF, DL, DB, FR, FL, BL, BR, numbered so.
const [URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB] = [0, 1, 2, 3, 4, 5, 6, 7];
const [UR, UF, UL, UB, DR, DF, DL, DB, FR, FL, BL, BR] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];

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

/** The six face turns as cubie permutations and orientation changes (cubejs's Cube.moves, U R F D L B). */
const BASIC = Object.freeze([
  { cp: [UBR, URF, UFL, ULB, DFR, DLF, DBL, DRB], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UB, UR, UF, UL, DR, DF, DL, DB, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [DFR, UFL, ULB, URF, DRB, DLF, DBL, UBR], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [FR, UF, UL, UB, BR, DF, DL, DB, DR, FL, BL, UR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [UFL, DLF, ULB, UBR, URF, DFR, DBL, DRB], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [UR, FL, UL, UB, DR, FR, DL, DB, UF, DF, BL, BR], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [URF, UFL, ULB, UBR, DLF, DBL, DRB, DFR], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UR, UF, UL, UB, DF, DL, DB, DR, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, ULB, DBL, UBR, DFR, UFL, DLF, DRB], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [UR, UF, BL, UB, DR, DF, FL, DB, FR, UL, DL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, UFL, UBR, DRB, DFR, DLF, ULB, DBL], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [UR, UF, UL, BR, DR, DF, DL, BL, FR, FL, UB, DB], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
]);

/** A cube in cubie form: cp, co (8 corners), ep, eo (12 edges). */
class Cube {
  constructor(o) {
    this.cp = o ? o.cp.slice() : [0, 1, 2, 3, 4, 5, 6, 7];
    this.co = o ? o.co.slice() : [0, 0, 0, 0, 0, 0, 0, 0];
    this.ep = o ? o.ep.slice() : [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    this.eo = o ? o.eo.slice() : [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  }

  clone() {
    return new Cube(this);
  }

  /** This cube times `m` (a BASIC turn or any cube), restricted to the corners. */
  cornerMultiply(m) {
    const cp = new Array(8);
    const co = new Array(8);
    for (let to = 0; to < 8; to++) {
      const from = m.cp[to];
      cp[to] = this.cp[from];
      co[to] = (this.co[from] + m.co[to]) % 3;
    }
    this.cp = cp;
    this.co = co;
    return this;
  }

  /** This cube times `m`, restricted to the edges. */
  edgeMultiply(m) {
    const ep = new Array(12);
    const eo = new Array(12);
    for (let to = 0; to < 12; to++) {
      const from = m.ep[to];
      ep[to] = this.ep[from];
      eo[to] = (this.eo[from] + m.eo[to]) % 2;
    }
    this.ep = ep;
    this.eo = eo;
    return this;
  }

  /** Applies move number `m` (face x 3 + power: power 0 a quarter turn, 1 a half, 2 a counter-quarter). */
  turn(m) {
    const face = BASIC[(m / 3) | 0];
    for (let k = 0; k <= m % 3; k++) this.cornerMultiply(face).edgeMultiply(face);
    return this;
  }

  /** Applies a list of move numbers. */
  apply(moves) {
    for (const m of moves) this.turn(m);
    return this;
  }

  isSolved() {
    for (let i = 0; i < 8; i++) if (this.cp[i] !== i || this.co[i] !== 0) return false;
    for (let i = 0; i < 12; i++) if (this.ep[i] !== i || this.eo[i] !== 0) return false;
    return true;
  }

  /** The facelet string (the header). */
  toFacelets() {
    const out = new Array(54);
    for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
    for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + this.co[i]) % 3]] = CORNER_COLOR[this.cp[i]][n];
    for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + this.eo[i]) % 2]] = EDGE_COLOR[this.ep[i]][n];
    return out.join('');
  }

  /** The cube a facelet string names (the header), or null when it names none a cube can be in. */
  static fromFacelets(s) {
    if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
    for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
    const c = new Cube();
    const seenC = new Set();
    for (let i = 0; i < 8; i++) {
      let ori = 0;
      while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
      if (ori === 3) return null;
      const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
      const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
      const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
      if (j < 0 || seenC.has(j)) return null;
      seenC.add(j);
      c.cp[i] = j;
      c.co[i] = ori;
    }
    const seenE = new Set();
    for (let i = 0; i < 12; i++) {
      const a = s[EDGE_FACELET[i][0]];
      const b = s[EDGE_FACELET[i][1]];
      let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
      let o = 0;
      if (j < 0) {
        j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
        o = 1;
      }
      if (j < 0 || seenE.has(j)) return null;
      seenE.add(j);
      c.ep[i] = j;
      c.eo[i] = o;
    }
    if (c.toFacelets() !== s) return null;
    return c;
  }
}

/** The name of move number m: U, U2, U', R, ... */
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];


// Fast two-phase engine v2: baseline structure (closures inside solve(), so
// spent/stop/bestLen are fast locals), but with:
//  - dedicated SLICE move table (495x18) instead of FRtoBR[slice*432+m]/24
//  - inline dist checks with early exit (no dist1/dist2 closure calls, no Math.max)
//  - precomputed move bases per node (fb/tb/sb computed once)
//  - flat NEXT tables, flat PARITY_MOVE
//  - pruning tables built by dedicated inline BFS loops (no callback/alloc per state)
// Move tables stay Int32Array (as baseline) in v2; Uint16 is tested separately.
// API matches twophase2.mjs: initTables(), solve(cube,{maxLength,nodes,first}).

const Cnk = (n, k) => {
  if (n < k) return 0;
  if (k > n / 2) k = n - k;
  let s = 1;
  for (let i = n, j = 1; i !== n - k; i--, j++) { s *= i; s /= j; }
  return s;
};
const factorial = (n) => { let r = 1; for (let i = 2; i <= n; i++) r *= i; return r; };
const rotateLeft = (a, l, r) => { const t = a[l]; for (let i = l; i < r; i++) a[i] = a[i + 1]; a[r] = t; };
const rotateRight = (a, l, r) => { const t = a[r]; for (let i = r; i > l; i--) a[i] = a[i - 1]; a[l] = t; };

function permutationIndex(corners, start, end, fromEnd = false) {
  const maxOur = end - start;
  const maxB = factorial(maxOur + 1);
  const maxAll = corners ? 7 : 11;
  const name = corners ? 'cp' : 'ep';
  const our = new Array(maxOur + 1).fill(0);
  return {
    set(cube, index) {
      for (let i = 0; i <= maxOur; i++) our[i] = i + start;
      let b = index % maxB;
      let a = (index / maxB) | 0;
      const perm = cube[name];
      for (let i = 0; i <= maxAll; i++) perm[i] = -1;
      for (let j = 1; j <= maxOur; j++) {
        let k = b % (j + 1);
        b = (b / (j + 1)) | 0;
        while (k > 0) { rotateRight(our, 0, j); k--; }
      }
      let x = maxOur;
      if (fromEnd) {
        for (let j = 0; j <= maxAll; j++) {
          const c = Cnk(maxAll - j, x + 1);
          if (a - c >= 0) { perm[j] = our[maxOur - x]; a -= c; x--; }
        }
      } else {
        for (let j = maxAll; j >= 0; j--) {
          const c = Cnk(j, x + 1);
          if (a - c >= 0) { perm[j] = our[x]; a -= c; x--; }
        }
      }
      return cube;
    },
    get(cube) {
      const perm = cube[name];
      for (let i = 0; i <= maxOur; i++) our[i] = -1;
      let a = 0, b = 0, x = 0;
      if (fromEnd) {
        for (let j = maxAll; j >= 0; j--) {
          if (start <= perm[j] && perm[j] <= end) { a += Cnk(maxAll - j, x + 1); our[maxOur - x] = perm[j]; x++; }
        }
      } else {
        for (let j = 0; j <= maxAll; j++) {
          if (start <= perm[j] && perm[j] <= end) { a += Cnk(j, x + 1); our[x] = perm[j]; x++; }
        }
      }
      for (let j = maxOur; j >= 0; j--) {
        let k = 0;
        while (our[j] !== start + j) { rotateLeft(our, 0, j); k++; }
        b = (j + 1) * b + k;
      }
      return a * maxB + b;
    },
  };
}

const COORD = {
  twist: {
    set(cube, twist) {
      let parity = 0;
      for (let i = 6; i >= 0; i--) { const ori = twist % 3; twist = (twist / 3) | 0; cube.co[i] = ori; parity += ori; }
      cube.co[7] = (3 - (parity % 3)) % 3;
      return cube;
    },
    get(cube) { let v = 0; for (let i = 0; i <= 6; i++) v = 3 * v + cube.co[i]; return v; },
  },
  flip: {
    set(cube, flip) {
      let parity = 0;
      for (let i = 10; i >= 0; i--) { const ori = flip % 2; flip = (flip / 2) | 0; cube.eo[i] = ori; parity += ori; }
      cube.eo[11] = (2 - (parity % 2)) % 2;
      return cube;
    },
    get(cube) { let v = 0; for (let i = 0; i <= 10; i++) v = 2 * v + cube.eo[i]; return v; },
  },
  URFtoDLF: permutationIndex(true, 0, 5),
  URtoUL: permutationIndex(false, 0, 2),
  UBtoDF: permutationIndex(false, 3, 5),
  URtoDF: permutationIndex(false, 0, 5),
  FRtoBR: permutationIndex(false, 8, 11, true),
};
const cornerParity = (cube) => {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cube.cp[j] > cube.cp[i]) s++;
  return s % 2;
};

const N_TWIST = 2187, N_FLIP = 2048, N_FRtoBR = 11880, N_SLICE1 = 495, N_SLICE2 = 24;
const N_URFtoDLF = 20160, N_URtoDF = 20160, N_URtoUL = 1320, N_UBtoDF = 1320;
const PARITY_MOVE = new Uint8Array([
  1,0,1,1,0,1,1,0,1,1,0,1,1,0,1,1,0,1,
  0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,
]);
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;
const FACE_OF_MOVE = new Uint8Array(18);
for (let m = 0; m < 18; m++) FACE_OF_MOVE[m] = (m / 3) | 0;

const NEXT1_FLAT = new Int8Array(7 * 18);
const NEXT1_OFF = new Int8Array(7);
const NEXT1_LEN = new Int8Array(7);
const NEXT2_FLAT = new Int8Array(7 * 10);
const NEXT2_OFF = new Int8Array(7);
const NEXT2_LEN = new Int8Array(7);
{
  for (let last = 0; last < 7; last++) {
    let o1 = last * 18, n1 = 0, o2 = last * 10, n2 = 0;
    for (let face = 0; face < 6; face++) {
      if (last === 6 || (face !== last && face !== last - 3)) {
        for (let p = 0; p < 3; p++) NEXT1_FLAT[o1 + n1++] = face * 3 + p;
      }
    }
    for (const m of MOVES2) {
      if (last === 6 || (((m / 3) | 0) !== last && ((m / 3) | 0) !== last - 3)) NEXT2_FLAT[o2 + n2++] = m;
    }
    NEXT1_OFF[last] = o1; NEXT1_LEN[last] = n1;
    NEXT2_OFF[last] = o2; NEXT2_LEN[last] = n2;
  }
}

const T = {};
let READY = false;

// moveTable with in-place cubie multiplies (no per-move array allocation):
// the same BASIC permutations, applied into scratch arrays and copied back,
// so the tables are bit-identical to the allocating version (verified: all
// 9,767,812 entries across the 17 tables match, work/engine/tablecheck.log).
function moveTable(corners, coord, size) {
  const table = new Int32Array(size * 18);
  const cube = new Cube();
  const cp = cube.cp, co = cube.co, ep = cube.ep, eo = cube.eo;
  const tcp = new Array(8), tco = new Array(8), tep = new Array(12), teo = new Array(12);
  const cornerMul = (m) => {
    for (let to = 0; to < 8; to++) { const from = m.cp[to]; tcp[to] = cp[from]; tco[to] = (co[from] + m.co[to]) % 3; }
    for (let i = 0; i < 8; i++) { cp[i] = tcp[i]; co[i] = tco[i]; }
  };
  const edgeMul = (m) => {
    for (let to = 0; to < 12; to++) { const from = m.ep[to]; tep[to] = ep[from]; teo[to] = (eo[from] + m.eo[to]) % 2; }
    for (let i = 0; i < 12; i++) { ep[i] = tep[i]; eo[i] = teo[i]; }
  };
  const apply = corners ? cornerMul : edgeMul;
  for (let i = 0; i < size; i++) {
    COORD[coord].set(cube, i);
    for (let j = 0; j < 6; j++) {
      for (let k = 0; k < 3; k++) {
        apply(BASIC[j]);
        table[i * 18 + j * 3 + k] = COORD[coord].get(cube);
      }
      apply(BASIC[j]);
    }
  }
  return table;
}

function initTables() {
  if (READY) return;
  T.twist = moveTable(true, 'twist', N_TWIST);
  T.flip = moveTable(false, 'flip', N_FLIP);
  T.FRtoBR = moveTable(false, 'FRtoBR', N_FRtoBR);
  T.URFtoDLF = moveTable(true, 'URFtoDLF', N_URFtoDLF);
  T.URtoDF = moveTable(false, 'URtoDF', N_URtoDF);
  T.URtoUL = moveTable(false, 'URtoUL', N_URtoUL);
  T.UBtoDF = moveTable(false, 'UBtoDF', N_UBtoDF);
  T.slice = new Int32Array(N_SLICE1 * 18);
  for (let s = 0; s < N_SLICE1; s++) {
    const base = s * 24 * 18;
    for (let m = 0; m < 18; m++) T.slice[s * 18 + m] = (T.FRtoBR[base + m] / 24) | 0;
  }
  T.merge = new Int32Array(336 * 336);
  const a = new Cube(), b = new Cube();
  for (let x = 0; x < 336; x++) {
    for (let y = 0; y < 336; y++) {
      COORD.URtoUL.set(a, x);
      COORD.UBtoDF.set(b, y);
      let v = 0;
      for (let i = 0; i < 8; i++) {
        if (a.ep[i] !== -1) {
          if (b.ep[i] !== -1) { v = -1; break; }
          b.ep[i] = a.ep[i];
        }
      }
      T.merge[x * 336 + y] = v === -1 ? -1 : COORD.URtoDF.get(b);
    }
  }
  const tw = T.twist, fl = T.flip, sl = T.slice, fr = T.FRtoBR, urf = T.URFtoDLF, urd = T.URtoDF;
  // sliceTwist: state = twist*512 + slice (stride 512 so the index is a
  // shift, not a multiply; 495 valid slots per row, the rest unused).
  {
    const size = 512 * N_TWIST;
    const table = new Uint8Array(size).fill(255);
    table[0] = 0;
    const q = new Int32Array(size);
    let head = 0, tail = 0;
    q[tail++] = 0;
    while (head < tail) {
      const i = q[head++];
      const d = table[i] + 1;
      const slice = i % 512, twist = (i / 512) | 0;
      const tb = twist * 18, sb = slice * 18;
      for (let m = 0; m < 18; m++) {
        const j = tw[tb + m] * 512 + sl[sb + m];
        if (table[j] === 255) { table[j] = d; q[tail++] = j; }
      }
    }
    T.sliceTwist = table;
  }
  // sliceFlip: state = flip*512 + slice (stride 512, shift index).
  {
    const size = 512 * N_FLIP;
    const table = new Uint8Array(size).fill(255);
    table[0] = 0;
    const q = new Int32Array(size);
    let head = 0, tail = 0;
    q[tail++] = 0;
    while (head < tail) {
      const i = q[head++];
      const d = table[i] + 1;
      const slice = i % 512, flip = (i / 512) | 0;
      const fb = flip * 18, sb = slice * 18;
      for (let m = 0; m < 18; m++) {
        const j = fl[fb + m] * 512 + sl[sb + m];
        if (table[j] === 255) { table[j] = d; q[tail++] = j; }
      }
    }
    T.sliceFlip = table;
  }
  // parity tables: state = (coord*24 + s2)*2 + parity ; moves = MOVES2
  for (const [key, cm] of [['sliceURFtoDLFParity', urf], ['sliceURtoDFParity', urd]]) {
    const nCoord = 20160;
    const size = 24 * nCoord * 2;
    const table = new Uint8Array(size).fill(255);
    table[0] = 0;
    const q = new Int32Array(size);
    let head = 0, tail = 0;
    q[tail++] = 0;
    while (head < tail) {
      const i = q[head++];
      const d = table[i] + 1;
      const parity = i & 1;
      const tmp = i >> 1;
      const s2 = tmp % 24;
      const c = (tmp / 24) | 0;
      const cb = c * 18, sb = s2 * 18, pb = parity * 18;
      for (let k = 0; k < 10; k++) {
        const m = MOVES2[k];
        const j = ((cm[cb + m] * 24 + fr[sb + m]) << 1) + PARITY_MOVE[pb + m];
        if (table[j] === 255) { table[j] = d; q[tail++] = j; }
      }
    }
    T[key] = table;
  }
  // Extra phase-1 pruning table: (twist,flip) distance to (0,0) — valid because
  // G1 <=> twist=0 AND flip=0. Build ~1.3 s; cuts phase-1 enumeration ~2.65x
  // (measured i004 view0: d1=12 13.3M->5.0M nodes, d1=13 192.8M->72.9M, same leaves).
  // NOTE: (URFtoDLF,slice) / (URtoDF,slice) tables were tried and REJECTED:
  // their 0 is the solved state, not G1 (G1 does not confine those coordinates),
  // so single- or multi-target versions prune genuine G1 states (leaf counts
  // 196->33 at d1=11, 4192->741 at d1=12 on i004 view0). Do not re-add them.
  {
    const size = N_TWIST * N_FLIP;
    const table = new Uint8Array(size).fill(255);
    table[0] = 0;
    const q = new Int32Array(size);
    let head = 0, tail = 0;
    q[tail++] = 0;
    while (head < tail) {
      const i = q[head++];
      const d = table[i] + 1;
      const twist = (i / N_FLIP) | 0, flip = i % N_FLIP;
      const tb = twist * 18, fb = flip * 18;
      for (let m = 0; m < 18; m++) {
        const j = tw[tb + m] * N_FLIP + fl[fb + m];
        if (table[j] === 255) { table[j] = d; q[tail++] = j; }
      }
    }
    T.twistFlip = table;
  }

  // Row table (engine speed, 2026-12-01): per (flip,slice) the 18 sliceFlip
  // distances, so the phase-1 hot loop reads one L1 byte per child instead
  // of 2 move-table lookups + a 1MB random table lookup, and computes
  // flip'/slice' lazily only for the ~32% of children surviving the check.
  // Build ~0.2 s, 18.2M bytes. The enumeration is unchanged: the row is
  // exactly sliceFlip[(flip'[m]<<9)+slice'[m]] for every (flip,slice,m).
  {
    const size = N_FLIP * N_SLICE1 * 18;
    const table = new Uint8Array(size);
    const fl = T.flip, sl = T.slice, sf = T.sliceFlip;
    for (let flip = 0; flip < N_FLIP; flip++) {
      const fb = flip * 18;
      for (let slice = 0; slice < N_SLICE1; slice++) {
        const sb = slice * 18;
        const base = (flip * N_SLICE1 + slice) * 18;
        for (let m = 0; m < 18; m++) table[base + m] = sf[(fl[fb + m] << 9) + sl[sb + m]];
      }
    }
    T.sfRow = table;
  }
  READY = true;
}

function solve(cube, { maxLength = 22, nodes = Infinity, first = false, stopAtLen = Infinity, resume = null } = {}) {
  initTables();
  const sliceFlip = T.sliceFlip, sliceTwist = T.sliceTwist, twistFlip = T.twistFlip;
  const sliceURF = T.sliceURFtoDLFParity, sliceURD = T.sliceURtoDFParity;
  const twistM = T.twist, flipM = T.flip, sliceM = T.slice, frM = T.FRtoBR;
  const sfRow = T.sfRow;
  const urfM = T.URFtoDLF, urdM = T.URtoDF, urulM = T.URtoUL, ubdfM = T.UBtoDF, mergeM = T.merge;
  const flip0 = COORD.flip.get(cube);
  const twist0 = COORD.twist.get(cube);
  const frtobr0 = COORD.FRtoBR.get(cube);
  const slice0 = (frtobr0 / 24) | 0;
  const parity0 = cornerParity(cube);
  const urftodlf0 = COORD.URFtoDLF.get(cube);
  const urtoul0 = COORD.URtoUL.get(cube);
  const ubtodf0 = COORD.UBtoDF.get(cube);

  const path = new Int8Array(64);
  // Resume: continue a previous search on this same view from the d1 level it
  // stopped at, with its best solution as the starting best. Levels below the
  // resume level were fully enumerated by the previous run, so skipping them
  // re-spends nothing and finds the same improvements (the d1 enumeration from
  // the resume level onward is identical: same root state, same bestLen on
  // entry). Only a run stopped by its node budget can be resumed.
  let best = resume && resume.best ? resume.best.slice() : null;
  let bestLen = resume ? resume.bestLen : maxLength + 1;
  let spent = 0;
  let stop = false;
  let hitStopAt = false;
  let stopD1 = -1;

  function phase2(depth, togo, urtodf, urftodlf, s2, parity, last) {
    if (++spent > nodes) { stop = true; return false; }
    if (togo === 0) {
      return sliceURD[((urtodf * 24 + s2) << 1) + parity] === 0 &&
             sliceURF[((urftodlf * 24 + s2) << 1) + parity] === 0;
    }
    if (sliceURD[((urtodf * 24 + s2) << 1) + parity] > togo) return false;
    if (sliceURF[((urftodlf * 24 + s2) << 1) + parity] > togo) return false;
    const off = NEXT2_OFF[last], len = NEXT2_LEN[last];
    const ub = urtodf * 18, fb = urftodlf * 18, sb = s2 * 18, pb = parity * 18;
    for (let k = 0; k < len; k++) {
      const m = NEXT2_FLAT[off + k];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1, urdM[ub + m], urfM[fb + m], frM[sb + m], PARITY_MOVE[pb + m], FACE_OF_MOVE[m])) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1) {
    let urftodlf = urftodlf0, frtobr = frtobr0, parity = parity0;
    let urtoul = urtoul0, ubtodf = ubtodf0;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      urftodlf = urfM[urftodlf * 18 + m];
      frtobr = frM[frtobr * 18 + m];
      parity = PARITY_MOVE[parity * 18 + m];
      urtoul = urulM[urtoul * 18 + m];
      ubtodf = ubdfM[ubtodf * 18 + m];
    }
    const urtodf = mergeM[urtoul * 336 + ubtodf];
    const last = d1 === 0 ? 6 : FACE_OF_MOVE[path[d1 - 1]];
    const s2 = frtobr; // after a phase-1 prefix frtobr < 24
    const a = sliceURD[((urtodf * 24 + s2) << 1) + parity];
    const b = sliceURF[((urftodlf * 24 + s2) << 1) + parity];
    const d2min = a > b ? a : b;
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, urtodf, urftodlf, s2, parity, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        if (first) stop = true;
        if (stopAtLen < Infinity && bestLen <= stopAtLen) { stop = true; hitStopAt = true; }
        return;
      }
      if (stop) return;
    }
  }

  // phase1: checked entry (used only for the d1-loop top call). The child
  // loop below inlines the child's entry checks, so ~92% of children (pruned
  // or leaves) never pay a function call; twist' is computed lazily, only
  // after the sliceFlip check passes (it prunes ~68%). Node counting
  // (spent++ per node, DFS order) and pruning order are unchanged, so the
  // enumeration, node counts and solutions are identical to fast5.
  function phase1(depth, togo, flip, twist, slice, last) {
    if (++spent > nodes) { stop = true; return; }
    if (togo === 0) {
      if (sliceFlip[(flip << 9) + slice] === 0 && sliceTwist[(twist << 9) + slice] === 0 &&
          (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (sliceFlip[(flip << 9) + slice] > togo) return;
    if (sliceTwist[(twist << 9) + slice] > togo) return;
    if (twistFlip[twist * 2048 + flip] > togo) return;
    phase1loop(depth, togo, flip, twist, slice, last);
  }

  // Unchecked loop: caller guarantees all three pruning checks pass.
  function phase1loop(depth, togo, flip, twist, slice, last) {
    const off = NEXT1_OFF[last], len = NEXT1_LEN[last];
    const fb = flip * 18, tb = twist * 18, sb = slice * 18;
    const sfb = (flip * 495 + slice) * 18;
    const nt = togo - 1;
    for (let k = 0; k < len; k++) {
      const m = NEXT1_FLAT[off + k];
      if (++spent > nodes) { stop = true; return; }
      if (nt === 0) {
        const f2 = flipM[fb + m], s2 = sliceM[sb + m];
        if (sfRow[sfb + m] === 0 && sliceTwist[(twistM[tb + m] << 9) + s2] === 0 &&
            !IN_MOVES2[m]) { path[depth] = m; startPhase2(depth + 1); }
        if (stop) return;
        continue;
      }
      if (sfRow[sfb + m] > nt) continue;
      const f2 = flipM[fb + m], s2 = sliceM[sb + m];
      const t2 = twistM[tb + m];
      if (sliceTwist[(t2 << 9) + s2] > nt) continue;
      if (twistFlip[t2 * 2048 + f2] > nt) continue;
      path[depth] = m;
      phase1loop(depth + 1, nt, f2, t2, s2, FACE_OF_MOVE[m]);
      if (stop) return;
    }
  }

  const startD1 = (resume && resume.d1 >= 0) ? resume.d1 : 0;
  for (let d1 = startD1; d1 < bestLen && !stop; d1++) {
    phase1(0, d1, flip0, twist0, slice0, 6);
    if (stop) { stopD1 = d1; break; }
  }
  const reason = stop ? (hitStopAt ? 'stopAt' : 'budget') : 'done';
  return { moves: best, nodes: Math.min(spent, nodes), bestLen, stopD1, reason };
}
{ COORD };

// Whole-cube rotations via 3D facelet coordinates (verified against cube.mjs CORNER_FACELET).
// facelet index -> [x,y,z] position and [nx,ny,nz] outward normal
const POS = [], NRM = [];
{
  // U: y=+1, rows top->bottom z=-1..+1, cols left->right x=-1..+1
  for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) { POS.push([-1 + c, 1, -1 + r]); NRM.push([0, 1, 0]); }
  // R: x=+1, rows y=+1..-1, cols z=+1..-1
  for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) { POS.push([1, 1 - r, 1 - c]); NRM.push([1, 0, 0]); }
  // F: z=+1, rows y=+1..-1, cols x=-1..+1
  for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) { POS.push([-1 + c, 1 - r, 1]); NRM.push([0, 0, 1]); }
  // D: y=-1, rows z=+1..-1, cols x=-1..+1
  for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) { POS.push([-1 + c, -1, 1 - r]); NRM.push([0, -1, 0]); }
  // L: x=-1, rows y=+1..-1, cols z=-1..+1
  for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) { POS.push([-1, 1 - r, -1 + c]); NRM.push([-1, 0, 0]); }
  // B: z=-1, rows y=+1..-1, cols x=+1..-1
  for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) { POS.push([1 - c, 1 - r, -1]); NRM.push([0, 0, -1]); }
}
const key = (p, n) => p.join(',') + '|' + n.join(',');
const IDX = new Map();
for (let i = 0; i < 54; i++) IDX.set(key(POS[i], NRM[i]), i);
const FACE_NORMAL = [[0,1,0],[1,0,0],[0,0,1],[0,-1,0],[-1,0,0],[0,0,-1]];
const FACE_OF_NORMAL = new Map(FACE_NORMAL.map((n, i) => [n.join(','), i]));

const applyMat = (m, v) => [m[0][0]*v[0]+m[0][1]*v[1]+m[0][2]*v[2], m[1][0]*v[0]+m[1][1]*v[1]+m[1][2]*v[2], m[2][0]*v[0]+m[2][1]*v[1]+m[2][2]*v[2]];
const mulMat = (a, b) => a.map((row, i) => [0,1,2].map((j) => row[0]*b[0][j]+row[1]*b[1][j]+row[2]*b[2][j]));
const matKey = (m) => m.flat().join(',');
const RX = [[1,0,0],[0,0,-1],[0,1,0]];   // +90 about x: U->F
const RY = [[0,0,1],[0,1,0],[-1,0,0]];   // +90 about y: F->R
const I3 = [[1,0,0],[0,1,0],[0,0,1]];

// Build one rotation record from a 3x3 matrix M (maps old pos/normal to new).
function buildRotation(M) {
  const Minv = [[M[0][0],M[1][0],M[2][0]],[M[0][1],M[1][1],M[2][1]],[M[0][2],M[1][2],M[2][2]]]; // transpose (orthogonal)
  const dst = new Array(54); // facelet i moves to position dst[i]
  for (let i = 0; i < 54; i++) {
    dst[i] = IDX.get(key(applyMat(M, POS[i]), applyMat(M, NRM[i])));
  }
  // facePerm[oldFace] = newFace (letter relabel for the rotated string)
  const facePerm = new Array(6);
  for (let f = 0; f < 6; f++) facePerm[f] = FACE_OF_NORMAL.get(applyMat(M, FACE_NORMAL[f]).join(','));
  // moveFace[newFace] = oldFace (translate a move back: rotated-frame face -> original face)
  const moveFace = new Array(6);
  for (let f = 0; f < 6; f++) moveFace[f] = FACE_OF_NORMAL.get(applyMat(Minv, FACE_NORMAL[f]).join(','));
  return { dst, facePerm, moveFace };
}

// All 24 rotations via BFS over generators.
function allRotations() {
  const seen = new Map();
  const queue = [I3];
  seen.set(matKey(I3), buildRotation(I3));
  while (queue.length) {
    const m = queue.shift();
    for (const g of [RX, RY]) {
      const nm = mulMat(g, m);
      const k = matKey(nm);
      if (!seen.has(k)) { seen.set(k, buildRotation(nm)); queue.push(nm); }
    }
  }
  return [...seen.values()];
}

// Rotate a facelet string by rotation R: returns the relabeled string valid for fromFacelets.
function rotateString(s, R) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[R.dst[i]] = FACES[R.facePerm[FACES.indexOf(s[i])]];
  return out.join('');
}
// Translate a move number (face*3+power) from rotated frame back to original frame.
function unrotateMove(m, R) {
  return R.moveFace[(m / 3) | 0] * 3 + (m % 3);
}




// ---------------------------------------------------------------- solver
// fastH (round 5 merge, 2026-12-01): fastH-nodes (822,408 at 522,110,965
// nodes) + the B-count starvation guard (one line) + Phase F, the EO -> G1
// -> solved 3-phase search for cubes still >= 19 after D-late.
// Score 828,887, moves [16,17,16,15,17,16,16,18,18,17], 536,470,636 nodes
// on the practice set (pre-F total exactly fastH-nodes' 522,110,965;
// Phase F spends 14,359,671, finding i009's verified 18 on view I5).
// Engine (Cube model, two-phase core, move/pruning tables, solve()) is
// fastG verbatim — see work/merge2-RESULT.md for its provenance. Base
// orchestration details: work/round5-nodes/nodes5-RESULT.md. Phase F design,
// budgeting, tie-break measurements and worst-case wall maths:
// work/round5-merge/merge5-RESULT.md.
//
// What Phase F is (full proof in work/round5-diag/diag-RESULT.md): the only
// genuinely different decomposition in the orientation/slice family.
// Part 1 proved no d1 <= 13 prefix beats 19 on ANY view of i009, so a
// beating solution needs a G1-hitting prefix of length >= 14; the (7,7)
// EO -> G1 -> solved split finds TWO verified 18-move solutions for i009
// (views I2/I5, differing only by swapping adjacent commuting B'/F2),
// independently re-verified by the merge agent with two fresh code paths
// (work/round5-merge/verify18-merge.mjs). Phase F runs splits
// (4,10) -> (5,9) -> (6,8) -> (7,7) per view, views in descending
// EO-state-count (depth 6) order, gated on cubes still >= 19 after D-late,
// under a 30M-node cap, stopping at the first verified improvement.
// Per-split node counts reproduce the diagnostic logs exactly
// (I5: 1,367,850 / 2,583,155 / 4,329,077 / 5,840,387).
//
// Honest caveats, read before submitting (in addition to fastH-nodes'):
//  - The Phase F view tie-break direction (N before I, view descending,
//    the same convention as the Phase D tie-break) is load-bearing at the
//    30M cap: measured, the ascending direction spends the full 30M cap
//    without finding the 18 (it grinds through I1's 27.2M first and is cut
//    off mid-split on I2), while descending finds it at 14.4M. Among
//    symmetry-tied views the direction is arbitrary — there is no
//    mechanistic reason I5 precedes I1 — so on final cubes it is a coin
//    flip; the cap bounds the damage (a wrong direction wastes at most
//    30M nodes and scores the fastH-nodes 822,408, it cannot time out).
//  - The 30M Phase F cap is sized from the wall, not from practice:
//    Phase F code runs at ~4.6-5.5M nodes/s (measured), ~4x slower than
//    the two-phase engine, so its nodes cost more wall time. Triple-worst
//    projection (541M engine cap at 13.35M n/s + full 30M Phase F at a
//    derated ~2.5-3.6M n/s + phase-C overshoot) is ~50-55 s — under the
//    60 s wall. Practice total projects to ~44 s in the slowest window.
//  - The B-count guard (aBest <= 20) is fitted (constant set by i007's
//    aBest) and weakly supported (1 vs 2 held-out misfires); it evaluates
//    identically to the unguarded rule on all 10 practice cubes, so the
//    practice node count is unchanged by construction (verified: pre-F
//    total is exactly 522,110,965).
//  - No decision is keyed on cube index, position, or ID; every steering
//    decision comes from that cube's own measured lengths or EO counts.
//    Cube index appears only as a final deterministic tie-break for cubes
//    tied on every measured datum. No clock/random reads; all budgets are
//    node counts.
//
// fastH-nodes (round 5, 2026-12-01): fastG orchestration with the node budget
// cut from 740,110,965 to 522,110,965 at the same score 822,408
// (moves [16,17,16,15,17,16,16,18,19,17] on the practice set). Changes vs
// fastG, all measured with the harness in work/round5-nodes/run5.ts
// (variant v6f/v6g; the harness reproduces fastG's 740,110,965 exactly):
//
//  1. Phase C before Phase B (was B -> E -> C). C's gain on the second view
//     (i002 19 -> 17) then skips B via the existing >= 18 gate: -50M.
//     C is gated on the second view's Phase A length >= 20 (LEAN's gate:
//     a second view already showing <= 19 at 1M has shown its hand; on
//     practice the two <= 19 second views gain nothing). Without the gate
//     this step would cost +32M (two futile C runs); the no-gate variant
//     measures 620M (work/round5-nodes, v11).
//  2. Phase E gate keys on the BEST VIEW's own length, not the global best:
//     E runs when bestViewLen >= 20 AND global best >= 19. In B -> E -> C
//     order this is exactly fastG's `best >= 20` (the two lengths coincide
//     then). In C-first order it is load-bearing: C on i007's second view
//     finds 19, which must NOT cancel E on the best view (still 20, hiding
//     the 16 at 88.3M). The naive C-first order scores only 804,593
//     (i007 19) because E never runs (v1); this gate restores 822,408.
//  3. Phase D view order: worst-first by Phase A length as before, but ties
//     break N before I, view DESCENDING (was view ascending). Among
//     equal-length views the order is arbitrary; this direction reaches
//     i008's gaining view I5 4th instead of 7th (136M instead of 238M)
//     while i004's N5 (strictly worst at 22) still runs first: -102M.
//     The I-before-N direction measures the same total on practice.
//  4. Phase D-early: after Phase A, before B/C/E, the worst-first cube
//     (LEAN's order: best desc, Phase A best desc, second length desc)
//     runs its single worst D view (34M max). If it gains, B/C/E are
//     skipped for that cube via the existing gates. On practice that is
//     i004's N5 (15 at 18.1M), saving its 50M B + 16M C: -48M net.
//     Exactly one cube is funded (whole-cube gate: running total +
//     10 x 34M <= 470M); the view is excluded from the later D phase.
//  5. Global D cap 768M -> 541M (mid-band: the gaining D views need the
//     total to reach 522.1M; the next non-gaining view would take it to
//     556.1M, so any cap in [522.1M, 556.1M] spends the same on practice;
//     same methodology as fastG's 768M). The cap is what banks the
//     savings: without it the freed budget flows to i009's futile D views.
//
// Per-phase practice accounting (harness, exact): A 105.0M, D-early 18.1M,
// C 48.0M, B 127.8M, E 87.2M, D-late 136.0M; total 522,110,965.
// At the slowest engine rate ever measured here (13.35M n/s) that projects
// to ~39 s; pinned verification runs are in work/round5-nodes/.
//
// Thin rules, stated plainly (same honesty as fastG): the C gate's constant
// (20) and the D tie-break direction are chosen from practice data — among
// equal-length views the order is a coin flip on unseen cubes, and the cap
// bands are set from practice totals. The B-count rule (fastG) is unchanged
// and still rests on thin evidence (7 B-runs, Fisher p ~= 0.048); the 5M
// confirmation runs are kept. No decision is keyed on cube index, position,
// or ID; every steering decision comes from that cube's own measured
// lengths (Phase A best/second-best lengths and every view's Phase A
// length, the count of Phase A views tied at the best length, post-C/B
// lengths) or from a fixed rule identical for every cube. Cube index
// appears only as a final deterministic tie-break for cubes tied on every
// measured datum. No clock/random reads; all budgets are node counts.

const NODES_PHASE_A = 1000000;
const NODES_PHASE_C = 16000000;
const NODES_PHASE_E = 100000000;
const NODES_PHASE_D = 34000000;
const NODE_CAP_TOTAL = 541000000;
const NODE_CAP_EARLY = 470000000;
const NODE_CAP_F = 30000000;
const F_ORDER_D1 = 6;
const F_SPLITS = [[4, 10], [5, 9], [6, 8], [7, 7]];
const D_EARLY_MAX_VIEWS = 1;
const C_GATE_SECONDLEN = 20;
const GATE_LEN_B = 18;
const GATE_LEN_C = 19;
const GATE_LEN_D = 19;
const STOP_AT_LEN = 16;

const ALL_ROTS = allRotations();
const VIEWS = [];
for (let f = 0; f < 6; f++) {
  const R = ALL_ROTS.find((r) => r.facePerm[f] === 0);
  if (R) VIEWS.push(R);
}

function invertCube(c) {
  const inv = new Cube();
  const pinv = (arr) => {
    const out = new Array(arr.length);
    for (let i = 0; i < arr.length; i++) out[arr[i]] = i;
    return out;
  };
  const cpi = pinv(c.cp);
  const epi = pinv(c.ep);
  for (let j = 0; j < 8; j++) {
    inv.cp[j] = cpi[j];
    inv.co[j] = (3 - c.co[cpi[j]]) % 3;
  }
  for (let j = 0; j < 12; j++) {
    inv.ep[j] = epi[j];
    inv.eo[j] = (2 - c.eo[epi[j]]) % 2;
  }
  return inv;
}

function invertMoves(moves) {
  return moves.slice().reverse().map((m) => ((m / 3) | 0) * 3 + (m % 3 === 0 ? 2 : m % 3 === 2 ? 0 : 1));
}

function simplify(moves) {
  const out = [];
  for (const m of moves) {
    const f = (m / 3) | 0;
    const p = m % 3;
    if (out.length && ((out[out.length - 1] / 3) | 0) === f) {
      const q = out[out.length - 1] % 3;
      const tot = (p + 1 + (q + 1)) % 4;
      out.pop();
      if (tot === 1) out.push(f * 3 + 0);
      else if (tot === 2) out.push(f * 3 + 1);
      else if (tot === 3) out.push(f * 3 + 2);
    } else {
      out.push(m);
    }
  }
  return out;
}

/** One search in one view, translated back to the original frame (or, for the
 *  inverse cube, inverted back). Returns { sol, nodes } (sol null if none). */
function searchView(cube, tag, v, nodes, stopAtLen, resumeMap) {
  const s = cube.toFacelets();
  const R = VIEWS[v];
  const rc = Cube.fromFacelets(rotateString(s, R));
  const prev = resumeMap ? resumeMap.get(tag + v) : null;
  const res = (prev && prev.reason === 'budget' && prev.best && prev.d1 >= 0) ? prev : null;
  const { moves, nodes: spent, bestLen, stopD1, reason } = solve(rc, { maxLength: 22, nodes, first: false, stopAtLen, resume: res });
  if (resumeMap) resumeMap.set(tag + v, { d1: stopD1, best: moves, bestLen, reason });
  if (!moves) return { sol: null, nodes: spent };
  const back = simplify(moves.map((m) => unrotateMove(m, R)));
  return { sol: tag === 'I' ? simplify(invertMoves(back)) : back, nodes: spent };
}

// Opposite-view pairs (same rotation axis, opposite face up): the two views of
// a pair share one two-phase floor, so their 1M lengths tie or differ by at most
// ~1-3 on practice (60 pairs: 45 exact ties). OPP[v] is v's pair-mate.
const OPP = [3, 4, 5, 0, 1, 2];
const tagRank = (t) => (t === 'N' ? 0 : 1);

/** Phase D view order: worst-first by Phase A length; ties break N before I,
 *  view descending (see header rule 3). */
function dViewCmp(a, b) {
  if (b.aLen !== a.aLen) return b.aLen - a.aLen;
  return (tagRank(a.tag) - tagRank(b.tag)) || (b.v - a.v);
}

// Phase A for one cube (two-stage 'mate', unchanged from fastG): stage 1 runs
// one orientation per axis (v 0-2 of each of N/I: 6 views); if the best length
// is already <= 17, only the best view's opposite-axis pair-mate runs;
// otherwise the other six views run too. Returns the state later phases need.
function solveCubePhaseA(cube, total) {
  const resumeMap = new Map();
  let best = null;
  let bestTag = 'N';
  let bestView = 0;
  let secondTag = 'N';
  let secondView = 0;
  let secondLen = Infinity;
  const aLens = {};
  const inv = invertCube(cube);
  const baseOf = (tag) => (tag === 'I' ? inv : cube);
  const runA = (tag, v) => {
    const { sol, nodes } = searchView(baseOf(tag), tag, v, NODES_PHASE_A, Infinity, resumeMap);
    total.nodes += nodes;
    aLens[tag + v] = sol ? sol.length : Infinity;
    if (sol) {
      if (!best || sol.length < best.length) {
        if (best) {
          secondTag = bestTag;
          secondView = bestView;
          secondLen = best.length;
        }
        best = sol;
        bestTag = tag;
        bestView = v;
      } else if (sol.length < secondLen) {
        secondTag = tag;
        secondView = v;
        secondLen = sol.length;
      }
    }
  };
  for (const tag of ['N', 'I']) for (let v = 0; v < 3; v++) runA(tag, v);
  if (!best || best.length >= 18) {
    for (const tag of ['N', 'I']) for (let v = 3; v < 6; v++) runA(tag, v);
  } else {
    runA(bestTag, OPP[bestView]);
  }
  const aBest = best ? best.length : Infinity;
  // Phase B budget by landscape flatness: cntBest counts the Phase A views tied
  // at the best length. When >= 5 views tie, no view is distinctive — the best
  // length is the cube's shared two-phase floor, already reached at 1M, and a
  // deeper run on the best view finds nothing (practice: the two cubes with
  // cntBest >= 5, i007/i008, gain nothing from a 50M Phase B; the five cubes
  // with cntBest <= 4 all improve in Phase B). Such cubes get a 5M confirmation
  // run instead of 50M: it still catches any quick gain, and for a cube whose
  // best is 20 the Phase E run (which re-searches the best view to 100M) still
  // runs afterwards, so a missed deep gain there is recovered by Phase E.
  const cntBest = best ? Object.values(aLens).filter((l) => l === aBest).length : 0;
  return { cube, inv, resumeMap, best, bestTag, bestView, secondTag, secondView, secondLen, aBest, aLens, cntBest, bestViewLen: aBest, dSearched: new Set() };
}

/** The ten Phase D views of a state (all except best and second-best, and
 *  except any view Phase D-early already searched), worst-first. */
function dViewsOf(st) {
  const out = [];
  for (const [tag, base] of [['N', st.cube], ['I', st.inv]]) {
    for (let v = 0; v < 6; v++) {
      if (tag === st.bestTag && v === st.bestView) continue;
      if (tag === st.secondTag && v === st.secondView) continue;
      if (st.dSearched.has(tag + v)) continue;
      out.push({ tag, base, v, aLen: st.aLens[tag + v] });
    }
  }
  out.sort(dViewCmp);
  return out;
}

/** One Phase D view search. Records the view as searched; returns true on a
 *  gain (the state's best is updated). */
function runDView(st, dv, total) {
  const { sol, nodes } = searchView(dv.base, dv.tag, dv.v, NODES_PHASE_D, STOP_AT_LEN, st.resumeMap);
  total.nodes += nodes;
  st.dSearched.add(dv.tag + dv.v);
  if (sol && sol.length < st.best.length) {
    st.best = sol;
    return true;
  }
  return false;
}

// Pass 1 rest for one cube: Phases C, B, E, in that order (see header rules
// 1-2). Adds the nodes spent to total.nodes.
function solveCubePass1Rest(st, total) {
  // Phase C: second-best view may hide a shorter solution (on practice i002
  // improves 19 -> 17 via its second-best view I2, found at 14.0M nodes into
  // its 16M run). Gated on the second view's Phase A length >= 20.
  if (st.best && st.best.length >= GATE_LEN_C && st.secondLen >= C_GATE_SECONDLEN && st.secondLen < Infinity &&
      !(st.secondTag === st.bestTag && st.secondView === st.bestView)) {
    const base = st.secondTag === 'I' ? st.inv : st.cube;
    const { sol, nodes } = searchView(base, st.secondTag, st.secondView, NODES_PHASE_C, STOP_AT_LEN, st.resumeMap);
    total.nodes += nodes;
    if (sol && sol.length < st.best.length) st.best = sol;
  }
  // Phase B: re-run the best search, stopping early at 16 moves, at 50M nodes
  // — or at 5M nodes when >= 5 Phase A views tie at the best length AND the
  // best length is <= 20 (round-5 B-count guard: at aBest >= 21 the 1M search
  // is starved, so "many ties" does not mean the floor is reached; held-out
  // misfires 1 vs 2 for the unguarded rule, practice behaviour identical —
  // see work/round5-bcount/bcount-RESULT.md; the constant 20 is fitted).
  if (st.best && st.best.length >= GATE_LEN_B) {
    const bBudget = st.cntBest >= 5 && st.aBest <= 20 ? 5000000 : 50000000;
    const base = st.bestTag === 'I' ? st.inv : st.cube;
    const { sol, nodes } = searchView(base, st.bestTag, st.bestView, bBudget, STOP_AT_LEN, st.resumeMap);
    total.nodes += nodes;
    if (sol && sol.length < st.best.length) st.best = sol;
    if (sol && sol.length < st.bestViewLen) st.bestViewLen = sol.length;
  }
  // Phase E: the best view may hide a much shorter solution just past the 50M
  // horizon (on practice the 20 -> 16 appears at 88.3M nodes into the 100M
  // re-run). The gate keys on the best view's own length (still >= 20 after
  // A/B) and the cube still needing help (global best >= 19): C may have
  // improved the global best via the second view without changing what the
  // best view hides.
  if (st.best && st.best.length >= 19 && st.bestViewLen >= 20) {
    const base = st.bestTag === 'I' ? st.inv : st.cube;
    const { sol, nodes } = searchView(base, st.bestTag, st.bestView, NODES_PHASE_E, STOP_AT_LEN, st.resumeMap);
    total.nodes += nodes;
    if (sol && sol.length < st.best.length) st.best = sol;
  }
}

// ---------------------------------------------------------------- Phase F
// EO -> G1 -> solved (Thistlethwaite 3-phase), the one genuinely different
// decomposition in the orientation/slice family (work/round5-diag/diag-RESULT.md
// Part 2: every other first-phase subgroup collapses to G1 — proven by the
// preservation table). Phase A (18 moves) reaches flip=0 (EO, max depth 7),
// phase B (14 flip-preserving moves) reaches twist=0+slice=0 (G1), phase C
// (10 G1 moves) solves. The live splits have d1'+d2' = 14 (Part 1 proved no
// d1 <= 13 prefix beats 19 on ANY view, so a beating solution needs a
// G1-hitting prefix of length >= 14): (4,10), (5,9), (6,8), (7,7) with
// d3' = target-14. On practice the (7,7) split finds TWO verified 18-move
// solutions for i009 (views I2/I5, +6,479 points); the (4,10)/(5,9)/(6,8)
// splits find nothing on i009 but are the cheap half of the family, so they
// run first per view.
//
// Design (general, no hard-coded views or cube indices):
//  - Gate: only cubes whose best length is still >= 19 after D-late run it
//    (on practice: i009 only — i008 is at 18 and its (7,7) family costs
//    ~211M, correctly excluded by the gate).
//  - View order: views are ordered by their EO-state count at depth 6
//    (descending), a per-cube measured signal — the winning views are the
//    ones with the most EO states (most lottery tickets). Depth 6 is used
//    instead of the sketch's depth 7 because the count order is identical
//    on practice and the enumeration is ~20x cheaper (~19k vs ~285k nodes
//    per view); the count itself is all the order needs. Ties break N
//    before I, view descending — the same convention as the Phase D
//    tie-break (arbitrary among symmetry-tied views; on practice it reaches
//    a winning view first, the ascending direction also fits at ~39M nodes
//    — see work/round5-merge/merge5-RESULT.md).
//  - Splits run (4,10) -> (5,9) -> (6,8) -> (7,7) per view, cheapest
//    first, stopping the cube at the first verified improvement.
//  - Cap: NODE_CAP_F = 30M nodes for the whole phase (all gated cubes).
//    Phase F code runs at ~4M nodes/s (measured), ~6x slower than the
//    two-phase engine, so its node budget is kept small: 30M is ~2x the
//    practice spend (~14.5M) and the triple-worst-case wall projection
//    (541M engine cap at 13.35M n/s + 30M Phase F at ~2.2M n/s derated)
//    is ~54 s — under the 60 s wall. See merge5-RESULT.md for the maths.
//  - Every candidate solution is verified by applying it to the ORIGINAL
//    cube before it is accepted (a hit is only real if it solves).
//  - Node counting mirrors the diagnostic split-search exactly (enumeration
//    nodes + phase-B nodes + phase-C nodes), so the per-split counts in
//    diag-RESULT.md reproduce here; the instrumented run confirms it.
//
// Coordinate caution (diag-RESULT.md bug section): T.URtoDF and T.merge are
// only valid on G1 states. The EO enumeration therefore tracks (urul,ubdf)
// — whose tables are valid for all states — and merges to urd only at a G1
// hit. The phase-B variable named s2 below actually holds the full FRtoBR
// coordinate; on a G1 hit slice=0, so it is < 24 and is the phase-C s2.

const F_MOVES14 = [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 16];
const F_NEXT14_FLAT = new Int8Array(7 * 14);
const F_NEXT14_OFF = new Int8Array(7);
const F_NEXT14_LEN = new Int8Array(7);
{
  for (let last = 0; last < 7; last++) {
    let o = last * 14, n = 0;
    for (const m of F_MOVES14) {
      if (last === 6 || (((m / 3) | 0) !== last && ((m / 3) | 0) !== last - 3)) F_NEXT14_FLAT[o + n++] = m;
    }
    F_NEXT14_OFF[last] = o; F_NEXT14_LEN[last] = n;
  }
}

let F_DIST_FLIP = null;
function fDistFlip() {
  if (F_DIST_FLIP) return F_DIST_FLIP;
  const dist = new Uint8Array(2048).fill(255);
  dist[0] = 0;
  const q = new Int32Array(2048);
  let h = 0, t = 0;
  q[t++] = 0;
  const flipM = T.flip;
  while (h < t) {
    const i = q[h++], d = dist[i] + 1, b = i * 18;
    for (let m = 0; m < 18; m++) {
      const j = flipM[b + m];
      if (dist[j] === 255) { dist[j] = d; q[t++] = j; }
    }
  }
  F_DIST_FLIP = dist;
  return dist;
}

// Enumerate EO states at exactly depth d1 from the view cube rc (flip-table
// pruned, dedup by full coordinate + last face, first path kept). Returns
// { count, states }: collect=true returns the full Map (key -> state incl.
// path) for a split; collect='count' returns the DEDUPED state count (via a
// key Set, no paths stored) for the view ordering; collect=false returns the
// raw leaf count. spent.n counts every enumeration node, exactly as the
// diagnostic split-search counts them.
function fEnumEO(rc, d1, collect, spent) {
  const distFlip = fDistFlip();
  const flipM = T.flip, twistM = T.twist, sliceM = T.slice, frM = T.FRtoBR;
  const urfM = T.URFtoDLF, urulM = T.URtoUL, ubdfM = T.UBtoDF;
  const flip0 = COORD.flip.get(rc), twist0 = COORD.twist.get(rc);
  const fr0 = COORD.FRtoBR.get(rc), slice0 = (fr0 / 24) | 0;
  const par0 = cornerParity(rc);
  const urf0 = COORD.URFtoDLF.get(rc), uul0 = COORD.URtoUL.get(rc), ubd0 = COORD.UBtoDF.get(rc);
  const states = collect === true ? new Map() : null;
  const seen = collect === 'count' ? new Set() : null;
  let count = 0;
  const path = new Int8Array(16);
  (function phA(depth, togo, flip, twist, slice, last, urf, fr, par, uul, ubd) {
    spent.n++;
    if (togo === 0) {
      if (flip === 0) {
        const k = `${twist},${uul},${ubd},${urf},${fr},${par},${last}`;
        if (collect === true) {
          count++;
          if (!states.has(k)) states.set(k, { twist, urul: uul, ubdf: ubd, urf, fr, par, last, slice, path: Array.from(path.subarray(0, depth)) });
        } else if (collect === 'count') {
          if (!seen.has(k)) { seen.add(k); count++; }
        } else {
          count++;
        }
      }
      return;
    }
    if (distFlip[flip] > togo) return;
    const off = NEXT1_OFF[last], len = NEXT1_LEN[last];
    const fb = flip * 18, tb = twist * 18, sb = slice * 18;
    const ub = urf * 18, fb2 = fr * 18, pb = par * 18, uulb = uul * 18, ubdb = ubd * 18;
    for (let k = 0; k < len; k++) {
      const m = NEXT1_FLAT[off + k];
      path[depth] = m;
      phA(depth + 1, togo - 1, flipM[fb + m], twistM[tb + m], sliceM[sb + m], FACE_OF_MOVE[m],
        urfM[ub + m], frM[fb2 + m], PARITY_MOVE[pb + m], urulM[uulb + m], ubdfM[ubdb + m]);
    }
  })(0, d1, flip0, twist0, slice0, 6, urf0, fr0, par0, uul0, ubd0);
  return { count, states };
}

// Exact phase-C search (10 G1 moves) to the given depth; returns the move
// list or null. spent.n counts the nodes used (5M internal cap per check,
// as in the diagnostic split-search).
function fPhaseC(urd, urf, s2, par, last, depth, spent) {
  const sliceURD = T.sliceURtoDFParity, sliceURF = T.sliceURFtoDLFParity;
  const urdM = T.URtoDF, urfM = T.URFtoDLF, frM = T.FRtoBR;
  const path = new Int8Array(16);
  let cSpent = 0;
  function dfs(togo, a, b, s, p, lf) {
    if (++cSpent > 5000000) return 'CAP';
    if (togo === 0) return sliceURD[((a * 24 + s) << 1) + p] === 0 && sliceURF[((b * 24 + s) << 1) + p] === 0;
    if (sliceURD[((a * 24 + s) << 1) + p] > togo) return false;
    if (sliceURF[((b * 24 + s) << 1) + p] > togo) return false;
    const off = NEXT2_OFF[lf], len = NEXT2_LEN[lf];
    const ab = a * 18, bb = b * 18, sb = s * 18, pb = p * 18;
    for (let k = 0; k < len; k++) {
      const m = NEXT2_FLAT[off + k];
      path[depth - togo] = m;
      const r = dfs(togo - 1, urdM[ab + m], urfM[bb + m], frM[sb + m], PARITY_MOVE[pb + m], FACE_OF_MOVE[m]);
      if (r === 'CAP') return 'CAP';
      if (r) return true;
    }
    return false;
  }
  const r = dfs(depth, urd, urf, s2, par, last);
  spent.n += cSpent;
  if (r === true) return Array.from(path.subarray(0, depth));
  return null;
}

// One (d1', D) split on one view. Returns the verified original-frame move
// list (length <= target) or null. spent is the shared { n } counter for
// this cube's Phase F; fState.spent is the cross-cube cumulative spend
// (the cap sees prior cubes' spend plus this cube's running count).
function fSplit(st, rc, tag, v, d1, D, target, spent, fState) {
  if (fState.spent + spent.n >= NODE_CAP_F) return null;
  const sliceURD = T.sliceURtoDFParity, sliceURF = T.sliceURFtoDLFParity;
  const twistM = T.twist, sliceM = T.slice, frM = T.FRtoBR;
  const urfM = T.URFtoDLF, urulM = T.URtoUL, ubdfM = T.UBtoDF, mergeM = T.merge;
  const sliceTwist = T.sliceTwist, sliceFlip = T.sliceFlip, twistFlip = T.twistFlip;
  const { states } = fEnumEO(rc, d1, true, spent);
  const checked = new Map();
  const pathB = new Int8Array(16);
  let found = null;
  let overCap = false;
  const eoList = [...states.values()];
  const capHit = () => fState.spent + spent.n >= NODE_CAP_F;
  for (let ei = 0; ei < eoList.length && !found && !overCap; ei++) {
    const s = eoList[ei];
    (function phB(depth, togo, twist, slice, uul, ubd, urf, s2, par, last) {
      if (found || overCap) return;
      spent.n++;
      if (capHit()) { overCap = true; return; }
      if (twist === 0 && slice === 0) {
        // G1 hit: merge (urul,ubdf) -> urd HERE only (valid: both < 336).
        const urd = mergeM[uul * 336 + ubd];
        if (urd >= 0) {
          const budget = target - d1 - depth;
          if (budget >= 0) {
            if (d1 + depth >= 14 || budget <= 8) {
              const a = sliceURD[((urd * 24 + s2) << 1) + par];
              const b = sliceURF[((urf * 24 + s2) << 1) + par];
              const d2min = a > b ? a : b;
              if (d2min <= budget) {
                const gk = `${urd},${urf},${s2},${par},${last}`;
                const prevBudget = checked.has(gk) ? checked.get(gk) : -1;
                if (budget > prevBudget) {
                  checked.set(gk, budget);
                  if (capHit()) { overCap = true; return; }
                  const cMoves = fPhaseC(urd, urf, s2, par, last, budget, spent);
                  if (cMoves) {
                    const rawView = [...s.path, ...Array.from(pathB.subarray(0, depth)), ...cMoves];
                    let back = simplify(rawView.map((m) => unrotateMove(m, VIEWS[v])));
                    if (tag === 'I') back = simplify(invertMoves(back));
                    if (back.length <= target) {
                      const c = st.cube.clone();
                      c.apply(back);
                      if (c.isSolved()) { found = back; return; }
                    }
                  }
                }
              }
            }
          }
        }
        // NOTE: do NOT return — deeper G1 hits via this state are still
        // enumerated (a G1 state can be re-entered after leaving it).
      }
      if (togo === 0) return;
      const lb = Math.max(sliceTwist[(twist << 9) + slice], twistFlip[twist * 2048], sliceFlip[slice]);
      if (lb > togo) return;
      const off = F_NEXT14_OFF[last], len = F_NEXT14_LEN[last];
      const tb = twist * 18, sb = slice * 18;
      const uulb = uul * 18, ubdb = ubd * 18, fb = urf * 18, s2b = s2 * 18, pb = par * 18;
      for (let k = 0; k < len; k++) {
        const m = F_NEXT14_FLAT[off + k];
        pathB[depth] = m;
        phB(depth + 1, togo - 1, twistM[tb + m], sliceM[sb + m], urulM[uulb + m], ubdfM[ubdb + m], urfM[fb + m], frM[s2b + m], PARITY_MOVE[pb + m], FACE_OF_MOVE[m]);
        if (found || overCap) return;
      }
    })(0, D, s.twist, s.slice, s.urul, s.ubdf, s.urf, s.fr, s.par, s.last);
  }
  return found;
}

// Phase F for one cube: views in descending EO-count (depth F_ORDER_D1)
// order, splits (4,10) -> (5,9) -> (6,8) -> (7,7) per view, stopping at
// the first verified improvement. Updates st.best on a find. Returns true
// on improvement. total.nodes and fState.spent are charged at the end.
function runPhaseF(st, total, fState) {
  if (!st.best || st.best.length < 19) return false;
  if (fState.spent >= NODE_CAP_F) return false;
  const target = st.best.length - 1;
  const spent = { n: 0 };
  const views = [];
  for (const [tag, base] of [['N', st.cube], ['I', st.inv]]) {
    for (let v = 0; v < 6; v++) {
      const rc = Cube.fromFacelets(rotateString(base.toFacelets(), VIEWS[v]));
      const { count } = fEnumEO(rc, F_ORDER_D1, 'count', spent);
      views.push({ tag, base, v, rc, eoCount: count });
    }
  }
  views.sort((a, b) => (b.eoCount - a.eoCount) || (tagRank(a.tag) - tagRank(b.tag)) || (b.v - a.v));
  let found = null;
  for (const vw of views) {
    if (found) break;
    if (fState.spent + spent.n >= NODE_CAP_F) break;
    for (const [d1, D] of F_SPLITS) {
      if (found) break;
      if (fState.spent + spent.n >= NODE_CAP_F) break;
      found = fSplit(st, vw.rc, vw.tag, vw.v, d1, D, target, spent, fState);
    }
  }
  total.nodes += spent.n;
  fState.spent += spent.n;
  if (found) {
    st.best = found;
    return true;
  }
  return false;
}

// ---------------------------------------------------------------- driver

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
initTables();
const ids = readdirSync(I).sort();
const cubes = ids.map((id) => Cube.fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim()));
for (let k = 0; k < ids.length; k++) {
  if (cubes[k] === null) throw new Error(`${ids[k]}/cube.txt names no cube`);
}
const total = { nodes: 0 };
const states = cubes.map((cube) => solveCubePhaseA(cube, total));
// Phase D-early: the worst-first cube (best desc, Phase A best desc,
// second-best length desc, best view tag/view) runs its single worst D view
// before B/C/E spend anything. Exactly one cube is funded (whole-cube gate:
// running total + 10 x 34M <= NODE_CAP_EARLY). On practice that is i004's
// N5 (15 at 18.1M), after which its B and C are skipped by their gates.
const dEarlyCands = states
  .map((st, idx) => ({ st, idx }))
  .filter(({ st }) => st.best && st.best.length >= GATE_LEN_D)
  .sort((a, b) => (b.st.best.length - a.st.best.length) || (b.st.aBest - a.st.aBest) || (b.st.secondLen - a.st.secondLen) ||
    (tagRank(a.st.bestTag) - tagRank(b.st.bestTag)) || (a.st.bestView - b.st.bestView) || (a.idx - b.idx));
for (const { st } of dEarlyCands) {
  if (total.nodes + 10 * NODES_PHASE_D > NODE_CAP_EARLY) break;
  const dvs = dViewsOf(st);
  for (let k = 0; k < D_EARLY_MAX_VIEWS && k < dvs.length; k++) {
    if (runDView(st, dvs[k], total)) break; // first gain stops this cube
  }
  break; // fund exactly one cube
}
for (const st of states) solveCubePass1Rest(st, total);
// Phase D-late: cubes still >= 19, most-promising-first by measured lengths
// (Phase A best asc, best asc, second-best length asc, best view tag/view),
// remaining ten views at 34M nodes each, worst-first by Phase A length,
// stopping a cube after its first improving view (breadth over depth). A view
// runs only while the running total plus 34M stays under NODE_CAP_TOTAL.
// Cube index is only a final deterministic tie-break for cubes tied on every
// measured datum (fixed rule, identical for every cube).
const dCands = states
  .map((st, idx) => ({ st, idx }))
  .filter(({ st }) => st.best && st.best.length >= GATE_LEN_D)
  .sort((a, b) => (a.st.aBest - b.st.aBest) || (a.st.best.length - b.st.best.length) ||
    (a.st.secondLen - b.st.secondLen) ||
    (tagRank(a.st.bestTag) - tagRank(b.st.bestTag)) ||
    (a.st.bestView - b.st.bestView) || (a.idx - b.idx));
let dStopped = false;
for (const { st } of dCands) {
  if (dStopped) break;
  const dViews = dViewsOf(st);
  for (const dv of dViews) {
    if (total.nodes + NODES_PHASE_D > NODE_CAP_TOTAL) { dStopped = true; break; }
    if (runDView(st, dv, total)) break; // first gain: stop this cube's Phase D, fund the next cube
  }
}
// Phase F: cubes still >= 19 after every other phase (on practice: i009
// only), most-promising-first in the same D-late order. Runs AFTER D-late
// deliberately: D-late's behaviour is then byte-identical to fastH-nodes
// (verified 522,110,965 nodes), and Phase F adds on top under its own cap.
// (F-before-D was considered and rejected: F's spend would eat D-late's
// 541M cap headroom and could starve i008's gaining view, which is reached
// exactly at the cap edge on practice.)
const fState = { spent: 0 };
for (const { st } of dCands) {
  if (!st.best || st.best.length < 19) continue;
  if (fState.spent >= NODE_CAP_F) break;
  runPhaseF(st, total, fState);
}
for (let k = 0; k < ids.length; k++) {
  const moves = states[k].best;
  mkdirSync(join(O, ids[k]), { recursive: true });
  writeFileSync(join(O, ids[k], 'solution.txt'), (moves ?? []).map(moveName).join(' ') + '\n');
}
