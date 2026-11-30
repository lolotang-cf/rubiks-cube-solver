# Rubik's Cube Solver — make.fun entry

Entry for make.fun bounty **"Build the best Rubik's Cube solver, 29 November 2026"**
(`rubiks-cube-solver-01-run-20261129`, $175, 50 places, ends 2026-12-02 12:00 UTC).

## What it does

`main.ts` (Node 22, no dependencies, no network) reads 10 scrambled 3×3 cubes
from `/input/<id>/cube.txt` and writes a move string solving each one to
`/output/<id>/solution.txt`, in the half-turn metric, within 60 seconds total.

Method: Herbert Kociemba's two-phase algorithm, run to its shortest solution
within a fixed node budget, over all six views of the cube (all three axes,
both directions) and over the inverse cube (NISS), keeping the shortest
solution found. Deterministic: every search is bounded by a node count, never
by the clock, so two runs write identical bytes.

## Measured on the kit's practice set (local, kit scorer)

- **Score: 715,552 / 1,000,000** (10/10 answered, all valid)
- Solution lengths: 16, 19, 18, 20, 17, 19, 20, 19, 20, 17
- Runtime: ~24 s (limit 60 s), single-threaded, ~26 MB peak
- Determinism: two runs produce byte-identical outputs
- House baseline (make.fun two-phase 1.0.0) scores 564,967 on the same set;
  this entry beats it. The practice set's optimal score is 843,270.

## Files

- `main.ts` — the whole entry (single file)
- `LICENSE`, `NOTICE` — MIT attribution for the two-phase core, which is
  derived from make.fun's two-phase 1.0.0 baseline (cubejs 1.3.2, MIT)

## Run locally

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=path/to/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```
