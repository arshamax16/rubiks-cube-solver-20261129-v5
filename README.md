# Rubik's Cube solver

[![make.fun](https://make.fun/badge/rubiks-cube-solver-01-run-20261129.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/arshamax16/rubiks-cube-solver-20261129-v5/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/arshamax16/rubiks-cube-solver-20261129-v5/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)

A Rubik's Cube solver for make.fun's "Build the best Rubik's Cube solver, 29 November 2026" competition. It answers 10 scrambled cubes per set with short solutions in the half-turn metric.

## How it works

Kociemba's two-phase algorithm, implemented from scratch in `main.ts` (Node 22, erasable TypeScript, no dependencies):

- **Phase 1** reduces the cube to the subgroup H (corners and edges oriented, E-slice edges in the slice) with an IDA* search over the twist / flip / slice coordinates.
- **Phase 2** solves inside H with an IDA* search over corner permutation, U/D-edge permutation and slice permutation.
- **Three orientations**: the subgroup H depends on which axis is U/D, so each cube is also solved with R/L and F/B as the phase-1 axis, and the shortest solution wins. A solution found in a rotated frame is mapped back by the inverse rotation.
- **The inverse cube**: the inverse scramble is a genuinely different two-phase decomposition, so it is searched the same way (bounded "beat this length" searches in all three orientations) and any shorter solution is inverted back. This is the v5 gain over v4 (practice 689,700 -> 727,974).
- All pruning tables are **generated at runtime** by BFS (the 1 MiB repo cap rules out shipping large tables).
- The search is budgeted by **node count only**, never by the wall clock, so two runs produce byte-identical output. It finds a solution (22 moves or fewer), then keeps shortening it while the node budget lasts.

## Practice-set result

Local run on the kit's practice set: **727,974 / 1,000,000** (10/10 answered, all solutions verified), vs the house baseline's 564,967 and v4's 689,700. Per-cube move counts: 16, 17, 18, 20, 17, 19, 20, 19, 20, 17. The practice leaders sit at 843,270 (15-17 moves); the two-phase ceiling on this set is 18-19 moves for the hard cubes, so v5 does not close the whole gap — see work/BUILD-REPORT-V5.md for the honest verdict and the measured evidence.

## Run it

```sh
node main.ts
```

It reads `/input/<id>/cube.txt` and writes `/output/<id>/solution.txt` for each instance. `MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` override the paths (as in the kit's starter).
