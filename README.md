[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Azazil1666/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Azazil1666/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

# Nonogram Solver

A from-scratch nonogram solver for the make.fun competition
`nonogram-solver-01-run-20261202`. One program (`main.ts`, Node 22, zero
dependencies) solves all 10 puzzles of a set in a single run, inside 60 s,
deterministically (same input bytes give same output bytes, every run).

## Method

Textbook exact methods, re-implemented from knowledge:

1. **Exact line solver** — forward/backward dynamic programming over block
   placements for each row and column; a cell is forced when every consistent
   placement agrees on it. Iterated to a fixed point with dirty-line tracking
   (only lines touched by a new deduction are re-solved).
2. **Probing** — at a stuck grid, trial assignments on the most-constrained
   line, both ways, with line solving; a value that contradicts is ruled out
   and cells both trials agree on are harvested.
3. **DFS with propagation** — branches on the most-constrained line's first
   unknown cell (filled first), with line solving plus probing at every node
   and backtracking on contradiction. First valid grid wins: any grid
   satisfying every row and column clue counts.

The search budget is counted in **work** (line solves), never in wall-clock
time, so the output is byte-identical across runs. Puzzles are attempted in
increasing-size order so cheap wins bank first, and every puzzle always gets
a valid-format `solution.txt` (unsolved cells written as `.`), so the entry
always passes the format gate.

## Usage

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Reads `<input>/<id>/puzzle.txt` for each instance and writes
`<output>/<id>/solution.txt` (`#` filled, `.` empty, one line per row).
