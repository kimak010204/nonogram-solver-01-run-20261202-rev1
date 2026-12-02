# Nonogram Solver

A nonogram (paint-by-numbers) solver in a single `main.ts`, Node 22, no
dependencies, no network. It answers all 10 puzzles of a set inside one run.

## Algorithm

1. **Belief propagation.** Each row and column is a constraint over its
   cells. A weighted forward-backward pass per line computes the marginal
   probability of every cell being filled, given the messages from the
   crossing lines. Messages iterate to a fixed point (damped, fixed
   iteration count, early stop when beliefs stop changing).
2. **Decimation.** Cells the propagation is confident about (belief above
   0.95, 0.99, 0.999 or 0.9999) are fixed, and an exact search finishes the
   rest. A wrong confident cell makes the puzzle unsatisfiable, so each
   threshold attempt gets only a small search budget; a right one solves
   in a few thousand steps. If all thresholds fail, propagation continues
   from the current messages and the thresholds are tried again.
3. **Exact search.** Line solving (forward/backward DP over block
   placements, intersected to a fixed point), single-cell probing, then
   depth-first search branching on the placements of the most constrained
   undecided line. Every result is verified against the clues before it is
   accepted; if nothing solves a puzzle, the line solver's partial grid is
   written so the instance is still answered in format.

Everything is deterministic: fixed iteration counts, fixed orders and
work-count budgets only — no wall clock, no randomness. Two runs on the
same set produce byte-identical outputs.

## Run locally

```sh
MAKEFUN_INPUT_DIR=<kit>/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

`MAKEFUN_INPUT_DIR` defaults to `/input`, `MAKEFUN_OUTPUT_DIR` to `/output`.
Each instance is read from `<input>/<id>/puzzle.txt` and answered at
`<output>/<id>/solution.txt`.

## Practice result

10/10 solved on the kit practice set (score 1,000,000), about 9 s for the
whole set on this machine — well inside the 60 s wall budget.
