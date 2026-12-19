# Futoshiki Blitz

A fast Futoshiki solver for the make.fun bounty
[Futoshiki Blitz: Fastest Inequality Grid Solver](https://make.fun/c/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989).

[![competition](https://make.fun/badge/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989.svg)](https://make.fun/c/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989)
[![rank](https://make.fun/badge/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989/marwankickup/futoshiki-blitz/rank.svg)](https://make.fun/c/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989)
[![reward](https://make.fun/badge/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989/marwankickup/futoshiki-blitz/reward.svg)](https://make.fun/c/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989)

## How it works

`main.py` reads a batch of Futoshiki puzzles (grid size 4–8, up to 32
puzzles) from the input file and writes each solved grid to the output
file. Every cell keeps its possible values as a bitmask, and a position
mask per row/column value tracks which cells can still take that value.
A work stack drives constraint propagation:

- a cell reduced to a single value removes that value from its row and
  column, guided by the position masks so only affected cells are touched;
- each inequality `a < b` trims `a` to values below the largest value
  still possible for `b`, and `b` to values above the smallest value
  still possible for `a`, so bounds travel through empty cells and along
  inequality chains; a cell is re-queued only when its (min, max) pair
  actually changes;
- a value left in exactly one cell of a row/column is forced there
  (hidden single, detected in O(1) from the position masks);
- naked pairs are applied once at the root.

Search branches dom/wdeg — fewest remaining values per conflict-weighted
degree, where row/column/inequality weights grow on every propagation
failure — trying least-constraining values first. If a search attempt
exceeds its node budget, root probing (failed-literal tests on binary
cells) runs before the final attempt, which keeps pathological puzzles
fast while staying deterministic. Only the Python standard library is
used, and the program also runs from standard input for the public
sample check.
