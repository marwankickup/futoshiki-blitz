# Futoshiki Blitz

A fast Futoshiki solver for the make.fun bounty
[Futoshiki Blitz: Fastest Inequality Grid Solver](https://make.fun/c/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989).

[![competition](https://make.fun/badge/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989.svg)](https://make.fun/c/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989)
[![rank](https://make.fun/badge/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989/marwankickup/futoshiki-blitz/rank.svg)](https://make.fun/c/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989)
[![reward](https://make.fun/badge/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989/marwankickup/futoshiki-blitz/reward.svg)](https://make.fun/c/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989)

## How it works

`main.py` reads a batch of Futoshiki puzzles (grid size 4–8, up to 32
puzzles) from the input file and writes each solved grid to the output
file. Every cell keeps its possible values as a bitmask, and a work stack
drives constraint propagation:

- a cell reduced to a single value removes that value from its row and
  column;
- each inequality `a < b` trims `a` to values below the largest value
  still possible for `b`, and `b` to values above the smallest value
  still possible for `a`, so bounds travel through empty cells and along
  inequality chains.

Once propagation settles, search branches on the cell with the fewest
remaining values (MRV), copying the masks, until every grid is solved.
Only the Python standard library is used.
