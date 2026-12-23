# The first meeting with a smaller Collatz orbit at each sufficiently large time

Omar Javier Said Duran, version 1, 21 December 2026.
[Paper and supplement](https://doi.org/10.5281/zenodo.25501036).

The shortcut map divides an even input by two and sends an odd input x
to (3x+1)/2. Continue through the cycle at one. H(x) is the first time
on the path from x shared with a smaller positive start at any time.
Both clocks include zero.

## What can be reused

* Theorem 1 gives the order of the density at **each** sufficiently
  large time. The unrestricted proof uses the representative 1 and
  no orbit table. No effective first date is asserted.
* Theorem 2 bounds the absolute counting error on subintervals for
  arbitrary unions of classes modulo m times 2 to the n. It controls
  late visitors without assuming termination of arbitrary orbits.
* Lemmas 4 through 8 give a uniform count after an affine change of
  target, an adjustable final word and a comparison of two parity words.
  Theorem 9 is a sufficient condition for a progression.
* Corollary 12 combines the finite application with Theorems 1 and 2
  of [the earlier classification](https://doi.org/10.5281/zenodo.25471307).
  Those earlier results concern the bounded and geometric cases. The
  new argument gives the order for the remaining 6800 residues.

## Exact arithmetic and finite examples

Unpack the archive and run these commands in this directory with
Python 3.10 or later. All three programs use only the standard library.
The shell examples assume Linux.

```sh
sha256sum --check --quiet SHA256SUMS.txt
python3 -I -B anchors.py > reproduced-anchors.txt
diff -u anchors-output.txt reproduced-anchors.txt
python3 -I -B endings.py > reproduced-endings.csv
cmp endings.csv reproduced-endings.csv
python3 -I -B windows.py > reproduced-windows.csv
cmp windows.csv reproduced-windows.csv
```

### Checking the list of progressions

In `anchors.csv` each row gives a residue r modulo 589824, a shift t,
the start a = r + 589824 t, its target after 16 shortcuts and its
number W of odd departures. The program checks the parity heights,
the arithmetic of every row and the two band conditions. It also
reconstructs the list of 6815 residues after adjoining the 15 special
ones. Its SHA-256 is compared with that of `data/open16.txt` in the
earlier supplement `CodexBSupplementF4.zip`. The text format is one
decimal integer per line in increasing order with LF terminators.

In increasing order of a, mark the full orbits of all positive starts
below a. Every insertion stops on a previously marked site, including
a site just marked in the same path. After insertion this gives a
forward-closed set. Test all relevant intervals I_h up to its maximum.
For nearby starts use the strict threshold Q in Section 8 by computing
the last integer as (2^16 (Y+1) - 1) divided by 3^W with floor division.
Track every hit before one. The script checks that the only hit for
each row is its representative at time 16 in band zero. A safety limit
on the length of these finite sample paths aborts the check if exceeded.

### Constructing the ending

`endings.py` generates entire inverse levels at two for the minus map.
For each weight 1 through 16 take the first level at which that weight
occurs, breaking ties by the smallest start. The output gives k, the
minimum depth, the positive start t, the minus-map parity word, the
number a of extra initial ones, the resulting word sigma, its exact
gain and a sample (Z,V,y). Read both words in forward order. Z has the
prescribed word and an even next bit, V is the terminal value, and the
visitor y reaches V/2 in k odd steps. The ending by itself does not
exclude visits to V. Sections 6 through 8 address that exclusion.

### Comparing finite and unrestricted clocks

`windows.py` verifies the example at 15. It then computes the exact
H for all starts from 2 through 32767 by inserting full paths in order.
The finite rows count the window 16384 through 32767. A second method
implements the decreasing periodic test of Section 3 by direct inverse
words. For each test the program also compares every residue at high
representatives with a third count using all smaller forward paths
through the prescribed finite clock.

In `windows.csv`, u is the largest precision with period M = 2^n 3^u
at most 16384 and k is the floor of log base two of M. The columns
`period_pass` and `window_pass` count membership in A_u on one high
period and in the given window. The remaining columns count H > n,
H = n and the two directions of discrepancy between A_u and H > n
on the window. The sample uses no assumed outcome of the Collatz
conjecture. Its counts are illustrative and do not supply the
asymptotic bounds.

## Lean replay

The toolchain and Mathlib revision are pinned. With Elan, Python 3,
network access for fetching dependencies and a few gigabytes of free
space, run

```sh
lake update
lake exe cache get Mathlib.Data.Set.Card Mathlib.Data.Finset.Max Mathlib.Data.Fintype.Pi Mathlib.Data.Nat.Find Mathlib.Tactic.Ring Mathlib.Data.Set.Finite.Basic Mathlib.Data.Int.Basic
lake env python3 -I -B build.py > reproduced-lean.txt
diff -u lean-output.txt reproduced-lean.txt
```

One can also call the absolute path to `build.py` from a project with
these dependencies available. The reference build used Lean 4.32.2
on Linux with Mathlib at 905b95818eb32af7874a58b427f50c1711a5e96c.
The compiler identification can differ on other platforms.

The script builds seven local modules in a fresh temporary directory,
checks 17 axiom queries and replays declarations using `leanchecker`.
The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

* `PrefijosPar`, `SustituirPar` and `EmpatesPar` give the injection and
  cardinality comparison for ties of cumulative parity sums.
* `VentajaPar`, `RachaPar` and `PrepararPar` prove the preparation result
  for the integer state updates.
* `Alignment` connects those updates to actual integer sites, identifies
  the exceptional bands, and allows a different initial delay for each
  state in a finite family.

The modules verify selected lemmas. In particular the counting estimates,
limit arguments, finite census, application to the full construction and
final theorems are not formalized here. The first six modules are adapted
from the laboratory development with reduced imports, qualified axiom
queries and conditional rewrites for the pinned Lean version.

## Manuscript

Run `tectonic -X compile meetings.tex`. The first build may fetch TeX
packages. The diagram is drawn in the source. The SHA-256 list covers
the distributed supplement except the list itself.

## Licenses

Copyright 2026 Omar Javier Said Duran. Text, figures and tables are
distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The code is distributed under Apache 2.0. See `LICENSE-code.txt`.
OpenAI Codex assisted with the mathematics, verification, writing and
assembly of this material under the author's direction.
