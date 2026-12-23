# The tail constant for maximum gain in the inverse Collatz tree

Omar Javier Said Duran, version 1, 21 December 2026.
[Paper and supplement](https://doi.org/10.5281/zenodo.25500472).

The random input is a root with Haar law on the 3-adic integers.
Theorem 1 gives an asymptotic for the largest gain over *all* legal
inverse words, counting each root once. The proof of the limit and
of strict positivity is analytic. The sharper numerical bounds use
the finite distributions below.

## Reproduce the calculations

Run the commands in this directory after unpacking. The checks use
Python 3.10 or later with its standard library, a C++17 compiler and,
separately, Lean 4.32.2. The shell examples assume Linux.

```sh
sha256sum --check --quiet SHA256SUMS.txt
python3 -I -B check.py > reproduced.txt
diff -u check-output.txt reproduced.txt
```

Each row of `histograms.csv` counts ternary residue classes at the
given depth. Divide `cells` by 3 raised to `depth` to get the probability.
The maximum through `horizon` has value 3 raised to `ones` divided
by 2 raised to `length`. Both horizons h and h-1 use the same depth h.
The empty word has length and weight zero.

The Python check normalizes the histograms and compares the small ones
with a direct recursion on every root class through depth 12. It uses
exact fractions for the moment increments, the capped continuation
law, the polynomial comparison and the logarithm enclosures. In
particular it checks the signed contributions of all 16 coefficients
of the inverse averaging formula. The endpoints in the output are
strict bounds.

To rebuild the entire input table, including the count at depth 30,
run the interval sweep described in Section 5 of the paper. Allow
about 250 MiB of memory. Heights are restricted to 1 through 30.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -pedantic tree.cpp -o tree
./tree 1 10 12 16 30 > rebuilt.csv
cmp histograms.csv rebuilt.csv
```

## Scope of the Lean checks

With the pinned toolchain available via Elan, run

```sh
python3 -I -B build.py > reproduced-lean.txt
diff -u lean-output.txt reproduced-lean.txt
```

The version line may differ by platform. No Mathlib checkout is needed.
The script builds five modules in a temporary directory, inspects 18
axiom queries and replays the declarations with `leanchecker`.

* `SeparacionTernaria` treats injectivity and numerator spacing.
* `CompensaTernaria` and `MomentoTernario` treat discrete algebraic
  identities used in the two stopped expectations.
* `ContinuacionTernaria` treats alternating cancellation and arithmetic
  comparisons for the continuation argument.
* `DominioTernario` checks an arithmetic comparison for the upper bound.

These modules verify selected steps. The probability and renewal
arguments are proved in the paper. The enumeration and its use in the
bounds are reproducible computations outside Lean.

## Manuscript

Run `tectonic -X compile gain.tex`. The first build may fetch TeX
packages. The manuscript is self-contained apart from the cited
background theorems.

## Licenses

Copyright 2026 Omar Javier Said Duran. Text, figures and tables are
distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The code is distributed under Apache 2.0. See `LICENSE-code.txt`.
OpenAI Codex assisted with the mathematics, verification, writing and
assembly of this material under the author's direction.
