# Two rotations and the first connection to a smaller integer in a Collatz graph

Omar Javier Said Duran · [ORCID](https://orcid.org/0009-0009-1418-2558)
Version 1, 17 December 2026 · [Preprint and supplement](https://doi.org/10.5281/zenodo.25330581)

Run the commands below in the directory containing this file. On Linux,
`sha256sum --check --quiet SHA256SUMS.txt` checks all other files in this folder
and its subdirectories.

## Exact calculations and finite comparison

Use Python 3.10 or later with the standard library. The supplied output was
produced on Linux with Python 3.12.3.

```sh
python3 -B check.py --ceiling 4800000 > reproduced-python.txt
diff -u python-output.txt reproduced-python.txt
```

The first lines give six exact pairs of masses and rational enclosures for
the total activation mass, the terminal mass below two and the limiting
component count at twice the cutoff. Divide each integer endpoint by 10^30.
The sums use 90 observations on each side and include an upper bound for the
unresolved probability. The two sampling conventions are defined in Section 4.

The graph check inserts every integer in order. It applies the four rules
directly and maintains the least element of each connected component.
For rule V it iterates the shortcut map to the first even term.
At every activation it compares both component scores with the separate
walks in `precio_mitad.py`. It checks all 706 covered ranks at X = 16384
against `rango_precio.py`. The last column in the graph output gives an
upper bound on the absolute discrepancy, rounded up in thousandths.
The distribution and tail calculations use `giros_mitad.py`.
These finite checks do not establish the limiting statements or exclude
redundant activations outside the tested range.

## Lean checks

Install Lean 4.32.2. The file `lean-toolchain` pins the version for elan.
All 322 modules are included under `lean/`. They use Lean without Mathlib.
The original identifiers and some comments are in Spanish.

```sh
lean --version
python3 -B build.py --jobs 4 > reproduced-lean.txt
diff -u lean-output.txt reproduced-lean.txt
```

The build uses a fresh temporary directory and compiles modules in dependency
order. Reduce the job count on systems with limited memory. The first output
line reports the compiler and platform and may differ on other platforms.
The remaining lines identify modules in `order.txt` order and give the
axiom checks. The reference run reports 1,094 dependencies, each using a
subset of `propext`, `Classical.choice` and `Quot.sound`.

Section 7 lists selected declarations for the local identities and inequalities.
The global path argument, distributional results, median expansion and uniform
counting bound are written proofs in the paper. The Collatz conjecture remains
open.

## Manuscript

```sh
tectonic two-rotations.tex
```

The deposited PDF was compiled with Tectonic 0.17.0. The figure is drawn
with TikZ from the source. Tectonic may download TeX packages on first use.
Build timestamps can change the PDF checksum.

## Licenses

Copyright 2026 Omar Javier Said Duran. The manuscript, documentation and
tables are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The Lean and Python code is available under the Apache License 2.0.
See `LICENSE-code.txt`.
