# Sharp deadlines for Collatz preimages with prescribed odd counts

Omar Javier Said Duran · [ORCID](https://orcid.org/0009-0009-1418-2558)

[Preprint and supplement, version 1](https://doi.org/10.5281/zenodo.25499827) · 21 December 2026

Theorem 4 reduces the question to finite coverage tests. Theorems 1 and 5
give sharp thresholds. All clocks in the scripts refer to the shortcut
map, with positions counted from zero. Run the commands in this folder.
The original Lean names and some comments and diagnostic messages are
in Spanish.

## Find a start for your own target

Use Python 3.10 or later with the standard library. For any residue in
[0,589824), a positive target coprime to 3 and a deadline of at least
238977, the following program returns a start with exactly 18 odd
departures. It checks the word by exact forward iteration with batches
of even steps. It takes time and space depending on the requested
number of steps. A typical start has hundreds of thousands of bits.

```sh
python3 -B construct.py 65535 2869815595
python3 -B construct.py 0 1 --steps 238978 --output origin.hex
```

The first two arguments are the residue and target. The optional
output path must be new. It receives the full start in hexadecimal.
The constructor stops at the first possible second position. The
lower certificate scans the first position first. They can legitimately
produce different starts for the same target.

## Check the exact computations without Lean

```sh
for name in ejemplos cobertura frontera
do
    python3 -I -B "$name.py"
done > reproduced.txt
diff -u python-output.txt reproduced.txt
```

- `ejemplos.py` computes the four thresholds in Section 4. It also
  enumerates position sets at the boundaries and directly reverses the
  shortcut map for all unit representatives modulo 3^(K+w) at the two
  global boundary dates. The final check verifies Figure 1.
- `cobertura.py` reads the two CSV files in order. Each row lists two
  odd positions in a suffix. The verified interval lengths are D minus
  the second position. The check uses 3797 pairs for k = 17 at
  D = 238897 and 13033 pairs for k = 18 at D = 238961. The ordered
  pairs were transcribed from `CodexBArcos17.lean` and
  `CodexBArcos18.lean`. The first row of the table in Section 5 is a
  sufficient auxiliary bound.
- `frontera.py` checks the obstruction at 238976 for the residue and
  target in the paper, and for 524287 and 3257236084. It constructs
  and verifies starts at 238977 for both.

## Recompile and replay the Lean proofs

The Lean and Mathlib versions are pinned in `lean-toolchain` and
`lakefile.toml`. Install elan and Python 3, allow a few gigabytes of
disk and memory and, with network access for the dependencies, run

```sh
lake update
lake exe cache get Mathlib.Data.Nat.ModEq Mathlib.Data.Finset.Card Mathlib.Data.Finset.Range Mathlib.Tactic.Ring Mathlib.Tactic.NormNum Mathlib.Tactic.IntervalCases Mathlib.Tactic.Positivity
lake env python3 -I -B build.py > reproduced-lean.txt
diff -u lean-output.txt reproduced-lean.txt
```

Alternatively use the absolute path to `build.py` from a project with
these dependencies already installed. The reference build used Lean
4.32.2 on Linux with Mathlib at 905b95818eb32af7874a58b427f50c1711a5e96c.
The script builds each local module in dependency order in a fresh
directory, replays it with `leanchecker` and checks all printed axiom
lists against `propext`, `Classical.choice` and `Quot.sound`. The compiler
identification can vary with the platform. The two interval certificates
and the exclusion of a missing correction require the most resources.
The kernel checks use the Lean source data directly. Python computations
supply no hypotheses to these proofs.

The short module `Shortcut.lean` collects the definitions and elementary
lemmas needed from earlier work. The names of two imports were adapted
to this reduced dependency set. The conditional rewrite in
`CodexBLineaDieciocho.hueco` uses `if_pos` for compatibility with Lean
4.32.2. For the mathematical scope see Section 7. The Lean statements
cover the general reduction and the two sharp threshold theorems.
The implementation of the constructor and the small examples are
separate checks.

## Integrity and manuscript

```sh
sha256sum --check --quiet SHA256SUMS.txt
tectonic -X compile deadlines.tex
```

The hash list covers all distributed files in this folder except itself.
The PDF was built with Tectonic 0.17.0. The figure is drawn in the source.

## Licenses

Copyright 2026 Omar Javier Said Duran. Text, figures and tables are
distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The code is distributed under Apache 2.0. See `LICENSE-code.txt`.
OpenAI Codex assisted with the mathematics, verification, writing and
assembly of this material under the author's direction.
