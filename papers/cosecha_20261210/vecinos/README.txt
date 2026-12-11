Three lower neighbours before the first descent of a Collatz trajectory
Omar Javier Said Duran, ORCID 0009-0009-1418-2558. December 2026.

The PDF contains the mathematical argument. This archive includes the TeX source, computational checks and their outputs. From the extracted directory, using Python 3.10 or later, run:

python3 -B cotejar_radio_descenso.py --rampas 3 8 12 16 --plazo 8
python3 -B verificar_sectores.py

The .lean files certify the specific declarations listed in lean/auditoria.txt. With Lean 4.32.2 and Mathlib commit 905b95818eb32af7874a58b427f50c1711a5e96c, run the following in a configured Mathlib environment (SRC is the absolute path to the extracted lean directory):

OUT=$(mktemp -d)
export LEAN_PATH="$OUT:$(lake env printenv LEAN_PATH)"
for m in VicunasMenores VicunasCorte VicunasAlumnoTres VicunasRadioDescenso; do lean -R "$SRC" -o "$OUT/$m.olean" "$SRC/$m.lean" || exit 1; done

Manuscript and tables: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/). Python and Lean sources: Apache License 2.0, included in LICENSE-code.txt.
