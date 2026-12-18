#!/usr/bin/env bash
# Las tres tablas de rutas y la lista de padres están en el laboratorio.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
raiz=$(cd "$(dirname "$0")" && pwd -P)
if (( $# > 1 )); then echo "Uso: bash comprobar.sh [fuentes-de-Banthia]" >&2; exit 2; fi
if (( $# )); then b=$(cd "$1" && pwd -P); fi
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
(cd "$raiz"; sha256sum --quiet -c SHA256SUMS)
cd "$tmp"
python3 -B -I "$raiz/control/padres.py" --salida blancos_6800.csv
python3 -B -I "$raiz/control/tablas.py" --salida Tablas.lean
python3 -B -I "$raiz/control/tablas_flexibles.py" Tablas.lean Palabras.lean
sha256sum --quiet -c "$raiz/evidencia/generados.sha256"
python3 -B -I "$raiz/../victus_20261218/controles/control_numerico.py" --cotas "$raiz/evidencia/cotas.txt" \
    | cmp - "$raiz/../victus_20261218/evidencia/aritmetica.txt"
if [[ $# = 0 ]]; then
    echo "Verificadas las 6800 filas, las dos tablas de Lean y la aritmética de las nueve cotas."
    exit 0
fi

# La fase opcional recompila los teoremas que importan Level.Descent.
cd "$b"
test "$(git rev-parse HEAD)" = 13d5a77337e26bec24e11c0b70c441deddf3a15c
git --no-optional-locks diff --exit-code HEAD -- '*.lean' lean-toolchain lakefile.toml lake-manifest.json
python3 -B -I "$raiz/control/cotas_banthia.py" "$b" > "$tmp/cotas.txt"
cmp "$tmp/cotas.txt" "$raiz/evidencia/cotas.txt"
lake build Level.Descent.Results > "$tmp/externo.txt" 2>&1 || { tail -50 "$tmp/externo.txt"; exit 1; }
paths=$(lake env printenv LEAN_PATH)
LEAN_PATH=$(python3 -B -c 'import os,sys; print(os.pathsep.join(os.path.abspath(p) for p in sys.argv[1].split(os.pathsep) if p))' "$paths")
export LEAN_PATH="$tmp:$LEAN_PATH"
cd "$tmp"
cp "$raiz/lean/"*.lean .
lean --version > axiomas.txt
(cd "$b"; lean -j2 -s 131072 Level/Descent/Results.lean) > superior.log 2>&1 || { tail -50 superior.log; exit 1; }
grep 'depends on axioms' superior.log >> axiomas.txt
for m in Certificado Primeros Masas Blancos Frontera Series Rutas Tablas Criterio Bloques Aplicar Flexibles Palabras Divergencia Visita PasoNecesario; do
    lean -j2 -s 131072 -DautoImplicit=false -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
    if grep -Eq 'sorryAx|uses .sorry|lean.ofReduceBool|error:' "$m.log"; then exit 1; fi
    sed -n '/depends on axioms\|does not depend on any axioms/p' "$m.log" >> axiomas.txt
    echo "Comprobado $m"
done
cmp axiomas.txt "$raiz/evidencia/axiomas.txt"
echo '34 listas externas, 43 del relevo y 15 nuevas verificadas.'
