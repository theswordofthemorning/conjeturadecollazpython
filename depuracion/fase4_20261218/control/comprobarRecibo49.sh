#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
if [[ "$#" != 2 ]]; then
    echo 'Uso: bash comprobarRecibo49.sh quince directorio_nuevo' >&2
    exit 2
fi
q=$(realpath "$1")
mkdir -- "$2"
d=$(realpath "$2")
e="$base/evidencia/recibo49"
b="$base/../../codexB"
(cd "$b" && sha256sum --check --quiet "$e/fuentesB.sha256")
(cd "$q" && grep '  h47/detalle$' "$base/evidencia/quince/huellas.sha256" | sha256sum --check --quiet)
python3 -B -I "$base/control/absorberCota.py" --inicio "$q/h47/detalle" --salida "$d" \
    --cotas "$b/CodexBIntermedia/CodexBSaldoIntermedia.csv" "$b/CodexB49/CodexBSaldo49.csv"
python3 -B -I "$base/control/recibir49.py" --fuentes "$b" --mixta "$d" > "$d/fuentesB.sha256"
for f in ajustes.csv balance.csv eleccion.csv fuentesB.sha256; do
    cmp "$d/$f" "$e/$f"
done
(cd "$d" && sha256sum --check --quiet "$e/huellas.sha256")
