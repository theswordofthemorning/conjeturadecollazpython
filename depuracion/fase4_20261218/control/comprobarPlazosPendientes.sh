#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
e="$base/evidencia"
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
if [[ "$#" == 1 && "$1" == formal ]]; then
    export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
    python3 -B -I "$c/formalCimas.py" --destino "$d/lean" > "$d/base"
    cmp "$d/base" "$e/cimas/axiomas.txt"
    python3 -B -I "$c/formalPlazosPendientes.py" --destino "$d/lean" > "$d/axiomas"
    cmp "$d/axiomas" "$e/recibo16/axiomas.txt"
elif [[ "$#" == 1 && "$1" == datos ]]; then
    python3 -B -I "$c/plazosPendientes.py" --evidencia "$e" --destino "$d/datos" \
        --cortes 10 --pasos 16
    for nombre in plazos.csv reservas.csv; do
        cmp "$d/datos/$nombre" "$e/recibo16/$nombre"
    done
else
    echo 'Indicar formal o datos' >&2
    exit 1
fi
echo 'Plazos de los 446 OK'
