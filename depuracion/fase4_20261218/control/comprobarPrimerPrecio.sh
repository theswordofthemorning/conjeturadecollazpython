#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
d="$base/evidencia/primerPrecio"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
if [[ "$#" == 1 && "$1" == formal ]]; then
    export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
    python3 -B -I "$c/formalCimas.py" --destino "$tmp/lean" --globales > "$tmp/base.txt"
    cmp "$tmp/base.txt" "$base/evidencia/primerGlobal/axiomas.txt"
    python3 -B -I "$c/formalPrimerPrecio.py" --destino "$tmp/lean" > "$tmp/axiomas.txt"
    cmp "$tmp/axiomas.txt" "$d/axiomas.txt"
elif [[ "$#" == 1 && "$1" == datos ]]; then
    python3 -B -I "$c/duenoSitio.py" --hasta 600000 --plazo 448 --salida "$tmp/dueno.csv"
    python3 -B -I "$c/ganadorPrecio.py" --hasta 600000 --plazo 448 --salida "$tmp/ganador.csv"
    cmp "$tmp/dueno.csv" "$tmp/ganador.csv"
    python3 -B -I "$c/balanceDuenos.py" --tabla "$tmp/dueno.csv" --hasta 600000 \
        --borde 2788009000 --plazo 448 > "$tmp/recuento.txt"
    cmp "$tmp/recuento.txt" "$d/recuento.txt"
else
    echo 'Indicar datos o formal' >&2
    exit 1
fi
echo 'Primer precio OK'
