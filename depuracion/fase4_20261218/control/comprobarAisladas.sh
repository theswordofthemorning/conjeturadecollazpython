#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
e="$base/evidencia"
c="$base/control"
d="$e/aisladas"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
if [[ "$#" == 1 && "$1" == formal ]]; then
    python3 -B -I "$c/formalAisladas.py" --destino "$tmp/lean" > "$tmp/axiomas.txt"
    cmp "$tmp/axiomas.txt" "$d/axiomas.txt"
elif [[ "$#" == 1 && "$1" == datos ]]; then
    python3 -B -I "$c/palabrasAisladas.py" --tabla "$e/118.csv" --bits 373 --tritos 14 \
        --salida "$tmp/grupos.csv"
    python3 -B -I "$c/renovacionAislada.py" \
        --padres "$base/../zorro20261213/padres_tres_20261215.txt" \
        --bits 373 --tritos 14 --salida "$tmp/segundo.csv"
    cmp "$tmp/grupos.csv" "$tmp/segundo.csv"
    python3 -B -I "$c/bordesAislados.py" --tabla "$e/118.csv" --grupos "$tmp/grupos.csv" \
        --bits 373 --bordes 34 --salida "$tmp"
    for nombre in grupos bordes resumen; do
        cmp "$tmp/$nombre.csv" "$d/$nombre.csv"
    done
else
    echo "Uso: bash comprobarAisladas.sh datos | formal" >&2
    exit 2
fi
echo "Control de los ceros aislados completo para $1"
