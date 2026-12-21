#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
e="$base/evidencia"
c="$base/control"
p="$base/../zorro20261213/padres_tres_20261215.txt"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
if (($# != 1)) || ! [[ "$1" =~ ^([1-9]|1[012])$ ]]; then
    echo "Indicar el número de hilos entre 1 y 12" >&2
    exit 2
fi
tail -n +2 "$e/doble.csv" | cut -d, -f1-6 | tr , ' ' > casos
for nombre in filtrarDos progresionesDos; do
    g++ -std=c++17 -Wall -Wextra -Werror -O3 -fopenmp "$c/$nombre.cpp" -o "$nombre"
    "./$nombre" "$1" < casos > "$nombre.csv"
done
cmp filtrarDos.csv progresionesDos.csv
sha256sum filtrarDos.csv | cut -c1-64 > minimos.sha256
cmp minimos.sha256 "$e/minimosDos.sha256"
python3 -B -I "$c/dosPorPadre.py" --padres "$p" --tabla "$e/doble.csv" \
    --minimos filtrarDos.csv > resumen.csv
cmp resumen.csv "$e/recuentoDos.csv"
echo "6800 mínimos, socios, clases y márgenes verificados"
