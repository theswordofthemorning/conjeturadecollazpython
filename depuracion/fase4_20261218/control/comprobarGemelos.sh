#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
cd "$base"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 -B -I control/intervalosGemelos.py --destino "$tmp/controles.csv"
python3 -B -I control/formalGemelos.py --destino "$tmp/lean" > "$tmp/axiomas.txt"
for f in controles.csv axiomas.txt; do cmp "evidencia/gemelos/$f" "$tmp/$f"; done
echo "Intervalos, cortes y tritos OK"
