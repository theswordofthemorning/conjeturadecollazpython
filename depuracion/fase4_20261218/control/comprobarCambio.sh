#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
cd "$base"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
e=evidencia/cambio
python3 -B -I control/pilotoCambio.py --destino "$tmp/datos"
for f in ejemplos cambios; do
    cmp "$tmp/datos/$f.csv" "$e/$f.csv"
done
python3 -B -I control/formalCambio.py --destino "$tmp/formal" > "$tmp/axiomas.txt"
cmp "$tmp/axiomas.txt" "$e/axiomas.txt"
echo "Relojes, intercambios, axiomas y núcleo OK"
