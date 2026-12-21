#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
d="$base/evidencia/cimas"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

if [[ "$#" == 1 && "$1" == formal ]]; then
    export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
    python3 -B -I "$c/formalCimas.py" --destino "$tmp/lean" > "$tmp/axiomas.txt"
    cmp "$tmp/axiomas.txt" "$d/axiomas.txt"
elif [[ "$#" == 1 && "$1" == datos ]]; then
    for b in 1 27 78; do
        for u in 1 15 9232; do
            python3 -B -I "$c/cimasPrecio.py" --tope "$b" --altura "$u" \
                --salida "$tmp/bordes.csv" > /dev/null
        done
    done
    python3 -B -I "$c/cimasPrecio.py" --tope 524288 --altura 281474976710656 \
        --salida "$tmp/minimos.csv"
    cmp "$d/minimos.csv" "$tmp/minimos.csv"
else
    echo "Uso: bash comprobarCimas.sh formal | datos" >&2
    exit 2
fi
echo "Cimas de precio comprobadas para $1"
