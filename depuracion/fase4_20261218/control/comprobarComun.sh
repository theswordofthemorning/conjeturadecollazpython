#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
e="$base/evidencia"
c="$base/control"
d="$e/comun"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
if [[ "$#" == 1 && "$1" == formal ]]; then
    export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
    python3 -B -I "$c/formalComun.py" --destino "$tmp/lean" > "$tmp/axiomas.txt"
    cmp "$tmp/axiomas.txt" "$d/axiomas.txt"
elif [[ "$#" == 1 && "$1" == datos ]]; then
    op=(--largos 1 2 4 8 16 32 64 128 256 373 --umbral 3 --desplazamiento 4 --final 6)
    python3 -B -I "$c/momentoInverso.py" "${op[@]}" --salida "$tmp/inverso.csv"
    python3 -B -I "$c/momentoDirecto.py" "${op[@]}" --literal 16 --salida "$tmp/directo.csv"
    cmp "$tmp/inverso.csv" "$tmp/directo.csv"
    cmp "$d/momentos.csv" "$tmp/directo.csv"
    python3 -B -I "$c/momentosAltos.py" --momentos "$tmp/directo.csv" --umbral 3 \
        --literal 16 --orden 7 --salida "$tmp/altos.csv"
    cmp "$d/altos.csv" "$tmp/altos.csv"
    python3 -B -I "$c/comunTernario.py" --evidencia "$e" --momentos "$tmp/inverso.csv" \
        --resumen "$tmp/resumen.csv"
    cmp "$tmp/resumen.csv" "$d/resumen.csv"
else
    echo "Uso: bash comprobarComun.sh datos | formal" >&2
    exit 2
fi
echo "Control del cálculo común completo para $1"
