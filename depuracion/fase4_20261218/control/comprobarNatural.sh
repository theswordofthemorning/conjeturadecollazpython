#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
datos="$base/evidencia/natural"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

cruzar() {
    local py=$1 cpp=$2 tope=$3 salida=$4
    python3 -B -I "$c/$py.py" --tope "$tope" --salida "$tmp/a.csv"
    g++ -std=c++17 -O3 -Wall -Wextra -pedantic "$c/$cpp.cpp" -o "$tmp/contraste"
    "$tmp/contraste" "$tope" > "$tmp/b.csv"
    cmp "$tmp/a.csv" "$tmp/b.csv"
    cmp "$tmp/a.csv" "$datos/$salida.csv"
}

if [[ "$#" == 1 && "$1" == formal ]]; then
    export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
    python3 -B -I "$c/formalNatural.py" --destino "$tmp/lean" > "$tmp/axiomas.txt"
    cmp "$tmp/axiomas.txt" "$datos/axiomas.txt"
elif [[ "$#" == 1 && "$1" == datos ]]; then
    cruzar precioNatural contrastarNatural 15 precio
    cruzar ultimosAltos contrastarUltimos 18 ultimos
    cruzar relojesNaturales contrastarRelojes 16 relojes
else
    echo "Uso: bash comprobarNatural.sh datos | formal" >&2
    exit 2
fi
echo "Control de los relojes en intervalos de enteros completo para $1"
