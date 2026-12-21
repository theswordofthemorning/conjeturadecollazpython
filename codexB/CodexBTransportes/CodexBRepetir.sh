#!/usr/bin/env bash
set -euo pipefail
if test "$#" != 2; then
    echo "Uso: bash CodexBRepetir.sh LABORATORIO TEMPORAL_LOCAL" >&2
    exit 2
fi
dir="$(cd "$(dirname "$0")" && pwd)"
origen="$1/depuracion/zorro20261213/padres_tres_20261215.txt"
temporal="$(mktemp -d "$2/CodexBTransportes_XXXXXXXX")"
trap 'rm -rf -- "$temporal"' EXIT
cp "$origen" "$temporal/padres.txt"
cd "$temporal"
python3 -I -B "$dir/CodexBOcho.py" padres.txt --tabla inversa >ocho
python3 -I -B "$dir/CodexBAdelante.py" padres.txt --tabla directa >adelante
cmp inversa directa
cmp ocho "$dir/CodexBOcho.txt"
cmp adelante "$dir/CodexBAdelante.txt"
g++ -O3 -std=c++17 -Wall -Wextra -Werror "$dir/CodexBSiete.cpp" -o censo
./censo padres.txt >siete
python3 -I -B "$dir/CodexBPalabras.py" padres.txt >palabras
cmp siete palabras
cmp siete "$dir/CodexBSiete.txt"
sha256sum padres.txt inversa siete
