#!/usr/bin/env bash
# Se admite como argumento la tabla de 16 del control completo de la fase 3.
set -euo pipefail
export LC_ALL=C
a=$(cd "$(dirname "$0")" && pwd)
z=$(cd "$a/../../zorro20261213" && pwd)
d="$z/cruce20261218"
c="$d/control"
b=$(mktemp -d)
trap 'rm -rf -- "$b"' EXIT
opcion=()
if [[ "${1:-}" == --unos ]]; then
    opcion+=(-DUNOS)
    shift
fi
if [[ $# -eq 1 ]]; then
    ln -s "$(realpath "$1")" "$b/m16.txt"
elif [[ $# -ne 0 ]]; then
    exit 1
fi
cd "$b"
cpp=(g++ -O3 -std=c++17 -I. "${opcion[@]}")
if [[ ! -f m16.txt ]]; then
    "${cpp[@]}" "$c/marcas16.cpp" -o paso16
    ./paso16 "$z/padres_tres_20261215.txt" m16.txt 7 6800 >&2
fi
grep '  m16.txt$' "$d/evidencia/equipos.sha256" | sha256sum -c - >&2
for fuente in marcas30 contrastar30; do
    sed '/^int main/,$d' "$c/$fuente.cpp" > "$fuente.hpp"
done
"${cpp[@]}" -DPLANTILLAS "$a/ciudad30.cpp" -o uno
"${cpp[@]}" "$a/ciudad30.cpp" -o dos
./uno m16.txt > a.csv
./dos m16.txt > b.csv
diff -u a.csv b.csv >&2
cat a.csv
