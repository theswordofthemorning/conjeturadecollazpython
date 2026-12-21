#!/usr/bin/env bash
# Cinco filas del cálculo de los cortes 16 y 30. No se regenera el censo completo.
set -euo pipefail
export LC_ALL=C
a=$(cd "$(dirname "$0")" && pwd)
z=$(cd "$a/../../zorro20261213" && pwd)
c="$z/cruce20261218/control"
b=$(mktemp -d)
trap 'rm -rf -- "$b"' EXIT
cd "$b"
awk '$1%65536==15775' "$z/padres_tres_20261215.txt" > cinco
test "$(wc -l <cinco)" = 5
awk '$1%65536!=15775' "$z/padres_tres_20261215.txt" > otros
cat cinco otros > lista
cpp=(g++ -O3 -std=c++17 -I.)
"${cpp[@]}" "$c/marcas16.cpp" -o paso16
./paso16 lista m16.txt 7 5
sed '/^int main/,$d' "$z/visitas_tres.cpp" > inversion.hpp
# Sólo cambia el número de filas exigido al final del segundo verificador.
sed 's/k==6800/k==5/' "$c/contrastar16.cpp" > filas.cpp
"${cpp[@]}" filas.cpp -o filas
./filas cinco m16.txt 7 >&2
for fuente in marcas30 contrastar30; do
    sed '/^int main/,$d' "$c/$fuente.cpp" > "$fuente.hpp"
done
"${cpp[@]}" -DBLOQUES "$a/cortes.cpp" -o bloque
"${cpp[@]}" "$a/cortes.cpp" -o uno
./bloque m16.txt > a.csv
./uno m16.txt > b.csv
diff -u a.csv b.csv >&2
cat a.csv
