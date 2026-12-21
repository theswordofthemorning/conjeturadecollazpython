#!/usr/bin/env bash
# Codex B. Laboratorio sólo para lectura. Cálculo en un directorio local nuevo.
set -euo pipefail
export LC_ALL=C.UTF-8
if [[ $# != 4 || ! "$2" =~ ^[1-5]$ ]]; then
    echo 'Uso: bash CodexBRepetirCinco.sh laboratorio hilos datos_de_CodexBVecino salida_local_nueva' >&2
    exit 2
fi
lab=$(realpath "$1")
h=$2
d=$(realpath "$3")
c=$(cd "$(dirname "$0")" && pwd)
v="$c/../CodexBVecino"
f="$lab/depuracion/fase4_20261218"
e="$f/evidencia"
mkdir "$4"
cd "$4"
compilar_precision_b() {
    g++ -std=c++17 -O3 -march=native -fopenmp -Wall -Wextra -Werror -Wno-unused-function "$@"
}
(cd "$d" && sha256sum --check --quiet "$v/CodexBHuellasFrontera.txt" && sha256sum --check --quiet "$v/CodexBHuellas300p.txt")
for a in clases34 ternA34; do
    sha256sum "$d/$a"|cut -d' ' -f1|cmp - "$e/corte34/$a.sha256"
done
python3 -B -I "$c/CodexBPreparar.py" "$f/control" control
compilar_precision_b "$c/CodexBCompacta.cpp" -o compacta
compilar_precision_b -Icontrol "$c/CodexBFisica.cpp" -o fisica
./compacta 13 12 "$h" fr13 tb13
cmp tb13 "$d/tabla68A"
cmp fr13 "$d/frontera69A"
./compacta 14 13 "$h" fr14 tb14
./fisica "$h" fr14B tb14B
cmp tb14 tb14B
cmp fr14 fr14B
sha256sum --check "$c/CodexBHuellas14.txt"
compilar_precision_b -I"$d/control" "$v/CodexBRetorno.cpp" -o vuelta
compilar_precision_b -I"$d/control" -DCONTRASTE "$v/CodexBRetorno.cpp" -o contraste
./vuelta "$h" 34 "$d/aristas" fr14 "$d/pares" "$d/vueltaUno" "$v/CodexB300.txt" < "$d/inversas" > v14
cmp control68 tb14
./contraste "$h" 34 "$d/aristas" fr14B "$d/pares" "$d/vueltaDos" "$v/CodexB300.txt" < "$d/inversas" > v14b
cmp control68 tb14B
cmp v14 v14b
python3 -B -I "$c/CodexBCinco.py" --vecino "$v" --entradas "$d" --evidencia "$e" --nueva v14 \
    --saldo CodexBCinco14.csv --union CodexBUnionCinco14.csv > CodexBCinco14.txt
sha256sum --check "$c/CodexBHuellasCinco.txt"
for p in CodexBCinco14.csv CodexBUnionCinco14.csv CodexBCinco14.txt; do cmp "$p" "$c/$p"; done
cat CodexBCinco14.txt
