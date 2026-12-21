#!/usr/bin/env bash
# Codex B. Las rutas de salida corresponden exclusivamente a la máquina de cálculo.
set -euo pipefail
export LC_ALL=C.UTF-8
if [[ $# -lt 4 || $# -gt 5 ]];then
    echo "Uso: bash CodexBRepetirIntermedia.sh laboratorio vecino treintayseis salida_local_nueva [tablas_locales]" >&2
    exit 2
fi
c=$(cd "$(dirname "$0")" && pwd)
lab=$(realpath "$1")
v=$(realpath "$2")
s=$(realpath "$3")
p="$lab/codexB/CodexBPrecision"
q="$lab/codexB/CodexBQuince"
if [[ $# == 5 ]];then cache=$(realpath "$5");fi
mkdir -- "$4"
cd "$4"
python3 -I -B "$c/CodexBMotores15.py" "$q"
sed -e "s/palabras\[16\]/palabras[17]/" -e "s/k>=10\&\&k<=13/k>=10\&\&k<=15/" "$s/control/palabrasSigno.cpp" >palabrasSigno.cpp
compilar_intermedia_b() {
    g++ -std=c++17 -O3 -march=native -Wall -Wextra -Werror -Wno-unused-function -fopenmp -I. -I"$p" -I"$s/control" "$@" -lgmpxx -lgmp
}
compilar_intermedia_b "$c/CodexBIntermedia.cpp" -o normal
compilar_intermedia_b "$c/CodexBIntermediaB.cpp" -o fisica
compilar_intermedia_b "$c/CodexBColumnas.cpp" -o columnas
compilar_intermedia_b "$c/CodexBOrden49.cpp" -o orden49
if [[ $# == 4 ]];then
    ./normal 15 5 36 "$v/pares" "$v/vueltaUno" nuevo15_
    ./fisica 5 "$v/pares" "$v/vueltaDos" capa49 >nuevoB36
else
    for f in nuevo15_34 nuevo15_36 nuevoB36 capa49;do ln -s "$cache/$f" "$f";done
fi
cmp nuevo15_36 nuevoB36
mkdir mixta
python3 -I -B "$c/CodexBMezcla.py" --corte "$s" --primera "$s/prefijos" --segunda nuevo15_36 --previo "$s/detalle" --salida mixta | tee mixta/resultado
./columnas "$s/contraste36" nuevoB36 "$s/claves" mixta/prefijos "$s/tb" >mixta/control
cut -d, -f1,2,4 mixta/saldo.csv |cmp - mixta/control
cmp mixta/resultado "$c/CodexBMezcla.txt"
cmp mixta/union.csv "$c/CodexBUnionIntermedia.csv"
cmp mixta/saldo.csv "$c/CodexBSaldoIntermedia.csv"
./orden49 capa49 | sha256sum | cmp - "$c/CodexBHuella49.txt"
sha256sum --check "$c/CodexBHuellas.txt"
