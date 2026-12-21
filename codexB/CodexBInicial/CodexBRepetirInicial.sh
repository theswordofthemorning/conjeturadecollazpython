#!/usr/bin/env bash
# Codex B. El laboratorio y las tres reproducciones previas son de sólo lectura.
set -euo pipefail
export LC_ALL=C.UTF-8
if [[ $# != 5 ]]; then
    echo 'Uso: bash CodexBRepetirInicial.sh laboratorio vecino cinco todos salida_local_nueva' >&2
    exit 2
fi
lab=$(realpath "$1")
d=$(realpath "$2")
p=$(realpath "$3")
j=$(realpath "$4")
f="$lab/depuracion/fase4_20261218"
e="$f/evidencia"
c=$(cd "$(dirname "$0")" && pwd)
q="$c/../CodexBPrecision"
mkdir -- "$5"
cd "$5"
compilar_inicial_b() {
    g++ -std=c++17 -O3 -march=native -fopenmp -Wall -Wextra -Werror -Wno-unused-function "$@"
}
(cd "$j" && sha256sum --check --quiet "$q/CodexBHuellasTodos.txt")
sha256sum "$p/tb14" | cut -d' ' -f1 | cmp - <(awk '$2=="tb14"{print $1}' "$q/CodexBHuellas14.txt")
mkdir ramas
cp "$f"/control/{contarRamas,semillasRamas,progresionRamas}.cpp ramas/
compilar_inicial_b ramas/contarRamas.cpp -o contarRamas
./contarRamas "$j/padres" "$e/sociosMinimos.csv" 2 >columnas
sha256sum columnas | cut -d' ' -f1 | cmp - "$e/ramas/columnas.sha256"
compilar_inicial_b -I"$j/insumos" "$c/CodexBTablaNormal.cpp" -o normal
compilar_inicial_b -I"$j/insumos" "$c/CodexBTabla34.cpp" -o fisica
./normal 2 "$p/tb14" base14
./fisica 2 "$p/tb14" base14b
cmp base14 base14b
compilar_inicial_b -I"$j/control" "$c/CodexBTemprana.cpp" -o temprano
for k in 10 14 15; do
    ./temprano "$k" 2 "$e/avisos.csv" "$d/pares" base14 14 1 >"breve$k"
    python3 -B -I "$c/CodexBTemprana.py" "$k" "$e" "$d/pares" base14b "$j/control" >"breve${k}B"
    cmp "breve$k" "breve${k}B"
    mkdir "c$k"
    python3 -B -I "$c/CodexBMejor.py" --previo "$j/J23_14/detalle" --columnas columnas --breve "breve$k" --salida "c$k" | tee "c$k/resumen"
    python3 -B -I "$c/CodexBVeto.py" --entrada "$p/v14" --salida "nuevo$k" --tablas "$j/control" --fecha 34 --k "$k"
    if [[ $k == 10 ]]; then
        cmp "$p/v14" nuevo10
    else
        python3 -B -I "$c/CodexBPeso.py" --antes "$p/v14" --despues "nuevo$k" --clases "$d/clases34" --columnas "$d/ternA34" --cinco "$p/CodexBCinco14.csv" --salida "ganancia$k.csv" --fecha 34 >"ganancia$k.txt"
    fi
done
cmp c10/detalle "$j/J23_14/detalle"
cmp c15/resumen "$c/CodexBInicial.txt"
cmp c15/union.csv "$c/CodexBUnion.csv"
cmp breve15 "$c/CodexBDiez.txt"
cmp ganancia15.txt "$c/CodexBSinEfecto.txt"
sha256sum --check "$c/CodexBHuellas.txt"
