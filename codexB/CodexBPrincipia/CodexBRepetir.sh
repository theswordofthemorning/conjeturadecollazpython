#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 ]];then
    echo "Uso: bash CodexBRepetir.sh salida_local_nueva" >&2
    exit 2
fi
c=$(cd "$(dirname "$0")" && pwd)
mkdir -- "$1"
cd "$1"
mkdir calculo
for f in Reflejos VerTritos ;do
    g++ -std=c++17 -march=native -O3 -Wall -Wextra -Werror -fopenmp "$c/CodexB$f.cpp" -o "$f"
done
./Reflejos 26 3 >directas
python3 -I -B "$c/CodexBReversa.py" --corte 26 >inversa
cmp directas inversa
wc -l directas
op=(--corte 26 --tritos 16 --pasos 290 --salida calculo)
python3 -I -B "$c/CodexBPrecios.py" "${op[@]}" --datos directas >calculo/reporte
./VerTritos 16 3 inversa calculo >calculo/verificacion
python3 -I -B "$c/CodexBColaReflejos.py" "${op[@]}" --datos inversa
python3 -I -B "$c/CodexBVentanas.py" --medidas calculo/medidas.csv --salida calculo/ventanas.csv >calculo/ejemplo
cmp calculo/medidas.csv "$c/CodexBMedidas.csv"
cmp calculo/ventanas.csv "$c/CodexBVentanas.csv"
cmp calculo/filas.csv "$c/CodexBFilas.csv"
cat calculo/reporte calculo/verificacion calculo/ejemplo
sha256sum -c "$c/CodexBHuellas.txt"
