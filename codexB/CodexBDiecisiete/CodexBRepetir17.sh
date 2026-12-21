#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 ]];then
    echo "Uso: bash CodexBRepetir17.sh salida_local_nueva" >&2
    exit 2
fi
c=$(cd "$(dirname "$0")" && pwd)
mkdir -- "$1"
cd "$1"
mkdir salida
for f in VerAnclas VerTritos17;do
    g++ -std=c++17 -O3 -march=native -fopenmp -Wall -Wextra -Werror "$c/CodexB$f.cpp" -o "$f"
done
python3 -I -B "$c/CodexBAnclas.py" 16 > candidatos
./VerAnclas 16 >inversa
cmp candidatos inversa
wc -l inversa
python3 -I -B "$c/CodexBDiecisiete.py" --tritos 16 --corte 16 --pasos 290 --datos candidatos --salida salida
./VerTritos17 16 2 inversa salida/vetos
python3 -I -B "$c/CodexBSegunda17.py" --datos inversa --salida salida
cmp salida/cotas.csv "$c/CodexBCotas17.csv"
cmp salida/capas.csv "$c/CodexBCapas17.csv"
sha256sum -c "$c/CodexBHuellas17.txt"
