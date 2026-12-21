#!/usr/bin/env bash
# Codex B. Toma los dos directorios locales del cruce de precisión 14.
set -euo pipefail
export LC_ALL=C.UTF-8
if [[ $# != 3 ]];then
    echo 'Uso: bash CodexBRepetir.sh cinco todos salida_local_nueva' >&2
    exit 2
fi
p=$(realpath "$1")
t=$(realpath "$2")
c=$(cd "$(dirname "$0")" && pwd)
mkdir -- "$3"
cd "$3"
op=("$t/padres" "$t/J23_14/prefijos" "$p/v14")
for f in "${op[@]}"; do sha256sum "$f"|cut -d' ' -f1; done|cmp - "$c/CodexBHuellas.txt"
g++ -std=c++17 -O3 -march=native -Wall -Wextra -Werror "$c/CodexBDos.cpp" -o dos
./dos "${op[@]}" >a.csv 2>pares
python3 -B -I "$c/CodexBAfin.py" "${op[@]}" >b.csv
cmp a.csv b.csv
cmp a.csv "$c/CodexBGrupos.csv"
cmp pares "$c/CodexBPares.txt"
awk -F, 'NR>1&&$3==$4&&!ok[$1]++' a.csv
