#!/usr/bin/env bash
# Codex B. Control rápido sobre los resultados o recomputación en el HP.
set -euo pipefail
if [[ $# != 1 && $# != 2 ]];then
    echo "Uso: bash CodexBRepetir.sh destino_nuevo_local [recalcular]" >&2
    exit 2
fi
c=$(cd "$(dirname "$0")" && pwd)
mkdir -- "$1"
cd "$1"
if [[ $# == 2 ]];then
    test "$2" = recalcular
    g++ -O3 -std=c++17 -Wall -Wextra -Werror -fopenmp "$c/CodexBExtremos.cpp" -o negativos
    g++ -O3 -std=c++17 -Wall -Wextra -Werror -fopenmp "$c/CodexBPesos.cpp" -o positivos
    ./negativos 100000001 153 5 >CodexBExtremos.csv 2>CodexBExtremos.txt
    ./positivos 224 153 4103433 5 >CodexBPeso224.csv
    ./positivos 239 153 9371 5 >CodexBPeso239.csv
    ./positivos 223 153 6155149 5 >CodexBPeso223.csv
else
    cp "$c"/CodexBExtremos.{csv,txt} "$c"/CodexBPeso{224,239,223}.csv .
fi
python3 -I -B "$c/CodexBFronteras.py" . CodexBFronteras.csv |tee CodexBRevision.txt
sha256sum -c "$c/CodexBHuellas.txt"
