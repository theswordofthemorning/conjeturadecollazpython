#!/usr/bin/env bash
# Codex B. Una carpeta local nueva. Sólo lectura en el directorio de fuentes.
set -euo pipefail
if [[ $# != 1 ]]; then
    echo "Uso: bash CodexBReplicar.sh carpeta_local_nueva" >&2
    exit 2
fi
src=$(cd "$(dirname "$0")" && pwd)
mkdir -- "$1"
cd "$1"
cxx=(g++ -std=c++17 -O3 -Wall -Wextra -Werror)
"${cxx[@]}" "$src/CodexBConteos.cpp" -lgmpxx -lgmp -o conteos
"${cxx[@]}" "$src/CodexBColumnas.cpp" -o columnas
mkdir corto
(
  cd corto
  "${cxx[@]}" -DCODEXB_CORTO "$src/CodexBConteos.cpp" -lgmpxx -lgmp -o control
  ./control base > CodexBBase.txt
  ./control signos
  python3 -I -B "$src/CodexBControl.py" 28
)
./conteos base > CodexBBase.txt
./conteos signos
for a in 1 4 5 7 8; do
    ./columnas "$a" > "CodexBCol$a.txt"
done
python3 -I -B "$src/CodexBSaldo.py" | tee CodexBCotas.txt
python3 -I -B "$src/CodexBControl.py" 389
cmp "$src/CodexBCotas.txt" CodexBCotas.txt
cmp "$src/CodexBRacionales.txt" CodexBRacionales.txt
cmp "$src/CodexBBase.txt" CodexBBase.txt
sha256sum --check "$src/CodexBHuellas.txt"
echo "Reproducción completa"
