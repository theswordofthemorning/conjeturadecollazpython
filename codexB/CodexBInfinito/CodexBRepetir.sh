#!/usr/bin/env bash
# Codex B. Repite la cota de 14 tritos y su continuación sin límite.
set -euo pipefail
if [[ $# != 1 ]]; then
    echo "Uso: bash CodexBRepetir.sh carpeta_local_nueva" >&2
    exit 2
fi
src=$(cd "$(dirname "$0")" && pwd)
bash "$src/../CodexBGlobal/CodexBReplicar.sh" "$1"
cd "$1"
for prog in Tablas Parejas Altas Contraste; do
    g++ -O3 -std=c++17 -Wall -Wextra -Werror "$src/CodexB$prog.cpp" -lgmpxx -lgmp -o "$prog"
done
./Tablas
./Parejas > CodexBParejas.txt
./Contraste 0 > parejas2.txt
cmp CodexBParejas.txt parejas2.txt
for a in 1 4 5 7 8; do
    ./Altas "$a" > "altas$a"
    ./Contraste "$a" > "compara$a"
    cmp "altas$a" "compara$a"
done
cat altas{1,4,5,7,8} > CodexBAltas.txt
python3 -B -I "$src/CodexBInfinito.py" | tee CodexBInfCotas.txt
python3 -B -I "$src/CodexBCruces.py"
for f in Parejas Altas Cruces InfCotas Fracciones; do
    cmp "CodexB$f.txt" "$src/CodexB$f.txt"
done
sha256sum --check "$src/CodexBHuellas.txt"
echo "Reproducción de los cinco padres a todas las precisiones completada"
