#!/usr/bin/env bash
# Codex B. Reproduce las 8018 verificaciones en una carpeta nueva del HP.
set -euo pipefail
if [[ $# != 3 || ! "$2" =~ ^[1-9]$ ]]; then
    echo "Uso: bash CodexBRepite.sh laboratorio hilos carpeta_local" >&2
    exit 2
fi
d=$(cd "$(dirname "$0")" && pwd)
lab=$(realpath "$1")
f="$lab/depuracion/fase4_20261218"
m="$d/../CodexBMargen"
c="$d/../CodexBCola"
hilos=$2
mkdir -- "$3"
cd "$3"
python3 -B -I "$d/CodexBEntradas.py" --evidencia "$f/evidencia" --cola "$c" --margen "$m" --salida entradas
python3 -B -I "$d/CodexBAmpliar.py" --entradas entradas --cola "$c" --salida ampliadas --columnas CodexBColumnas.csv
cmp CodexBColumnas.csv "$d/CodexBColumnas.csv"
python3 -B -I "$d/CodexBAudita.py" --control "$f/control" --evidencia "$f/evidencia" --cola "$c" --margen "$m" \
    --columnas CodexBColumnas.csv --ampliadas ampliadas
for motor in Centros Rachas; do
    g++ -std=c++17 -O3 -Wall -Wextra -Werror -fopenmp "$d/CodexB$motor.cpp" -lgmpxx -lgmp -o "$motor"
done
python3 -B -I "$d/CodexBBordes.py" --motor ./Centros --temporal . | tee CodexBBordes.txt
cmp CodexBBordes.txt "$d/CodexBBordes.txt"
./Centros "$hilos" 8 ampliadas > CodexBReservas.csv
./Rachas "$hilos" 8 ampliadas > rachas.csv
cmp rachas.csv CodexBReservas.csv
cmp CodexBReservas.csv "$d/CodexBReservas.csv"
python3 -B -I "$d/CodexBCoste.py" --columnas CodexBColumnas.csv --centros CodexBReservas.csv \
    --contraste rachas.csv --perfil "$f/evidencia/salidas/salidas.csv" | tee CodexBCoste.txt
cmp CodexBCoste.txt "$d/CodexBCoste.txt"
echo "Todas las comprobaciones coinciden"
