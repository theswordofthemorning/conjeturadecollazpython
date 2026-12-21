#!/usr/bin/env bash
# Codex B. Nuevos casos de F4-274 y el que alcanza 687 en F4-275.
set -euo pipefail
if [[ $# != 3 || ! "$2" =~ ^[1-9]$ ]]; then
    echo "Uso: bash CodexBComprobar.sh laboratorio hilos carpeta_local" >&2
    exit 2
fi
d=$(cd "$(dirname "$0")" && pwd)
lab=$(realpath "$1")
f="$lab/depuracion/fase4_20261218"
c="$d/../CodexBCentros"
hilos=$2
mkdir -- "$3"
cd "$3"
python3 -B -I "$d/CodexBPlazo.py" --evidencia "$f/evidencia" --centros "$c" --cola "$d/../CodexBCola" \
    --salida ampliadas --columnas CodexBAmpliadas.csv
cmp CodexBAmpliadas.csv "$d/CodexBAmpliadas.csv"
python3 -B -I "$d/CodexBConfirma.py" --control "$f/control" --evidencia "$f/evidencia" --centros "$c" \
    --ampliadas ampliadas --columnas CodexBAmpliadas.csv
for motor in Centros Rachas; do
    g++ -std=c++17 -O3 -Wall -Wextra -Werror -fopenmp "$c/CodexB$motor.cpp" -lgmpxx -lgmp -o "$motor"
done
./Centros "$hilos" 8 ampliadas > CodexBConteo.csv
./Rachas "$hilos" 8 ampliadas > alternativa.csv
cmp CodexBConteo.csv "$d/CodexBConteo.csv"
cmp CodexBConteo.csv alternativa.csv
python3 -B -I "$d/CodexBModula.py" --columnas CodexBAmpliadas.csv --centros CodexBConteo.csv --contraste alternativa.csv | tee CodexBModula.txt
cmp CodexBModula.txt "$d/CodexBModula.txt"
