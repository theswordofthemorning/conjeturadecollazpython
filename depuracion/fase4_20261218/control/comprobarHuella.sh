#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
e="$base/evidencia"
c="$base/control"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
if (($# != 1)) || ! [[ "$1" =~ ^([1-9]|1[012])$ ]]; then
    echo "Indicar el número de hilos entre 1 y 12" >&2
    exit 2
fi

for programa in primeraHuella gananciaHuella repasoHuella; do
    g++ -O3 -std=c++17 -Werror -Wall -Wextra -fopenmp "$c/$programa.cpp" -o "$programa"
done
python3 -B -I "$c/hijosHuella.py" --pares 24 > arbol
./primeraHuella 24 > directo
cmp arbol directo
sha256sum arbol | cut -c1-64 > marcas.sha256
cmp marcas.sha256 "$e/marcas.sha256"

op=(--tritos 10 --pares 16 --unidad 1000000000000)
python3 -B -I "$c/redondeosHuella.py" "${op[@]}" --corte 768 > piso
python3 -B -I "$c/cuadradosHuella.py" "${op[@]}" --corte 768 > techo
cmp piso techo
echo "Marcas y redondeos coincidentes"
./gananciaHuella "$1" < piso > estados
./repasoHuella "$1" < techo > control
cmp estados control
sha256sum estados | cut -c1-64 > ganancias.sha256
cmp ganancias.sha256 "$e/ganancias.sha256"
echo "Cotas por destino coincidentes"
python3 -B -I "$c/medirHuella.py" "${op[@]}" --tope 24 --tabla estados --marcas arbol \
    --padres 65535 262143 327679 458751 524287 > salida
python3 -B -I "$c/integrarHuella.py" "${op[@]}" --tope 24 --valores control --puntos directo \
    --resumen salida
cmp salida "$e/huellas.csv"
echo "Intervalos comprobados en los cinco padres"
