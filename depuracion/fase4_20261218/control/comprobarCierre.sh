#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
if (($# != 1)) || ! [[ "$1" =~ ^([1-9]|1[012])$ ]]; then
    echo "Indicar un número de hilos entre 1 y 12" >&2
    exit 2
fi
hilos=$1
base=$(cd "$(dirname "$0")/.." && pwd)
e="$base/evidencia"
c="$base/control"
padres="$base/../zorro20261213/padres_tres_20261215.txt"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
python3 -B -I "$c/umbralesAltura.py" --tritos 10 --vecino "$base/lean/TablaVecino.lean" \
    --salida aristas > inversas
for fuente in iguales34 dosMitades34 cierreAltura cotejarCierre; do
    g++ -std=c++17 -O3 -Wall -Wextra -Werror -fopenmp "$c/$fuente.cpp" -o "$fuente"
done
./iguales34 "$hilos" "$padres" pares1
./dosMitades34 aristas "$padres" pares2 < inversas
cmp pares1 pares2
sha256sum pares1 | cut -c1-64 > huella
cmp huella "$e/pares34.sha256"
echo "Coinciden los pares a fecha 34"
./cierreAltura "$hilos" aristas "$padres" salidas pares1 saldo1 > alturas1
./cotejarCierre "$hilos" aristas "$padres" pares2 saldo2 < inversas > alturas2
cmp alturas1 alturas2
cmp alturas2 "$e/extremosAltura.csv"
cmp salidas "$e/salidasAltura.csv"
cmp saldo1 saldo2
cmp saldo2 "$e/saldo34.csv"
python3 -B -I "$c/unirCierre.py" --evidencia "$e" --padres "$padres" --cifras 14 > union
cmp union "$e/unionCierre.csv"
echo "Coinciden los extremos, los descuentos y la unión de los 6800 padres"
