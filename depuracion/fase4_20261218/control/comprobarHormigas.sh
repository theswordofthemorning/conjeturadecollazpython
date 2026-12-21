#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
if (($# != 2)) || ! [[ "$2" =~ ^[1-6]$ ]]; then
    echo 'Uso: bash comprobarHormigas.sh datos|formal|muestra hilos' >&2
    exit 2
fi
modo=$1
hilos=$2
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
e="$base/evidencia"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
compilar_hormigas() {
    g++ -std=c++17 -O3 -Wall -Wextra -Werror "$c/$1.cpp" -o "$1"
}
if [[ "$modo" == datos || "$modo" == formal ]]; then
    compilar_hormigas reglaHormigas
    ./reglaHormigas 1 5 17 6 600 quinto > qdatos
fi
case "$modo" in
    datos)
        compilar_hormigas finalHormigas
        ./reglaHormigas 1 4 5 3 600 piloto > entrada
        ./reglaHormigas 3 16 20 12 1100 tramo > tdatos
        ./finalHormigas 18 6 23 remate > fdatos
        python3 -B -I "$c/cotejarHormigas.py" --quinto quinto --final remate --largo tramo > controles
        cat entrada qdatos fdatos tdatos controles > informe
        cmp informe "$e/reglaHormigas.txt"
        python3 -B -I "$c/vecinoForzado.py" --quinto quinto --final remate censo \
            --evidencia "$e" --salida vecinos.csv > vecinos.txt
        cmp vecinos.csv "$e/vecinosForzados.csv"
        cmp vecinos.txt "$e/vecinosForzados.txt"
        ;;
    formal)
        python3 -B -I "$c/formalHormigas.py" --destino filas --quinto quinto --trabajos "$hilos" > control
        cmp control "$e/hormigasAxiomas.txt"
        ;;
    muestra)
        python3 -B -I "$c/formalMuestra.py" --destino muestra --tabla "$e/vecinosForzados.csv" \
            --minimos "$e/minimos373.csv" --trabajos "$hilos" > control
        cmp control "$e/muestraAxiomas.txt"
        ;;
    *) echo 'Modo desconocido' >&2; exit 2;;
esac
echo "Control terminado para $modo"
