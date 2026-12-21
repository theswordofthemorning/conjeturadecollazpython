#!/usr/bin/env bash
# Los tramos de censo se piden por separado por el coste que tienen.
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
e="$base/evidencia"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"

intervalo() {
    local numero=$1 alto=$2 inicio=$3 programa
    for programa in plazoProducto rachasProducto; do
        if [[ ! -f $programa ]]; then
            g++ -std=c++17 -O3 -fopenmp -Wall -Wextra -Werror "$c/$programa.cpp" -o "$programa"
        fi
        "./$programa" "$alto" "${HILOS:-3}" "$inicio" > "$numero.txt"
        cmp "$numero.txt" "$e/$numero.txt"
        echo "$numero con $programa coincide"
    done
}

cuentas() {
    local programa
    for programa in productoSimple productoAtras; do
        python3 -B -I "$c/$programa.py" --malla 256 --pasos 320 --orden 26 \
            --pisos 103079215104 1649267441664 18446744073709551616 2361183241434822606848 \
            --bajo 1048576 >95.csv
        cmp 95.csv "$e/95.csv"
        echo "95 con $programa coincide"
    done
}

bandas() {
    local metodo
    python3 -B -I "$c/fasesAltas.py" --fases 72000 >98.csv
    cmp 98.csv "$e/98.csv"
    echo "98 con fasesAltas coincide"
    for metodo in vivos fallos; do
        python3 -B -I "$c/fasesAltas.py" --metodo "$metodo" --literal 15 >100.csv
        cmp 100.csv "$e/100.csv"
        echo "100 con $metodo coincide"
    done
}

if (($#==0)); then
    echo "Elegir bajo, alto, cuentas, bandas o formal." >&2
    exit 2
fi
for grupo in "$@"; do
    case "$grupo" in
        bajo) intervalo 94 35 1048576 ;;
        alto) intervalo 96 39 103079215104 ;;
        cuentas|bandas) "$grupo" ;;
        formal) bash "$c/comprobarMayoria.sh" bandas ;;
        *) echo "Control desconocido $grupo" >&2;exit 2 ;;
    esac
done
