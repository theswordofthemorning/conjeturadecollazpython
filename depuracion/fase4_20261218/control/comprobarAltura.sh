#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
e="$base/evidencia"
c="$base/control"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
opciones=(-std=c++17 -O3 -Wall -Wextra -Werror)

derecha() {
    python3 -B -I "$c/clasesDerecha.py" --padres 65535 262143 327679 458751 524287 \
        --cifras 14 --clases directo > derecha.csv
    cmp derecha.csv "$e/derecha.csv"
    g++ "${opciones[@]}" "$c/gananciaDerecha.cpp" -o ganancia
    ./ganancia 14 marcas
    cmp directo marcas
    sha256sum marcas | cut -c1-64 > clases.sha256
    cmp clases.sha256 "$e/clasesDerecha.sha256"
    python3 -B -I "$c/unirDerecha.py" --evidencia "$e" --union derecha.csv \
        --cifras 14 --binario marcas > cruce.csv
    cmp cruce.csv "$e/unionDerecha.csv"
    echo "Las dos salidas coinciden clase por clase"
}

alturas() {
    for fuente in alturaVecino directoAltura; do
        g++ "${opciones[@]}" -fopenmp "$c/$fuente.cpp" -o "$fuente"
    done
    echo "K,junta,final,estados,prefijos,restantes" > alturas.csv
    for k in 1 3 6 8 9 10; do
        python3 -B -I "$c/umbralesAltura.py" --tritos "$k" --vecino "$base/lean/TablaVecino.lean" \
            --salida aristas > inversas
        ./alturaVecino "$k" 68 389 "$hilos" < aristas > mixto
        ./directoAltura aristas 68 389 "$hilos" < inversas > ascendente
        cmp mixto ascendente
        cat ascendente >> alturas.csv
        echo "Cifras de seguimiento comprobadas $k"
    done
    cmp alturas.csv "$e/alturas.csv"
}

union() {
    python3 -B -I "$c/unionAltura.py" --evidencia "$e" --alturas "$e/alturas.csv" \
        --cifras 14 > union.csv
    cmp union.csv "$e/unionAltura.csv"
    echo "Unión de los 6800 padres comprobada"
}

if (($# < 2)) || ! [[ "$1" =~ ^([1-9]|1[012])$ ]]; then
    echo "Indicar número de hilos de 1 a 12 y controles entre derecha, alturas y union" >&2
    exit 2
fi
hilos=$1
shift
for prueba in "$@"; do
    case "$prueba" in
        derecha|alturas|union) "$prueba" ;;
        *) echo "Control desconocido $prueba" >&2; exit 2 ;;
    esac
done
