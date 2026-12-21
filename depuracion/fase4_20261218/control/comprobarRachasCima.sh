#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
cd "$base"
if [[ "$#" != 1 ]] || ! [[ "$1" =~ ^(datos|cimas|pares|colas|ventanas)$ ]]; then
    echo 'Uso: bash comprobarRachasCima.sh datos|cimas|pares|colas|ventanas' >&2
    exit 2
fi
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
e=evidencia/rachasCima
if [[ "$1" == datos ]]; then
    python3 -B -I control/posicionPar.py --tope-columna 80 --fechas 32 64 256 389 440 672 688 1000 \
        --padres ../zorro20261213/padres_tres_20261215.txt --minimos evidencia/minimos373.csv --salida "$tmp"
    for f in cimas.csv pesos.csv pilotos.csv columna.csv; do
        cmp "$tmp/$f" "$e/$f"
    done
elif [[ "$1" == ventanas ]]; then
    python3 -B -I control/dispersionCola.py --energia 8 --medias 5 8 10 12 14 15 \
        --fechas 200 389 440 672 688 1000 --padres 27 65535 110127 262143 287983 \
        --cortes 373 672 --longitudes 10 20 25 --salida "$tmp"
    for f in pulsos.csv medias.csv alturas.csv testigos.csv; do
        cmp "$tmp/$f" "evidencia/dispersion/$f"
    done
else
    archivo="$e/nucleo.txt"
    if [[ "$1" == pares ]]; then archivo=evidencia/dispersion/nucleo.txt; fi
    if [[ "$1" == colas ]]; then archivo=evidencia/dispersion/colas.txt; fi
    python3 -B -I control/formalRachasCima.py --via "$1" --destino "$tmp/nucleo" >"$tmp/salida"
    cmp "$tmp/salida" "$archivo"
fi
echo "Control $1 completo"
