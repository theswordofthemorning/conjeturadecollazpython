#!/bin/sh
# Consultas generadas por control_persistencia.py preparar.
set -eu
if [ "$#" != 3 ]; then echo "uso: sh medir_marcas.sh directorio h_inicial h_final" >&2; exit 2; fi
cd "$(dirname "$0")"
R=$1
inicio=$2
fin=$3
case "$R" in /*) ;; *) echo "se requiere una ruta absoluta de salida" >&2; exit 2;; esac
[ "$inicio" -ge 13 ] && [ "$inicio" -lt "$fin" ] && [ "$fin" -le 21 ] || exit 2
sed '/^int main(/,$d' sumideros.cpp > "$R/sumideros.hpp"
g++ -I "$R" -std=c++17 -O3 -Wall -Wextra -Wpedantic -Wconversion -Werror marcas_persistencia.cpp -o "$R/marcas"
h=$inicio
while [ "$h" -le "$fin" ]
do
    for H in $((6*h/5)) $((6*h/5+5))
    do
        "$R/marcas" "$h" "$H" < "$R/fuentes$h" > "$R/faltan${h}_$H"
        wc -l "$R/faltan${h}_$H"
    done
    h=$((h+1))
done
