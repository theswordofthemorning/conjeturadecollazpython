#!/bin/sh
# Salida en un directorio de trabajo, alturas inclusivas y suplemento explícito.
set -eu
if [ "$#" != 4 ]; then echo "uso: sh medir_lados_pendientes.sh directorio h_inicial h_final suplemento" >&2; exit 2; fi
cd "$(dirname "$0")"
R=$1
inicio=$2
fin=$3
extra=$4
case "$R" in /*) ;; *) echo "se requiere una ruta absoluta de salida" >&2; exit 2;; esac
[ "$inicio" -ge 1 ] && [ "$inicio" -le "$fin" ] && [ "$fin" -le 21 ] && [ "$extra" -ge 0 ] && [ "$extra" -le 15 ] || exit 2
mkdir -p "$R"
for nombre in sumideros contraste_sumideros
do
    sed '/^int main(/,$d' "$nombre.cpp" > "$R/$nombre.hpp"
done
for nombre in lados_sumideros lados_contraste
do
    g++ -I "$R" -std=c++17 -O3 -Wall -Wextra -Wpedantic -Wconversion -Werror "$nombre.cpp" -o "$R/$nombre"
done
h=$inicio
while [ "$h" -le "$fin" ]
do
    H=$((6*h/5+extra))
    s=${h}_$extra
    "$R/lados_sumideros" "$h" "$H" > "$R/a$s"
    "$R/lados_contraste" "$h" "$H" > "$R/b$s"
    cmp "$R/a$s" "$R/b$s"
    wc -l < "$R/a$s"
    h=$((h+1))
done
