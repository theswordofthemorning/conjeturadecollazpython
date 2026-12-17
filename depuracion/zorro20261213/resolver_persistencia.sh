#!/bin/sh
# Ejecutar después de medir_persistencia.sh con las alturas de 13 a 21.
set -eu
if [ "$#" != 2 ]; then echo "uso: sh resolver_persistencia.sh datos salida" >&2; exit 2; fi
cd "$(dirname "$0")"
R=$1
case "$R" in /*) ;; *) exit 2;; esac
case "$2" in /*) ;; *) exit 2;; esac
python3 -B control_persistencia.py preparar "$R" "$2"
sh medir_marcas.sh "$R" 13 21
for programa in umbral_marcas contraste_marcas
do
    g++ -std=c++17 -Wall -Wextra -Wpedantic -Wconversion -Werror -O3 "$programa.cpp" -o "$R/$programa"
done
resolver() {
    "$R/umbral_marcas" 21 < "$R/$1" > "$R/$2"
    "$R/contraste_marcas" "$R/$1" "$R/$2"
}
resolver cadenas solucion
resolver otras sin_elegido
python3 -B control_persistencia.py medir "$R" "$2"
