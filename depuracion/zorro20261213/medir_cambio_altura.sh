#!/bin/sh
set -eu
if [ "$#" != 3 ]; then echo "uso: sh medir_cambio_altura.sh directorio h_inicial h_final" >&2; exit 2; fi
cd "$(dirname "$0")"
destino=$1
case "$destino" in /*) ;; *) exit 2;; esac
[ "$2" -ge 13 ] && [ "$2" -le "$3" ] && [ "$3" -le 20 ] || exit 2
mkdir -p "$destino"
for nombre in sumideros contraste_sumideros
do
    sed '/^int main(/,$d' "$nombre.cpp" > "$destino/$nombre.hpp"
done
g++ -I "$destino" -std=c++17 -O3 -Wall -Wextra -Wpedantic -Wconversion -Werror cambio_altura.cpp -o "$destino/cambio_altura"
h=$2
while [ "$h" -le "$3" ]
do
    "$destino/cambio_altura" "$h" "$destino"
    h=$((h+1))
done
