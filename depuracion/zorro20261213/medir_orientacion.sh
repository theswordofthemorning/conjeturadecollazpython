#!/bin/sh
set -eu
if [ "$#" != 3 ]; then echo "uso: sh medir_orientacion.sh directorio h_inicial h_final" >&2; exit 2; fi
cd "$(dirname "$0")"
d=$1
case "$d" in /*) ;; *) exit 2;; esac
[ "$2" -ge 13 ] && [ "$2" -le "$3" ] && [ "$3" -le 18 ] || exit 2
mkdir -p "$d/r"
# El encabezado normal procede de medir_cambio_altura.sh. Se conserva
# todo el motor salvo la prioridad de las bajadas al elegir el terminal.
sed '/^N elegir(N a) {/,/^}/c\
N elegir(N a) {\
    while (a>1) {\
        if (a%3==2) a=(2*a-1)/3;\
        else if (a%4==1) a=(3*a+1)/4;\
        else if (a%2==0 || permiteV(a)) a/=2;\
        else break;\
    }\
    return a;\
}' "$d/sumideros.hpp" > "$d/r/sumideros.hpp"
for p in "$d/r" "$d"
do
    g++ -I "$p" -std=c++17 -O3 -Wall -Wextra -Wpedantic -Wconversion -Werror orientar_altura.cpp -o "$p/orientacion"
    "$p/orientacion" "$p" "$2" "$3"
done
