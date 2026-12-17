#!/bin/sh
set -eu
if [ "$#" != 4 ]; then echo "uso: sh medir_prolongaciones.sh directorio inicio fin incremento" >&2; exit 2; fi
cd "$(dirname "$0")"
R=$1
case "$R" in /*) ;; *) exit 2;; esac
mkdir -p "$R"
sed '/^int main(/,$d' contraste_sumideros.cpp > "$R/contraste_sumideros.hpp"
g++ -std=c++17 -O3 -Wconversion -Wall -Wextra -Wpedantic -Werror -I "$R" prolongaciones.cpp -o "$R/prolongaciones"
h=$2
while [ "$h" -le "$3" ]; do
    "$R/prolongaciones" "$h" "$4" > "$R/lados${h}_$4"
    h=$((h+1))
done
