#!/bin/sh
set -eu
if [ "$#" != 4 ]; then echo "uso: sh medir_hojas_prolongadas.sh directorio inicio fin incremento" >&2; exit 2; fi
cd "$(dirname "$0")"
R=$1
case "$R" in /*) ;; *) exit 2;; esac
mkdir -p "$R"
sed '/^int main(/,$d' sumideros.cpp > "$R/sumideros.hpp"
g++ -std=c++17 -O3 -Wconversion -Wall -Wextra -Wpedantic -Werror -I "$R" hojas_prolongadas.cpp -o "$R/hojas_prolongadas"
h=$2
while [ "$h" -le "$3" ]; do
    "$R/hojas_prolongadas" "$h" "$4" > "$R/hojas${h}_$4"
    h=$((h+1))
done
