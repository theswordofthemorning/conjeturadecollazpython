#!/bin/sh
set -eu
if [ "$#" != 4 ]; then echo "uso: sh medir_extremos.sh directorio grupos inicio fin" >&2; exit 2; fi
cd "$(dirname "$0")"
R=$1
case "$R" in /*) ;; *) exit 2;; esac
mkdir -p "$R"
sed '/^int main(/,$d' sumideros.cpp > "$R/sumideros.hpp"
g++ -std=c++17 -O3 -Wconversion -Wall -Wextra -Wpedantic -Werror -I "$R" extremos_visitas.cpp -o "$R/extremos"
h=$3
while [ "$h" -le "$4" ]; do
    "$R/extremos" "$h" "$2/grupos$h" > "$R/extremos$h"
    h=$((h+1))
done
