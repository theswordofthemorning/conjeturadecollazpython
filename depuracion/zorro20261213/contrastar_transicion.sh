#!/bin/sh
set -eu
if [ "$#" != 3 ]; then echo "uso: sh contrastar_transicion.sh directorio inicio fin" >&2; exit 2; fi
cd "$(dirname "$0")"
R=$1
case "$R" in /*) ;; *) exit 2;; esac
sed '/^int main(/,$d' contraste_sumideros.cpp > "$R/contraste_sumideros.hpp"
g++ -std=c++17 -O3 -Wconversion -Wall -Wextra -Wpedantic -Werror -I "$R" contraste_transicion.cpp -o "$R/contraste"
h=$2
while [ "$h" -le "$3" ]; do
    python3 -B consultar_transicion.py "$R" "$h"
    for extra in 0 5; do "$R/contraste" "$h" "$extra" "$R"; done
    echo "$h"
    h=$((h+1))
done
