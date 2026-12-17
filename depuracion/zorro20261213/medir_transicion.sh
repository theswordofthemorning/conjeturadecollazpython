#!/bin/sh
set -eu
if [ "$#" != 3 ]; then echo "uso: sh medir_transicion.sh directorio inicio fin" >&2; exit 2; fi
cd "$(dirname "$0")"
R=$1
case "$R" in /*) ;; *) exit 2;; esac
mkdir -p "$R"
sed '/^int main(/,$d' sumideros.cpp > "$R/sumideros.hpp"
g++ -std=c++17 -O3 -Wconversion -Wall -Wextra -Wpedantic -Werror -I "$R" transicion_sumideros.cpp -o "$R/transicion"
"$R/transicion" "$2" "$3" "$R"
