#!/bin/sh
set -eu
if [ "$#" != 3 ]; then echo "uso: sh medir_sincronia.sh directorio inicio fin" >&2; exit 2; fi
cd "$(dirname "$0")"
R=$1
case "$R" in /*) ;; *) exit 2;; esac
mkdir -p "$R"
sed '/^int main(/,$d' sumideros.cpp > "$R/sumideros.hpp"
# Se conserva el cálculo original hasta el informe de la red de partida.
sed '/^    Tipos tipos/,$d' hojas_prolongadas.cpp > "$R/grupos.cpp"
cat >> "$R/grupos.cpp" <<'CPP'
    for (int v=0;v<2*L;++v) {
        N s=red.raiz(v);
        if (s!=1) std::cout<<v<<" "<<s<<" "<<fecha[v]<<"\n";
    }
    if (!std::cout) throw std::runtime_error("escritura");
}
CPP
g++ -std=c++17 -O3 -Wconversion -Wall -Wextra -Wpedantic -Werror -I "$R" "$R/grupos.cpp" -o "$R/grupos"
h=$2
while [ "$h" -le "$3" ]; do
    "$R/grupos" "$h" 1 > "$R/grupos$h"
    h=$((h+1))
done
