#!/bin/sh
# Misma construcción que en medir_lados_pendientes.sh. Sólo cambia el filtro de salida.
set -eu
if [ "$#" != 3 ]; then echo "uso: sh medir_persistencia.sh directorio h_inicial h_final" >&2; exit 2; fi
cd "$(dirname "$0")"
R=$1
inicio=$2
fin=$3
case "$R" in /*) ;; *) echo "se requiere una ruta absoluta de salida" >&2; exit 2;; esac
[ "$inicio" -ge 13 ] && [ "$inicio" -lt "$fin" ] && [ "$fin" -le 21 ] || exit 2
mkdir -p "$R"
for nombre in sumideros contraste_sumideros
do
    sed '/^int main(/,$d' "$nombre.cpp" > "$R/$nombre.hpp"
done
# Se omite exactamente la componente de cero. Si no hay elegido se imprime -1.
sed 's/if (f.primero>=L)/if (f.primero!=0)/' lados_sumideros.cpp > "$R/a.cpp"
sed 's/if (u>=L \&\& u<2\*L)/if (u==2*L) u=-1;\n        if (u!=0)/' lados_contraste.cpp > "$R/b.cpp"
grep -q 'f.primero!=0' "$R/a.cpp"
grep -q 'if (u!=0)' "$R/b.cpp"
for nombre in a b
do
    g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -Wconversion -Werror "$R/$nombre.cpp" -o "$R/$nombre"
done
medir() {
    echo "h=$h H=$1"
    for nombre in a b
    do
        "$R/$nombre" "$h" "$1" > "$R/$nombre${h}_$1"
    done
    cmp "$R/a${h}_$1" "$R/b${h}_$1"
}
h=$inicio
while [ "$h" -le "$fin" ]
do
    medir $((6*h/5))
    medir $((6*h/5+5))
    if [ "$h" -gt "$inicio" ]; then medir $((6*(h-1)/5)); fi
    if [ "$h" -lt "$fin" ]; then medir $((6*(h+1)/5)); fi
    h=$((h+1))
done
