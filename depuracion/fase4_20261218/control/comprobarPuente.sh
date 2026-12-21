#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8 ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
base=$(cd "$(dirname "$0")/.." && pwd)
case "$#" in 1|2) ;; *) echo "Uso: bash comprobarPuente.sh datos|formal [carpeta_con_TodasHormigas]" >&2; exit 2;; esac
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
c=$base/control
e=$base/evidencia/puenteEscala
preparar_tabla() {
    g++ -std=c++17 -O3 -Wall -Wextra -Werror "$c/reglaHormigas.cpp" -o "$tmp/regla"
    "$tmp/regla" 1 5 17 6 600 "$tmp/quinto" > "$tmp/qdatos"
}
case "$1" in
    datos)
        preparar_tabla
        g++ -std=c++17 -O3 -Wall -Wextra -Werror "$c/finalHormigas.cpp" -o "$tmp/final"
        "$tmp/final" 18 6 23 "$tmp/remate" > "$tmp/fdatos"
        python3 -B -I "$c/puenteEscala.py" --quinto "$tmp/quinto" --final "$tmp/remate" \
            --destino "$tmp/familias.csv"
        python3 -B -I "$c/contrastarPuente.py" --tabla "$tmp/familias.csv" --salida "$tmp/reducidas.csv"
        for f in familias reducidas; do cmp "$tmp/$f.csv" "$e/$f.csv"; done
        ;;
    formal)
        if (($# == 2)); then
            hormigas=$2
        else
            preparar_tabla
            hormigas=$tmp/hormigas
            python3 -B -I "$c/formalHormigas.py" --destino "$hormigas" --quinto "$tmp/quinto" \
                --trabajos 2 > "$tmp/base"
            cmp "$tmp/base" "$base/evidencia/hormigasAxiomas.txt"
        fi
        python3 -B -I "$c/formalPuente.py" --hormigas "$hormigas" --destino "$tmp/lean" \
            --tabla "$e/reducidas.csv" > "$tmp/axiomas.txt"
        cmp "$tmp/axiomas.txt" "$e/axiomas.txt"
        ;;
    *) echo 'Modo desconocido' >&2; exit 2;;
esac
echo "Puentes y familias OK en $1"
