#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
e="$base/evidencia"
b="$base/../../codexB"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
if [[ "$#" == 1 && "$1" == formal ]]; then
    export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
    python3 -B -I "$c/formalInterior.py" --destino "$tmp/lean" > "$tmp/axiomas.txt"
    cmp "$e/interior/axiomas.txt" "$tmp/axiomas.txt"
    echo 'Dos cuentas y descuentos por fecha comprobados en Lean'
    exit 0
fi
if ! [[ "$#" == 5 && "$1" =~ ^(datos|saldo)$ && "$2" =~ ^[1-5]$ ]]; then
    echo 'Uso: bash comprobarInterior.sh formal | datos|saldo hilos intercambio catorce salida' >&2
    exit 2
fi
h=$2
p=$(realpath "$3")
g=$(realpath "$4")
if [[ "$1" == datos ]]; then mkdir -- "$5"; fi
z=$(realpath "$5")
(cd "$b" && sha256sum --quiet --check "$e/interior/fuentesB.sha256")
(cd "$g" && sha256sum --quiet --check "$e/catorce/huellas.sha256")
sha256sum "$p/pares" | cut -d' ' -f1 | cmp - "$e/pares34.sha256"
cd "$tmp"
compilar_interior() {
    g++ -O3 -std=c++17 -march=native -fopenmp -Wall -Wextra -Werror -Wno-unused-function "$@"
}
if [[ "$1" == datos ]]; then
    python3 -B -I "$c/prepararInterior.py" --destino control
    compilar_interior "$c/consultaInicialA.cpp" -o leerA
    compilar_interior control/consultaInicialB.cpp -o leerB
    compilar_interior control/repasarCasas.cpp -o controlB
    for n in firmasCasas columnasCorte contrasteCorte; do compilar_interior "$c/$n.cpp" -o "$n"; done
fi
for k in 15 16; do
    d="$z/inicial$k"
    if [[ "$1" == datos ]]; then
        mkdir "$d"
        op=(--fecha 23 --tritos 14 --hasta 34 --inicial "$k" --evidencia "$e"
            --pares "$p/pares" --inversas "$p/inversas" --salida "$d")
        python3 -B -I "$c/prefijosCasas.py" "${op[@]}"
        cmp "$g/f23/ultima" "$d/ultima"
        for r in A B; do
            "./leer$r" "$h" "$k" 34 "$d/consultas" "$g/tb14" > "$d/s$r"
            cat "$g/altasA" >> "$d/s$r"
        done
        cmp "$d/sA" "$d/sB"
        python3 -B -I "$c/prefijosCasas.py" "${op[@]}" --valores "$d/sA"
        ./controlB 23 "$e" "$p/pares" --catorce "$d" "$k" 34
        ./firmasCasas 23 "$h" "$d/prefijos" "$d/listas" > "$d/claves"
        ./columnasCorte "$d/listas" "$h" > "$d/ta"
        ./contrasteCorte "$d/listas" "$h" "$base/../zorro20261213/padres_tres_20261215.txt" > "$d/tb"
    fi
    cmp "$d/ta" "$d/tb"
    mkdir "comprobado$k"
    python3 -B -I "$c/saldoCasas.py" --fecha 23 --tritos 14 --datos "$d" --ternaria "$d/ta" \
        --previo "$g/corte36/detalle" --salida "comprobado$k"
    if [[ "$1" == datos ]]; then cp "comprobado$k/"* "$d/"; fi
    for f in ajustes.csv detalle union.csv; do cmp "comprobado$k/$f" "$d/$f"; done
    cmp "$e/interior/union$k.csv" "$d/union.csv"
done
(cd "$z" && sha256sum --check --quiet "$e/interior/huellas.sha256")
python3 -B -I "$c/proyectarInterior.py" --previo "$g/corte36/detalle" --base "$g/f23" \
    --uno "$z/inicial15" --dos "$z/inicial16" --columnas "$p/columnas" \
    --diez "$b/CodexBInicial/CodexBDiez.txt" --salida "$tmp"
for n in avisos balance cruces; do cmp "$n.csv" "$e/interior/$n.csv"; done
echo 'Ganancias de los dos aumentos comprobadas en las 102000 filas'
