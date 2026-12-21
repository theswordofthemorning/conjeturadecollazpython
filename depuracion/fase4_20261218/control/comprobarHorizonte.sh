#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
e="$base/evidencia"
d="$e/horizonte"
b="$base/../../codexB/CodexBVecino"
if ! [[ "$#" == 6 && "$1" =~ ^(datos|saldo)$ && "$2" =~ ^[1-5]$ ]]; then
    echo 'Uso: bash comprobarHorizonte.sh datos|saldo hilos intercambio catorce interior salida' >&2
    exit 2
fi
h=$2
p=$(realpath "$3")
g=$(realpath "$4")
i=$(realpath "$5")
if [[ "$1" == datos ]]; then mkdir -- "$6"; fi
u=$(realpath "$6")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
(cd "$b" && sha256sum --check --quiet "$e/peso69/fuentesB.sha256")
(cd "$g" && sha256sum --check --quiet "$e/catorce/huellas.sha256")
sha256sum "$i/inicial16/detalle" | cut -d' ' -f1 | \
    cmp - <(awk '$2=="inicial16/detalle"{print $1}' "$e/interior/huellas.sha256")
sha256sum "$p/vueltaUno" | cut -d' ' -f1 | cmp - "$e/vueltas49.sha256"
cd "$tmp"
compilar_horizonte() {
    g++ -std=c++17 -O3 -march=native -fopenmp -Wall -Wextra -Werror -Wno-unused-function "$@"
}
if [[ "$1" == datos ]]; then
    python3 -B -I "$c/prepararInterior.py" --destino prep
    cp "$c/terminalHorizonte.cpp" .
    compilar_horizonte -Iprep terminalHorizonte.cpp -o terminal
    compilar_horizonte "$c/avisosHorizonte.cpp" -o avisos
    for j in 37 44 47; do
        ./avisos "$h" 16 "$j" "$g/corte36/prefijos" "$p/vueltaUno" > "$u/a$j"
        ./terminal "$h" 16 "$j" "$g/corte36/prefijos" "$p/vueltaUno" "$p/aristas" \
            < "$p/inversas" > "$u/b$j"
    done
    sed '/^int main(/,$d' "$b/CodexBRetorno.cpp" > motorRetorno.h
    for m in DIRECTO CONTRASTE; do
        n=a
        if [[ "$m" == CONTRASTE ]]; then n=b; fi
        compilar_horizonte -I. -I"$c" "-D$m" "$c/valorHorizonte.cpp" -o motor
        ./motor "$h" "$p/aristas" "$g/fr14" "$b/CodexB300.txt" \
            "$u/${n}37" "$u/${n}44" "$u/${n}47" < "$p/inversas"
        cmp control68 "$g/tb14"
    done
fi
for j in 37 44 47; do
    mkdir "h$j"
    python3 -B -I "$c/saldoHorizonte.py" --previo "$i/inicial16/detalle" --original "$g/corte36" \
        --uno "$u/a$j.saldo" --dos "$u/b$j.saldo" --fecha "$j" --salida "h$j"
    for f in avisos saldo union; do cmp "h$j/$f.csv" "$d/$f$j.csv"; done
    if [[ "$1" == datos ]]; then cp -r "h$j" "$u"; fi
    cmp "h$j/prefijos" "$u/h$j/prefijos"
    cmp "h$j/detalle" "$u/h$j/detalle"
done
(cd "$u" && sha256sum --check --quiet "$d/huellas.sha256")
python3 -B -I "$c/pilotoHorizonte.py" --original "$g/corte36" --datos "$u" --salida piloto.csv
cmp piloto.csv "$d/piloto.csv"
echo 'Los tres plazos concuerdan por avisos y por comparación terminal'
