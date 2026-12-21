#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
e="$base/evidencia"
b="$base/../../codexB"
q="$b/CodexBQuince"
v="$b/CodexBVecino"
if ! { [[ "$#" == 7 && "$1" =~ ^(datos|saldo)$ ]] ||
       [[ "$#" == 8 && "$1" == reusar ]]; } || ! [[ "$2" =~ ^[1-5]$ ]]; then
    echo 'Uso: bash comprobarQuince.sh datos|saldo|reusar hilos intercambio catorce interior plazos salida [tablas15]' >&2
    exit 2
fi
h=$2
p=$(realpath "$3")
g=$(realpath "$4")
i=$(realpath "$5")
l=$(realpath "$6")
if [[ "$1" != saldo ]]; then mkdir -- "$7"; fi
u=$(realpath "$7")
if [[ "$1" == reusar ]]; then cache=$(realpath "$8"); fi
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
(cd "$b" && sha256sum --check --quiet "$e/quince/fuentesB.sha256")
(cd "$v" && sha256sum --check --quiet "$e/peso69/fuentesB.sha256")
(cd "$i" && sha256sum --check --quiet "$e/interior/huellas.sha256")
(cd "$l" && sha256sum --check --quiet "$e/horizonte/huellas.sha256")
(cd "$g" && sha256sum --check --quiet "$e/catorce/huellas.sha256")
cd "$tmp"
compilar_quince() {
    g++ -std=c++17 -O3 -march=native -fopenmp -Wall -Wextra -Werror -Wno-unused-function "$@"
}
d="$u/inicial16"
parametros=(--anterior "$i/inicial16" --fuentes "$b/CodexB36" --original "$g/corte36" --antes47 "$l/h47")
if [[ "$1" != saldo ]]; then
    mkdir "$d"
    python3 -B -I "$c/juntarQuince.py" --modo base --datos "$u" "${parametros[@]}"
    python3 -B -I "$c/prepararInterior.py" --destino control
    compilar_quince control/repasarCasas.cpp -o verificar
    op=(--fecha 23 --tritos 15 --hasta 34 --inicial 16 --evidencia "$e"
        --pares "$p/pares" --inversas "$p/inversas" --salida "$d")
    python3 -B -I "$c/prefijosCasas.py" "${op[@]}"
    cmp "$d/consultas" "$i/inicial16/consultas"
    if [[ "$1" == datos ]]; then
        sed -n '1,/^struct Fila {/ { /^struct Fila {/!p; }; /^bool finaliza(/,/^}/p' \
            "$q/CodexBQuince.cpp" > reservasQuince.h
        compilar_quince -I. -I"$b/CodexBPrecision" "$c/dobleQuince.cpp" -o doble
        ./doble 15 "$h" "$d/ultima" "$u/fr15" "$u/tb15" > "$u/altas15"
    else
        for f in fr15 tb15 altas15; do ln -s "$cache/$f" "$u/$f"; done
    fi
    (cd "$u" && head -3 "$q/CodexBHuellas.txt" | sha256sum --check)
    cmp "$q/CodexBAltas15.txt" "$u/altas15"
    compilar_quince "$c/consultaInicialA.cpp" -o leerA
    compilar_quince control/consultaInicialB.cpp -o leerB
    for r in A B; do
        "./leer$r" "$h" 16 34 "$d/consultas" "$u/tb15" > "$d/s$r"
        cat "$u/altas15" >> "$d/s$r"
    done
    cmp "$d/sA" "$d/sB"
    python3 -B -I "$c/prefijosCasas.py" "${op[@]}" --valores "$d/sA"
    ./verificar 23 "$e" "$p/pares" --quince "$d" 16 34
    cut -d' ' -f1 "$d/prefijos" | cmp - <(cut -d' ' -f1 "$i/inicial16/prefijos")
    for f in ta tb claves listas; do ln -s "$i/inicial16/$f" "$d/$f"; done
    sed '/^int main(/,$d' "$v/CodexBRetorno.cpp" > motorRetorno.h
    for m in DIRECTO CONTRASTE; do
        n=a
        if [[ "$m" == CONTRASTE ]]; then n=b; fi
        for j in 37 44 47; do ln -s "$l/$n$j" "$u/$n$j"; done
        compilar_quince -I. -I"$c" "-D$m" "$c/valorHorizonte.cpp" -o motor
        ./motor "$h" "$p/aristas" "$u/fr15" "$v/CodexB300.txt" \
            "$u/${n}37" "$u/${n}44" "$u/${n}47" < "$p/inversas"
        cmp control68 "$u/tb15"
    done
fi
# En modo saldo los controles escriben únicamente en la carpeta temporal.
mkdir inicial16
for f in prefijos claves listas ta tb mixtas.csv; do ln -s "$d/$f" "inicial16/$f"; done
for f in "$u"/[ab]{37,44,47}.saldo; do ln -s "$f" .; done
python3 -B -I "$c/juntarQuince.py" --modo base --datos . "${parametros[@]}"
cmp previo "$u/previo"
python3 -B -I "$c/saldoCasas.py" --fecha 23 --tritos 15 --datos inicial16 --ternaria inicial16/ta \
    --previo previo --salida inicial16
cmp inicial16/union.csv "$e/quince/previa.csv"
python3 -B -I "$c/juntarQuince.py" --modo casas --datos . "${parametros[@]}"
python3 -B -I "$c/juntarQuince.py" --modo ampliar --datos . "${parametros[@]}"
if [[ "$1" != saldo ]]; then
    cp inicial16/{detalle,ajustes.csv,union.csv} "$d/"
    cp -r h37 h44 h47 avisos.csv cruces.csv "$u/"
fi
for f in detalle ajustes.csv; do cmp "inicial16/$f" "$d/$f"; done
for j in 37 44 47; do
    cmp "h$j/detalle" "$u/h$j/detalle"
    for f in saldo union; do cmp "h$j/$f.csv" "$e/quince/$f$j.csv"; done
done
for f in avisos cruces; do cmp "$f.csv" "$e/quince/$f.csv"; done
(cd "$u" && sha256sum --check --quiet "$e/quince/huellas.sha256")
echo 'Coinciden las lecturas interiores y los 102000 saldos a tope final 15'
