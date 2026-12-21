#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
e="$base/evidencia"
padres="$base/../zorro20261213/padres_tres_20261215.txt"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"

formal() {
    : "${LEAN_PATH:?Faltan las bibliotecas y los objetos locales de la fase 3}"
    export LEAN_PATH="$tmp:$LEAN_PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
    export LEAN_NUM_THREADS=1 LEAN_NAT_MAX_SIZE=268435456
    lean --version > axiomas.txt
    for nombre in ImparesSocio CentroSocio BandaPar ConstruyeSocio \
            FechaSocio HuellaPar InicioHuella PrefijosPar \
            SustituirPar EmpatesPar IndicesPar CambioPar \
            GrupoDos ImponeDos EmpateDos EntregaDos \
            SiguienteDos AmbasDos DobleDos Corte197 \
            Padres197; do
        cp "$base/lean/$nombre.lean" .
        if ! lean -j1 -s 131072 -DautoImplicit=false -o "$nombre.olean" "$nombre.lean" > "$nombre.log" 2>&1; then
            cat "$nombre.log" >&2
            exit 1
        fi
        test "$(grep -c '^#print axioms ' "$nombre.lean")" = "$(grep -Ec 'depends on axioms|does not depend on any axioms' "$nombre.log")"
        if grep -Ev "^'[^']+' (does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$" "$nombre.log"; then
            exit 1
        fi
        cat "$nombre.log" >> axiomas.txt
        echo "$nombre correcto"
    done
    cmp axiomas.txt "$e/finalAxiomas.txt"
}

corto() {
    python3 -B -I "$c/finalDos.py" --impares 20 --exceso 20 > inversa.csv
    python3 -B -I "$c/avanceDos.py" --impares 20 --exceso 20 > directa.csv
    cmp inversa.csv directa.csv
    cmp directa.csv "$e/finalDos.csv"
    python3 -B -I "$c/probarDoble.py" --hasta 199
    python3 -B -I "$c/repaso197.py" --padres "$padres" --carpeta "$e"
}

cuenta() {
    local programas="marcas197 bloques197 relojes197 huecos197 cortes197 visitas197 solapa197 digitos197"
    local programa
    export OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}"
    for programa in $programas; do
        g++ -std=c++17 -O3 -fopenmp -Wall -Wextra -Werror "$c/$programa.cpp" -o "$programa"
    done
    ./marcas197 197 142 553802658 > marcas197.csv
    ./bloques197 197 142 553802658 12 > segundo.csv
    cmp segundo.csv marcas197.csv
    cmp marcas197.csv "$e/marcas197.csv"
    echo "Coinciden los caminos que terminan en 2"
    ./relojes197 marcas197.csv "$padres" > relojes197.csv
    ./huecos197 marcas197.csv "$padres" > columnas.csv
    cut -d, -f1-8 relojes197.csv | cmp - columnas.csv
    cmp relojes197.csv "$e/relojes197.csv"
    echo "Coinciden las cuentas para 27 941 115 casillas"
    ./cortes197 marcas197.csv relojes197.csv 2 15 uno > cortes197.csv
    python3 -B -I "$c/preparar197.py" --marcas marcas197.csv --casillas relojes197.csv |
        ./visitas197 dos > visitas.csv
    cmp uno dos
    cmp cortes197.csv visitas.csv
    cmp cortes197.csv "$e/cortes197.csv"
    python3 -B -I "$c/minimos197.py" --cortes cortes197.csv --detalle uno > minimos197.csv
    python3 -B -I "$c/ramas197.py" --relojes relojes197.csv --visitas dos > minimos2.csv
    cmp minimos197.csv minimos2.csv
    cmp minimos197.csv "$e/minimos197.csv"
    echo "Coinciden las entradas en los dos cortes y los mínimos"
    ./solapa197 uno 17 > union197.csv
    ./digitos197 dos > otra.csv
    cmp union197.csv otra.csv
    cmp union197.csv "$e/union197.csv"
    echo "Coinciden las uniones de 17 cifras ternarias"
    python3 -B -I "$c/cotas197.py" --cortes cortes197.csv --uniones union197.csv \
        --plazo 180 > cotas197.csv
    cmp cotas197.csv "$e/cotas197.csv"
    python3 -B -I "$c/repaso197.py" --padres "$padres" --carpeta "$tmp"
}

if (($# == 0)); then
    echo "Elegir corto, cuenta o formal" >&2
    exit 2
fi
for grupo in "$@"; do
    case "$grupo" in
        corto|cuenta|formal) "$grupo" ;;
        *) echo "Control desconocido $grupo" >&2; exit 2 ;;
    esac
done
