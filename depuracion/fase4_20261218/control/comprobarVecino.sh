#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
e="$base/evidencia"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"

formal() {
    : "${LEAN_PATH:?Faltan las bibliotecas y los objetos locales de la fase 3}"
    export LEAN_PATH="$tmp:$LEAN_PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
    export LEAN_NUM_THREADS=1 LEAN_NAT_MAX_SIZE=268435456
    lean --version > axiomas.txt
    for nombre in SinCien CifrasVuelta Devolver EnlacePar TablaVecino TramoPar \
            RamasPar UnirCuentas FilasPar ExtremoPar MedioMillon; do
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
    cmp axiomas.txt "$e/vecinoAxiomas.txt"
}

palabras() {
    python3 -B -I "$c/sinCien.py" --limite 34 > parejas.csv
    cmp parejas.csv "$e/109.csv"
    g++ -O3 -std=c++17 -Wall -Wextra -Werror "$c/sinCien.cpp" -o sinCien
    ./sinCien > directas.csv
    cmp directas.csv parejas.csv
    python3 -B -I "$c/cuatroEntradas.py" --fecha 389 --ternaria "$e/76.csv" > clases.csv
    cmp clases.csv "$e/111.csv"
    echo "Coinciden las dos cuentas de palabras, las cinco clases y los testigos"
}

vecino() {
    python3 -B -I "$c/elegirVecino.py" --corte 68 --fecha 389 --estados 90 \
        --potencia 5 --distancia 64 --tabla "$base/lean/TablaVecino.lean" > tabla.csv
    cmp tabla.csv "$e/112.csv"
    python3 -B -I "$c/cuentaVecino.py" --corte 68 --fecha 389 \
        --tabla "$base/lean/TablaVecino.lean" --firmas "$e/57.csv" > otra.csv
    cmp otra.csv tabla.csv
    python3 -B -I "$c/unionVecino.py" --evidencia "$e" > union.csv
    cmp union.csv "$e/114.csv"
    echo "Coinciden los 90 estados y los recuentos en ambos sentidos"
}

if (($#==0)); then
    echo "Elegir palabras, vecino o formal." >&2
    exit 2
fi
for grupo in "$@"; do
    case "$grupo" in
        palabras|vecino|formal) "$grupo" ;;
        *) echo "Control desconocido $grupo" >&2; exit 2 ;;
    esac
done
