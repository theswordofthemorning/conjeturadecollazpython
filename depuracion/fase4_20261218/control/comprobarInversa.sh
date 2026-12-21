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
            RamasPar UnirCuentas FilasPar ExtremoPar MedioMillon \
            PendienteInversa RutasInversas RestoInverso LecturaInversa RamasInversas \
            OrdenInverso FondoInverso CapaInversa ExtremoInverso MedioInverso; do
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
    cmp axiomas.txt "$e/inversaAxiomas.txt"
}

cuenta() {
    python3 -B -I "$c/cuentaInversa.py" --k 3 --lean "$base/lean" > tres.csv
    cmp tres.csv "$e/tresInversa.csv"
    echo "Coinciden las rutas y las cuentas directas para ambos restos"
}

if (($# == 0)); then
    echo "Elegir cuenta o formal" >&2
    exit 2
fi
for grupo in "$@"; do
    case "$grupo" in
        cuenta|formal) "$grupo" ;;
        *) echo "Control desconocido $grupo" >&2; exit 2 ;;
    esac
done
