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
    mkdir -p "$tmp/lean" "$tmp/evidencia"
    cp "$e/doble.csv" "$tmp/evidencia/"
    cd "$tmp/lean"
    export LEAN_PATH="$PWD:$LEAN_PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
    export LEAN_NUM_THREADS=1 LEAN_NAT_MAX_SIZE=268435456
    lean --version > axiomas.txt
    for nombre in BordesPar FueraBordes PrefijosPar SustituirPar EmpatesPar \
            IndicesPar CambioPar VentajaPar RachaPar PrepararPar \
            FisicaPar AlturasPar RelojesPar ImparesSocio CentroSocio \
            BandaPar RestarPar ReservaPar PadrePar FamiliaPar \
            CostoPar PlazosPar EjemploPar HeredarPar CentroPar \
            PrecioPar VentanaPar EtiquetasPar ImparesPar SeriePar \
            PuertaPar CortePar AvancePar MinimoPar \
            ConstruyeSocio FechaSocio SaltoPar UtilPar VentanaUtil BordeUtil FueraUtil \
            HuellaPar InicioHuella DosPar TablaDos TodosDos \
            IngresosPar BarreraDoble MinimoDoble \
            RamaPar \
            ColumnasPar; do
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
    cmp axiomas.txt "$e/reservaAxiomas.txt"
    cd "$tmp"
}

representantes() {
    local padres="$base/../zorro20261213/padres_tres_20261215.txt"
    local opciones=(-std=c++17 -Wall -Wextra -Werror -O3)
    python3 -B -I "$c/bordesPar.py" --padres 65535 262143 327679 458751 524287 > bordes.csv
    cmp bordes.csv "$e/115.csv"
    python3 -B -I "$c/representantesPar.py" --padres "$padres" --hasta 4 > tabla.csv
    g++ "${opciones[@]}" "$c/representantesPar.cpp" -o representantes
    cut -d' ' -f1 "$padres" | ./representantes 4 > otra.csv
    cmp tabla.csv otra.csv
    cmp tabla.csv "$e/118.csv"
    python3 -B -I "$c/ampliarPar.py" --tabla tabla.csv > tramo.csv
    g++ "${opciones[@]}" "$c/ampliarPar.cpp" -o ampliar
    tail -n +2 tabla.csv | cut -d, -f1,3 | tr , ' ' | ./ampliar > rango.csv
    cmp tramo.csv rango.csv
    cmp tramo.csv "$e/125.csv"
    echo "Los representantes y sus intervalos coinciden"
}

ventajas() {
    python3 -B -I "$c/injertoPar.py" --longitudes 1 2 4 9 14 > empates.csv
    cmp empates.csv "$e/119.csv"
    python3 -B -I "$c/preparacionPar.py" --tabla "$e/118.csv" \
        --padres 27 91 65535 111007 212383 524287 533575 \
        --hasta 80 --objetivo 12 --lados 24 > ventajas.csv
    cmp ventajas.csv "$e/121.csv"
    echo "Los empates y las ventajas coinciden"
}

ejemplos() {
    for programa in ejemplosPar rachasReserva; do
        python3 -B -I "$c/$programa.py" --tabla "$e/118.csv" --bits 373 --reserva 373 > "$programa.csv"
    done
    cmp ejemplosPar.csv rachasReserva.csv
    python3 -B -I "$c/resumenReserva.py" --datos ejemplosPar.csv > ejemplos.csv
    cmp ejemplos.csv "$e/127.csv"
    echo "Las 6800 trayectorias coinciden en los campos de la tabla"
}

if (($# == 0)); then
    echo "Indicar controles entre formal, representantes, ventajas y ejemplos" >&2
    exit 2
fi
for prueba in "$@"; do
    case "$prueba" in
        formal|representantes|ventajas|ejemplos) "$prueba" ;;
        *) echo "Control desconocido $prueba" >&2; exit 2 ;;
    esac
done
