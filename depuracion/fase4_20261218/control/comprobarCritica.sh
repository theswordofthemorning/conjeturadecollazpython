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
    for nombre in EntreMapas Precision Regresos PalabrasBarrera \
            ImparesSocio CentroSocio CitasProporcionales CuentaRamas \
            Mayoria ColaCeros LeyMayoritaria CuentaAfin \
            PrimeraAfin CuentaTreinta CorreccionMedia MaximoPerdida \
            PotenciaDirigida TestMatriz TablaCritica ParesCriticos \
            VentanaCritica SufijoCritico MatrizCritica MediaSesgo \
            MediaMatriz FallosVentana AnchoCorte FallosCortes \
            PotenciaFallos VisitasBreves FranjaCritica PrimeraFranja \
            RelojesCriticos UsoVentanas ColaTreinta PerdidaInicial \
            CuentaCritica FibrasPeso; do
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
    cat > Enunciados.lean <<'LEAN'
import CuentaCritica
import FibrasPeso
#check Visitas.un_destino
#check Visitas.uniforme
#check Visitas.ahorro
#check Visitas.irregulares
#check Visitas.general
#check FranjaCritica.arbitrarios
#check FibrasPeso.retroceso
#print FranjaCritica.primera
#print FranjaCritica.siracusa
#print FranjaCritica.valuacion
#print FranjaCritica.cuenta
#print Visitas.Escasa
#print Visitas.casos
#print Visitas.delta
#print Visitas.lam
LEAN
    lean -j1 -s 131072 -DautoImplicit=false Enunciados.lean > enunciados.txt
    cmp axiomas.txt "$e/criticaAxiomas.txt"
    cmp enunciados.txt "$e/criticaEnunciados.txt"
}

cuenta() {
    python3 -B -I "$c/ventanasCriticas.py" --filas 19 > ventanas.csv
    cmp ventanas.csv "$e/ventanasCriticas.csv"
    python3 -B -I "$c/franjaCritica.py" --longitudes 0 1 2 3 6 7 8 10 100 1000 4096 > franja.csv
    cmp franja.csv "$e/franjaCritica.csv"
    python3 -B -I "$c/medirFibras.py" --ancho 16 --origen 915127 > fibras.csv
    cmp fibras.csv "$e/medirFibras.csv"
    python3 -B -I "$c/contrasteCritica.py" --tabla "$e/ventanasCriticas.csv" --terminos 32 --lean "$base/lean/TablaCritica.lean"
    echo "Coinciden las cuentas y se confirman las desigualdades de las ventanas"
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
