#!/usr/bin/env bash
# Los únicos ficheros escritos por el control quedan en un temporal.
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
e="$base/evidencia"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"

tabla() {
    local nombre=$1 programa=$2
    shift 2
    python3 -B -I "$c/$programa.py" "$@" >"$nombre.csv"
    cmp "$nombre.csv" "$e/$nombre.csv"
    echo "$nombre con $programa coincide"
}

cuentas() {
    for metodo in proporciones centrosProporciones; do
        tabla 82 "$metodo" --origenes 1 2 3 5 7 11 15 27 37 871 212383 --exponentes 1 2 8 --fechas 0 1 4 8 16 32 64 --reloj 20
        tabla 83 "$metodo" --origenes 2 3 5 7 11 15 27 37 871 212383 --exponentes 1 2 8 --fechas 0 1 4 8 16 32 64 68 69 70 --reloj 20 --mayoria
        tabla 84 "$metodo" --origenes 2 3 5 7 9 13 27 --exponentes 1 2 --fechas 0 1 2 3 4 7 --reloj 7 --mayoria
    done
    tabla 84 fisicas --origenes 2 3 5 7 9 13 27 --exponentes 1 2 --fechas 0 1 2 3 4 7 --reloj 7
    for metodo in directo inverso; do
        tabla 85 variable --metodo "$metodo" --origen 141 --exponente 1 --fechas 0 1 2 3 4 5 6 7 8 --relojes 1 10 17 18 19 20 21
    done
    tabla 87 distancias --pisos 589824 1236950581248
}

panel() {
    for metodo in inversa palabras literal; do
        tabla 90 panelAfin --metodo "$metodo" --origenes 3 4 5 7 9 11 13 17 19 27 --fechas 0 1 3 4 7 16 --relojes 0 4 6
    done
    for metodo in inversa palabras; do
        tabla 91 panelAfin --metodo "$metodo" --origenes 3 7 13 19 27 33 --fechas 0 1 4 6 7 9 12 --relojes 7 11 13
    done
}

formal() {
    : "${LEAN_PATH:?Faltan los objetos locales y las bibliotecas de la fase 3}"
    export LEAN_PATH="$tmp:$LEAN_PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
    export LEAN_NUM_THREADS=1 LEAN_NAT_MAX_SIZE=268435456
    local informe=mayoriaAxiomas.txt
    local finales=(PesosDistintos SeparacionPesos LeyConjunta)
    local nombres='CitasProporcionales CuentaRamas Mayoria LeyMayoritaria PesosDistintos SeparacionPesos LeyConjunta'
    if [[ ${1:-} == afin ]]; then
        informe=afinAxiomas.txt
        finales=(CuentaAfin PrimeraAfin PanelAfin LeyAfin)
        nombres="${finales[*]}"
    elif [[ ${1:-} == inversa ]]; then
        informe=inversaAxiomas.txt
        nombres='CuentaTreinta ColaTreinta PrecioCamino PrecioInverso VentajaInversa LeyInversa'
        finales=(EntreMapas Precision Regresos PalabrasBarrera CuentaAfin PrimeraAfin
            CuentaTreinta ColaTreinta PrecioCamino PrecioInverso VentajaInversa LeyInversa)
    elif [[ ${1:-} == bandas ]]; then
        informe=bandasAxiomas.txt
        nombres='BandasPrecio SumaBandas PasosFase PalabrasAltas CosteAltas SumaAltas LeyAltas'
        finales=(EntreMapas Precision Regresos PalabrasBarrera CuentaAfin PrimeraAfin PanelAfin LeyAfin
            BandasPrecio SumaBandas PasosFase PalabrasAltas CosteAltas SumaAltas LeyAltas)
    fi
    lean --version >"$informe"
    for nombre in ColaCeros DescensosPiloto PlazoPiloto CasillasAbiertas DescensosPadres \
            EscalonPadres PlazoPadres ImparesSocio CentroSocio \
            CitasProporcionales CuentaRamas Mayoria LeyMayoritaria "${finales[@]}"; do
        cp "$base/lean/$nombre.lean" .
        if ! lean -j1 -s 131072 -DautoImplicit=false -o "$nombre.olean" "$nombre.lean" > "$nombre.log" 2>&1; then
            cat "$nombre.log" >&2
            exit 1
        fi
        test "$(grep -c '^#print axioms ' "$nombre.lean")" = "$(grep -Ec 'depends on axioms|does not depend on any axioms' "$nombre.log")"
        if grep -Ev "^'[^']+' (does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$" "$nombre.log"; then
            exit 1
        fi
        if [[ " $nombres " == *" $nombre "* ]]; then
            cat "$nombre.log" >>"$informe"
        fi
    done
    cat "$informe"
    cmp "$e/$informe" "$informe"
}

if (($#==0)); then
    echo 'Elegir cuentas, formal, panel, afin, bandas o inversa.' >&2
    exit 2
fi
for grupo in "$@"; do
    case "$grupo" in
        afin|bandas|inversa) formal "$grupo" ;;
        cuentas|formal|panel) "$grupo" ;;
        *) echo "Control desconocido $grupo" >&2;exit 2 ;;
    esac
done
