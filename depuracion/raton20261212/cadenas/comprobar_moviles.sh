#!/bin/sh
# El primer argumento opcional fija los paquetes de Lake. El segundo
# permite reutilizar los .olean de ciclos y el tercero los del Ratón.
set -eu
dobles=no
if test "${1:-}" = "--dobles"; then
    dobles=si
    shift
fi
cd "$(dirname "$0")"
paquetes=${1:-../../gao20260920/formal/.lake/packages}
paquetes=$(cd "$paquetes" && pwd)
temporal=$(mktemp -d)
trap 'rm -rf "$temporal"' EXIT
export LEAN_PATH="$temporal"
lean --version | tee "$temporal/consultas.txt"

comprobar_modulo() {
    modulo="$1"
    lean -j2 -o "$temporal/$modulo.olean" "$modulo.lean" > "$temporal/$modulo.log" 2>&1 || {
        cat "$temporal/$modulo.log"
        exit 1
    }
    if grep -E 'sorryAx|error:|warning:' "$temporal/$modulo.log"; then exit 1; fi
}

if test -n "${2:-}"; then
    test -f "$2/DesplazamientoUno.olean"
    LEAN_PATH="$LEAN_PATH:$(cd "$2" && pwd)"
else
    (cd .. && for m in Salidas PuenteFases Copa TresUnos; do comprobar_modulo "$m"; done)
fi
if test -n "${3:-}"; then
    test -f "$3/CuentaCamaleonas.olean"
    LEAN_PATH="$LEAN_PATH:$(cd "$3" && pwd)"
else
    # Únicos lemas de las ramas y las tablas que intervienen en las copias.
    (cd .. && for m in CadenaDeCortes PrecioDeCortes; do comprobar_modulo "$m"; done)
    {
        echo 'import TresUnos'
        echo 'open Salidas TresUnos'
        echo 'namespace PruebaM'
        sed -n '/^theorem peso_le /,/^$/p' ../CompararAlturas.lean
        echo 'end PruebaM'
        echo 'namespace InicioTernario'
        sed -n '/^theorem peso_suma /,/^$/p' ../InicioTernario.lean
        echo 'end InicioTernario'
    } > "$temporal/FrecuenciaRama.lean"
    (cd "$temporal" && comprobar_modulo FrecuenciaRama)
    (cd .. && for m in CambiosFantasma PrecioFantasma; do comprobar_modulo "$m"; done)
    {
        sed '/^import PrefijoOnce/d; /^def cuenta /,$d' ../CuentaCamaleonas.lean
        echo 'end Camaleonas'
    } > "$temporal/CuentaCamaleonas.lean"
    (cd "$temporal" && comprobar_modulo CuentaCamaleonas)
fi
for paquete in "$paquetes"/*; do
    if test -d "$paquete/.lake/build/lib/lean"; then
        LEAN_PATH="$LEAN_PATH:$paquete/.lake/build/lib/lean"
    fi
done
if test -z "${2:-}"; then
    cd ../ciclos
    for m in BaseGiros RotacionesCamaleonas BandasLog PlazoDesacuerdos TramosBajos SepararVueltas \
        CargosBajos ProductoVuelta SumaCargos OchentaDos GirosPropios PlazoGiros VentanasGiro OrdenGiro \
        CantidadGiros PeriodoGiro EscalasGiro DensidadGiros LocalizarGiro FraccionesGiro CotaOrden \
        TablaOrden CotasUniformes PrecioParejas AlturaMovil PesoVentana FactoresPareja PresupuestoPeso \
        TramosPeso Pliegue PisoPeso TablasPeso OchentaOcho AlturaUno TramoUno FactoresUno AcumularUno \
        ParejasUno DesplazamientoUno; do
        comprobar_modulo "$m"
    done
    cd ../cadenas
fi
for m in VentanaMovil ErrorMovil ImparMovil CadenaMovil PresupuestoMovil GruposMoviles GruposCopia \
    PlazoExacto RadioExacto GiroMultiple CercaniaMovil OrdenMovil EscalasMoviles OrdenExacto; do
    comprobar_modulo "$m"
    cat "$temporal/$m.log" >> "$temporal/consultas.txt"
done
cmp "$temporal/consultas.txt" axiomas_moviles.txt
cat "$temporal/consultas.txt"
python3 -B control_moviles.py --origenes 1024 --ancho 18 --pasos 32 --palabras 11 > "$temporal/control.txt"
cmp "$temporal/control.txt" evidencia_moviles.txt
if test "$dobles" = si; then
    lean --version > "$temporal/dobles.txt"
    for m in TramoDoble DosDiscrepancias SumaDoble TresTramos BitsDobles LimiteDoble UltimosCortes \
        PlazoDoble VentanasDobles RetornoDoble EscalaDoble OrdenDoble; do
        comprobar_modulo "$m"
        cat "$temporal/$m.log" >> "$temporal/dobles.txt"
    done
    cmp "$temporal/dobles.txt" axiomas_dobles.txt
    cat "$temporal/dobles.txt"
    python3 -B control_dobles.py --bits 9 --pasos 40 --tramo 12 --orden 96 > "$temporal/pares.txt"
    cmp "$temporal/pares.txt" evidencia_dobles.txt
fi
