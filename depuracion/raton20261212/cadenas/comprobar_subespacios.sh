#!/bin/sh
# El segundo argumento opcional reutiliza una cadena de ciclos que
# incluye los módulos base del Ratón. Por omisión se compilan todos.
set -eu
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
for m in PrefijosSeparados MuestraSeparada RelacionesSeparadas ValoracionesMuestra \
    AhorroSubespacios PendienteLibre GirosSinExcepcion ConclusionesSubespacios ErroresPeriodicos PlantillasVariables; do
    comprobar_modulo "$m"
    cat "$temporal/$m.log" >> "$temporal/consultas.txt"
done
cmp "$temporal/consultas.txt" axiomas_subespacios.txt
cat "$temporal/consultas.txt"
python3 -B control_subespacios.py --bits 6 --pasos 96 > "$temporal/control.txt"
cmp "$temporal/control.txt" evidencia_subespacios.txt
cat "$temporal/control.txt"
