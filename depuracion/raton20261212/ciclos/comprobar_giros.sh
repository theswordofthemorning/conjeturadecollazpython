#!/bin/sh
# Sin descargas. Se usan los objetos de Mathlib ya preparados para Lean 4.32.2.
set -eu
cd "$(dirname "$0")"
paquetes=${1:-../../gao20260920/formal/.lake/packages}
paquetes=$(cd "$paquetes" && pwd)
test -f "$paquetes/mathlib/.lake/build/lib/lean/Mathlib/Analysis/SpecialFunctions/Pow/Real.olean"
temporal=$(mktemp -d)
trap 'rm -rf "$temporal"' EXIT
export LEAN_PATH="$temporal"
lean --version | tee "$temporal/axiomas.txt"
python3 -B control_giros.py --terminos 320 --longitud 14 --origenes 96 --pasos 70 > "$temporal/giros.txt"
cmp "$temporal/giros.txt" evidencia_giros.txt
python3 -B control_media.py --terminos 320 --longitud 16 > "$temporal/media.txt"
cmp "$temporal/media.txt" evidencia_media.txt
python3 -B control_tercios.py --terminos 320 --longitud 15 > "$temporal/tercios.txt"
cmp "$temporal/tercios.txt" evidencia_tercios.txt
python3 -B control_orden.py --terminos 320 --longitud 13 --circulo 64 > "$temporal/orden.txt"
cmp "$temporal/orden.txt" evidencia_orden.txt
python3 -B control_peso.py --terminos 320 --longitud 13 > "$temporal/peso.txt"
cmp "$temporal/peso.txt" evidencia_peso.txt
python3 -B control_retorno.py --limite 78 > "$temporal/retorno.txt"
cmp "$temporal/retorno.txt" evidencia_retorno.txt
python3 -B control_cierre.py --limite 26 > "$temporal/cierre.txt"
cmp "$temporal/cierre.txt" evidencia_cierre.txt
python3 -B control_ajuste.py --saldo 100 > "$temporal/ajuste.txt"
cmp "$temporal/ajuste.txt" evidencia_ajuste.txt
python3 -B control_raiz.py --origenes 256 --ancho 33 --pasos 100 --maximo 2048 > "$temporal/raiz.txt"
cmp "$temporal/raiz.txt" evidencia_raiz.txt

revisar_giro() {
    modulo="$1"
    lean -j2 -o "$temporal/$modulo.olean" "$modulo.lean" > "$temporal/$modulo.log" 2>&1 || {
        cat "$temporal/$modulo.log"
        exit 1
    }
    if grep -E 'sorryAx|error:|warning:' "$temporal/$modulo.log"; then exit 1; fi
    tee -a "$temporal/axiomas.txt" < "$temporal/$modulo.log"
}

(
    cd ..
    for nombre in Salidas PuenteFases Copa TresUnos; do revisar_giro "$nombre"; done
)
for nombre in BaseGiros RotacionesCamaleonas PlazoDesacuerdos Pliegue TramosBajos CargosBajos; do
    revisar_giro "$nombre"
done
for paquete in "$paquetes"/*; do
    if test -d "$paquete/.lake/build/lib/lean"; then
        LEAN_PATH="$LEAN_PATH:$paquete/.lake/build/lib/lean"
    fi
done
for nombre in BandasLog SepararVueltas SumaCargos ProductoVuelta OchentaDos GirosPropios PlazoGiros \
    FasesOpuestas BandasMitad TramosMitad SumaMitad MediaVuelta \
    TresFases RazonTercios BandasTercios SumaTercios GiroTercio \
    VentanasGiro OrdenGiro CantidadGiros PeriodoGiro EscalasGiro DensidadGiros \
    LocalizarGiro FraccionesGiro CotaOrden TablaOrden CotasUniformes \
    PrecioParejas AlturaMovil PesoVentana FactoresPareja PresupuestoPeso \
    TramosPeso PisoPeso TablasPeso OchentaOcho \
    RetornoPeso ColaPositiva PrecioRetorno DuracionRetorno TablaRetorno NoventaCuatro \
    PendienteCierre SaldoCierre PrecioCierre DuracionCierre CienGiro \
    PendienteAjustada MinimoAjustado PrecioAjustado DuracionAjustada CientoDos \
    AlturaUno TramoUno FactoresUno AcumularUno ParejasUno SinVueltaUno \
    DesplazamientoUno PeriodoUno RaizGiros AbsorberRaiz ExcesoRaiz; do
    revisar_giro "$nombre"
done
grep -Fq "'Camaleonas.giros_propios' depends on axioms: [propext, Classical.choice, Quot.sound]" "$temporal/GirosPropios.log"
grep -Fq "'Camaleonas.media_vuelta' depends on axioms: [propext, Classical.choice, Quot.sound]" "$temporal/MediaVuelta.log"
grep -Fq "'Camaleonas.giro_tercio' depends on axioms: [propext, Classical.choice, Quot.sound]" "$temporal/GiroTercio.log"
grep -Fq "'Camaleonas.cuenta_uniforme' depends on axioms: [propext, Classical.choice, Quot.sound]" "$temporal/CotasUniformes.log"
grep -Fq "'Camaleonas.ochenta_ocho' depends on axioms: [propext, Classical.choice, Quot.sound]" "$temporal/OchentaOcho.log"
grep -Fq "'Camaleonas.noventa_cuatro' depends on axioms: [propext, Classical.choice, Quot.sound]" "$temporal/NoventaCuatro.log"
grep -Fq "'Camaleonas.cien_giro' depends on axioms: [propext, Classical.choice, Quot.sound]" "$temporal/CienGiro.log"
grep -Fq "'Camaleonas.ciento_dos' depends on axioms: [propext, Classical.choice, Quot.sound]" "$temporal/CientoDos.log"
grep -Fq "'Camaleonas.sin_vuelta' depends on axioms: [propext, Classical.choice, Quot.sound]" "$temporal/SinVueltaUno.log"
grep -Fq "'Camaleonas.plazo_raiz' depends on axioms: [propext, Classical.choice, Quot.sound]" "$temporal/RaizGiros.log"
grep -Fq "'Camaleonas.exceso_raiz' depends on axioms: [propext, Classical.choice, Quot.sound]" "$temporal/ExcesoRaiz.log"
cmp "$temporal/axiomas.txt" axiomas_giros.txt
