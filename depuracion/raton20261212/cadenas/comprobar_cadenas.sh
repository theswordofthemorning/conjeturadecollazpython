#!/bin/sh
# Prueba con las declaraciones de Camaleonas extraídas del árbol de trabajo.
# Si se da una carpeta con CuentaCamaleonas.olean, también acepta el módulo completo.
set -eu
cd "$(dirname "$0")"
paquetes=${1:-../../gao20260920/formal/.lake/packages}
paquetes=$(cd "$paquetes" && pwd)
temporal=$(mktemp -d)
trap 'rm -rf "$temporal"' EXIT
export LEAN_PATH="$temporal"
lean --version | tee "$temporal/axiomas.txt"
if test -n "${2:-}"; then
    test -f "$2/CuentaCamaleonas.olean"
    LEAN_PATH="$LEAN_PATH:$(cd "$2" && pwd)"
else
    python3 -B extraer_base.py --salida "$temporal/CuentaCamaleonas.lean"
    (cd "$temporal" && lean -j2 -o CuentaCamaleonas.olean CuentaCamaleonas.lean)
fi
for paquete in "$paquetes"/*; do
    if test -d "$paquete/.lake/build/lib/lean"; then
        LEAN_PATH="$LEAN_PATH:$paquete/.lake/build/lib/lean"
    fi
done

revisar_copia() {
    nombre="$1"
    lean -j2 -o "$temporal/$nombre.olean" "$nombre.lean" > "$temporal/$nombre.log" 2>&1 || {
        cat "$temporal/$nombre.log"
        exit 1
    }
    if grep -E 'sorryAx|error:|warning:' "$temporal/$nombre.log"; then exit 1; fi
    tee -a "$temporal/axiomas.txt" < "$temporal/$nombre.log"
}
(cd ../ciclos && revisar_copia BandasLog)
for modulo in BloqueCopia AlturaCopia ParejaCopia DuracionCopia TasasCopia ProductoCopia MillonCopia; do
    revisar_copia "$modulo"
done
grep -Fq "'Camaleonas.longitud_cadenas' depends on axioms: [propext, Classical.choice, Quot.sound]" "$temporal/DuracionCopia.log"
grep -Fq "'Camaleonas.duracion_por_familia' depends on axioms: [propext, Classical.choice, Quot.sound]" "$temporal/ProductoCopia.log"
grep -Fq "'Camaleonas.millon_copia' depends on axioms: [propext, Classical.choice, Quot.sound]" "$temporal/MillonCopia.log"
python3 -B control_cadenas.py --longitud 11 > "$temporal/control.txt"
cmp "$temporal/control.txt" evidencia_cadenas.txt
cmp "$temporal/axiomas.txt" axiomas_cadenas.txt
