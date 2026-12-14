#!/bin/sh
# Rehacer los certificados sin reutilizar objetos Lean de sesiones anteriores.
set -eu
cd "$(dirname "$0")"
directorio=$(mktemp -d)
trap 'rm -rf "$directorio"' EXIT
export LEAN_PATH="$directorio"
lean --version

compilar_local() {
    lean -o "$directorio/$1.olean" "$1.lean"
}

compilar_generado() {
    (cd "$directorio" && lean -o "$1.olean" "$1.lean")
}

python3 -B banda_doce.py 768 --lean "$directorio/BandaDoce.lean" \
    --impares "$directorio/BandaSeis.lean" > "$directorio/doce.txt"
cmp "$directorio/doce.txt" evidencia_banda_doce.txt
python3 -B banda_quince.py 128 6 --lean "$directorio/BandaRutas.lean" > "$directorio/quince.txt"
cmp "$directorio/quince.txt" evidencia_banda_quince.txt

for modulo in Salidas PuenteFases Copa TresUnos LimitesTres ReduccionTres MapaFamilias \
    UnPasoMas InicioTernario DiferenciaTrece DesfaseTrece SaltoTrece BloquesTrece SieteRelojes Banda
do
    compilar_local "$modulo"
done
compilar_generado BandaDoce
compilar_generado BandaSeis
for modulo in BandaIntervalo BandaSiete BandaEscalas BandaQuince
do
    compilar_local "$modulo"
done
compilar_generado BandaRutas
compilar_local BandaRecortes
