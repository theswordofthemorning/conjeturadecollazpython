#!/bin/sh
# Regenerar y compilar cada tabla en un directorio temporal vacío.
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
python3 -B descenso_ramas.py 4096 30000 6 --lean "$directorio/RamasTabla.lean" \
    > "$directorio/descenso.txt"
cmp "$directorio/descenso.txt" evidencia_descenso_ramas.txt
python3 -B propaga_ramas.py 1024 10 --lean "$directorio/TablaImpulso.lean" \
    > "$directorio/propaga.txt"
cmp "$directorio/propaga.txt" evidencia_propaga_ramas.txt

for modulo in Salidas PuenteFases Copa TresUnos LimitesTres ReduccionTres MapaFamilias \
    UnPasoMas InicioTernario DiferenciaTrece DesfaseTrece SaltoTrece BloquesTrece SieteRelojes Banda
do
    compilar_local "$modulo"
done
compilar_generado BandaDoce
compilar_generado BandaSeis
for modulo in BandaIntervalo BandaSiete BandaEscalas DescensoRamas
do
    compilar_local "$modulo"
done
compilar_generado RamasTabla
compilar_local FamiliaOnce
compilar_local PropagaRamas
compilar_generado TablaImpulso
compilar_local FallosRamas

compilar_local ParOnce
python3 -B control_par_once.py 4096
