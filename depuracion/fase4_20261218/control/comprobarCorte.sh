#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
if ! [[ "$#" == 2 && "$1" == todo || "$#" == 4 && "$1" == desde68 ]] ||
    ! [[ "$2" =~ ^[1-5]$ ]]; then
    echo "Uso: bash comprobarCorte.sh todo hilos | desde68 hilos tabla68A respuestaPA" >&2
    exit 2
fi
if [[ -n "${F4_PUERTO:-}" ]]; then
    destino=$(realpath -m "$F4_PUERTO")
fi
modo=$1
hilos=$2
if [[ "$modo" == desde68 ]]; then
    tabla=$(realpath "$3")
    altas=$(realpath "$4")
fi
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
e="$base/evidencia"
d="$e/corte34"
padres="$base/../zorro20261213/padres_tres_20261215.txt"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
compilar_corte() {
    g++ -std=c++17 -O3 -Wall -Wextra -Werror -fopenmp "$c/$1.cpp" -o "$2" "${@:3}"
}
huella_corte() {
    sha256sum "$1" | cut -d' ' -f1 > valor
    cmp valor "${2:-$d/$1}.sha256"
}
python3 -B -I "$c/umbralesAltura.py" --tritos 10 --vecino "$base/lean/TablaVecino.lean" \
    --salida aristas > inversas
for nombre in iguales34 vueltaA vueltaB puente68 contarRamas; do
    compilar_corte "$nombre" "$nombre"
done
./iguales34 "$hilos" "$padres" pares
huella_corte pares "$e/pares34"
./vueltaA 15 aristas > vueltaUno
./vueltaB 15 aristas < inversas > vueltaDos
cmp vueltaUno vueltaDos
huella_corte vueltaUno "$e/vueltas49"
./puente68 aristas pares vueltaUno < inversas > puente
huella_corte puente "$e/ramas/puente68"
./contarRamas "$padres" "$e/sociosMinimos.csv" "$hilos" > columnas
huella_corte columnas "$e/ramas/columnas"
python3 -B -I "$c/repartirRamas.py" --inversas inversas --pares pares --evidencia "$e" \
    --pedidos pedidos --salida . --tritos 13
python3 -B -I "$c/citasPuerto.py" --inversas inversas --evidencia "$e" \
    --fichas pFichas.csv --pedidos pedidos > pLargas
huella_corte pFichas.csv
huella_corte pLargas
if [[ "$modo" == todo ]]; then
    for s in A B; do
        compilar_corte puertoSigno largo -DPROGRAMA_"$s" -Wno-unused-function
        ./largo "$hilos" pLargas "tabla68$s" > "respuestaP$s"
    done
    cmp tabla68A tabla68B
    cmp respuestaPA respuestaPB
else
    ln -s "$tabla" tabla68A
    ln -s "$altas" respuestaPA
fi
huella_corte tabla68A
huella_corte respuestaPA
awk '$1<=68' pedidos > cortas
awk -F, 'NR>1 && $2<=68{print $2,$3,$4,$5}' pFichas.csv >> cortas
sort -k1,1nr -k2,2nr -k3,3nr -k4,4nr cortas > pCortas
for s in A B; do
    compilar_corte consulta68 corto -DPROGRAMA_"$s" -Wno-unused-function
    ./corto "$hilos" pCortas tabla68A puente > "respuesta$s"
done
cmp respuestaA respuestaB
cat respuestaPA respuestaA > respuestas251
huella_corte respuestas251
python3 -B -I "$c/cruceRamas.py" --evidencia "$e" --tablas "$e/ramas/10" --ternarias columnas \
    --salida . --detallado referencia
python3 -B -I "$c/cruceRamas.py" --evidencia "$e" --tablas "$e/ramas/13" --ternarias columnas \
    --salida . --detallado previo --referencia referencia
cmp unionRamas.csv "$e/ramas/13/unionRamas.csv"
python3 -B -I "$c/saldoIntervalo.py" --evidencia "$e" --fichas pFichas.csv --pares pares \
    --respuestas respuestas251 --previo previo --ternarias columnas --salida .
cmp saldoIntervalo.csv "$e/saldoIntervalo.csv"
cmp unionIntervalo.csv "$e/unionIntervalo.csv"
compilar_corte corteVecino directo
compilar_corte corteVecino perdida -DCONTRASTE
./directo "$hilos" 34 aristas tabla68A pares vueltaUno < inversas > v34a
./perdida "$hilos" 34 aristas tabla68A pares vueltaDos < inversas > otro
cmp v34a otro
huella_corte v34a
for n in firmasCorte columnasCorte contrasteCorte; do
    compilar_corte "$n" "$n"
done
./firmasCorte 34 "$hilos" v34a firmas34 > clases34
huella_corte firmas34
huella_corte clases34
./columnasCorte firmas34 "$hilos" > ternA34
./contrasteCorte firmas34 "$hilos" "$padres" > ternB34
cmp ternA34 ternB34
huella_corte ternA34
python3 -B -I "$c/unirCorte.py" --evidencia "$e" --clases clases34 --prefijos v34a \
    --columnas ternA34 --previo previo --salida . --detalle detalle --corte 34
huella_corte detalle
cmp corte.csv "$d/corte.csv"
cmp union.csv "$d/union.csv"
if [[ -n "${F4_PUERTO:-}" ]]; then
    mkdir -- "$destino"
    cp inversas pares columnas detalle "$destino/"
    if [[ -n "${F4_PESO:-}" ]]; then
        cp aristas tabla68A v34a clases34 ternA34 vueltaUno puente "$destino/"
    fi
fi
echo "Control terminado para $modo"
