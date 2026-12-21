#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
if (($# != 2)) || ! [[ "$2" =~ ^([1-9]|1[012])$ ]]; then
    echo "Uso: bash comprobarRamas.sh columnas|puentes|signo|profundo|reserva|formal hilos" >&2
    exit 2
fi
modo=$1
hilos=$2
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
e="$base/evidencia"
d="$e/ramas"
padres="$base/../zorro20261213/padres_tres_20261215.txt"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
compilar_ramas() {
    g++ -std=c++17 -O3 -Wall -Wextra -Werror -fopenmp "$c/$1.cpp" -o "$1"
}
huella_ramas() {
    sha256sum "$1" | cut -c1-64 > valor
    cmp valor "$2.sha256"
}
columnas_ramas() {
    python3 -B -I "$c/izquierdaInicial.py" --avisos "$e/avisos.csv" > piloto
    cmp piloto "$d/izquierdaInicial.csv"
    compilar_ramas contarRamas
    ./contarRamas "$padres" "$e/sociosMinimos.csv" "$hilos" > columnas
    huella_ramas columnas "$d/columnas"
}
formar_puentes() {
    python3 -B -I "$c/umbralesAltura.py" --tritos 10 --vecino "$base/lean/TablaVecino.lean" \
        --salida aristas > inversas
    for nombre in iguales34 vueltaA vueltaB puente68 puenteSeparado; do
        compilar_ramas "$nombre"
    done
    ./iguales34 "$hilos" "$padres" pares
    huella_ramas pares "$e/pares34"
    ./vueltaA 15 aristas > uno
    ./vueltaB 15 aristas < inversas > dos
    cmp uno dos
    huella_ramas uno "$e/vueltas49"
    ./puente68 aristas pares uno < inversas > puente
    ./puenteSeparado aristas pares dos > otro
    cmp puente otro
    huella_ramas puente "$d/puente68"
}
consultar_ramas() {
    python3 -B -I "$c/repartirRamas.py" --inversas inversas --pares pares --evidencia "$e" \
        --pedidos pedidos --salida "$tmp" --tritos "$k" "$@"
}
unir_ramas() {
    python3 -B -I "$c/cruceRamas.py" --evidencia "$e" --tablas "$1" --ternarias columnas \
        --salida . --detallado "$2" "${@:3}"
}
case "$modo" in
    columnas) columnas_ramas;;
    puentes) formar_puentes;;
    formal)
        python3 -B -I "$c/formalSigno.py" --destino formal > axiomas
        cmp axiomas "$d/axiomas.txt"
        ;;
    reserva)
        echo "16 16 59048 2" > inicio
        echo "16 16 177146 2" > comienzo
        for nombre in unSigno palabrasSigno; do
            compilar_ramas "$nombre"
            "./$nombre" 10 "$hilos" inicio > "diez$nombre"
            g++ -std=c++17 -O3 -Wall -Wextra -Werror -fopenmp -DPISO_SIGNO \
                "$c/$nombre.cpp" -o reserva
            ./reserva 11 "$hilos" comienzo > "cota$nombre"
        done
        cmp diezunSigno diezpalabrasSigno
        cmp cotaunSigno cotapalabrasSigno
        python3 -B -I "$c/cotaSigno.py" --antes diezunSigno --reserva cotaunSigno \
            --evidencia "$e" > limite
        cmp limite "$d/reserva.csv"
        ;;
    signo|profundo)
        k=10
        if [[ "$modo" == profundo ]]; then k=13; fi
        columnas_ramas
        formar_puentes
        consultar_ramas
        compilar_ramas unSigno
        compilar_ramas palabrasSigno
        ./unSigno "$k" "$hilos" pedidos puente > cuenta
        ./palabrasSigno "$k" "$hilos" pedidos otro > contraste
        cmp cuenta contraste
        huella_ramas cuenta "$d/$k/respuestas"
        awk '$1==68 && $2==0 {print $5}' cuenta > larga
        awk '$2>0' cuenta > respuestas
        if [[ "$k" == 10 ]]; then
            compilar_ramas consultasAltura
            ./consultasAltura "$hilos" pedidos salidas > inicial
            cmp salidas "$e/salidasAltura.csv"
            cmp inicial respuestas
            awk -F, '$1==65535{print $NF}' "$e/avisos.csv" > esperado
            cmp esperado larga
        fi
        consultar_ramas --respuestas respuestas --larga larga
        if [[ "$k" == 13 ]]; then
            unir_ramas "$d/10" referencia
            unir_ramas . detalle --referencia referencia
        else
            unir_ramas . detalle
        fi
        python3 -B -I "$c/contrastarRamas.py" --tablas . --ternarias columnas --detalle detalle
        for nombre in ramasBinarias ramasMixtas unionRamas; do
            cmp "$nombre.csv" "$d/$k/$nombre.csv"
        done
        huella_ramas porRama14.csv "$d/$k/porRama14"
        ;;
    *) echo "Modo desconocido" >&2; exit 2;;
esac
echo "Control terminado para $modo"
