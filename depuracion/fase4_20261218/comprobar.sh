#!/usr/bin/env bash
# Se generan resultados en un directorio temporal y se comparan con las capturas.
set -euo pipefail
export LC_ALL=C.UTF-8
a=$(cd "$(dirname "$0")" && pwd)
z="$a/../zorro20261213"
raton="$a/../raton20261212"
lista="$z/padres_tres_20261215.txt"
e="$a/evidencia"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
captura() {
    local archivo=$1
    shift
    local orden=$1
    shift
    python3 -B -I "$a/control/$orden" "$@" > "$archivo"
    cmp "$e/$archivo" "$archivo"
    echo "Coincide $archivo"
}
control_lean() {
    : "${LEAN_PATH:?Hacen falta las bibliotecas Mathlib de Lean 4.35.0-rc2 en LEAN_PATH}"
    export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2 LEAN_NUM_THREADS=1
    export LEAN_PATH="$tmp:$LEAN_PATH"
    lean --version | tee axiomas.txt
    grep -q 'version 4.35.0-rc2,' axiomas.txt
    for archivo in "$raton"/{Salidas,PuenteFases}.lean "$z"/{Reinicios,TresCimas}.lean \
                   "$a"/lean/{EntreMapas,SalidasJuntas,SegundaVuelta,Relevo,Cuatro}.lean \
                   "$a"/lean/{Altura,EncuentroElegido,EntradaCiudad,Ciudad}.lean \
                   "$raton/Contraofensiva.lean" "$z/QuinceMenos.lean" "$a"/lean/{PadresCiudad,Precision,Mitad,Preparar,Escala,TrasCorte,TablaAlta,ColaAlta,RamasAltas,CuentaAlta,SaldoSigno,Terminal,DensidadAlta,SeisEstados,Regresos,PalabrasBarrera,PrimerCruce}.lean; do
        mod=$(basename "$archivo" .lean)
        cp "$archivo" .
        if ! lean -j1 -s 131072 -DautoImplicit=false -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1; then
            cat "$mod.log" >&2
            return 1
        fi
        if grep -E 'sorryAx|uses .sorry|lean.ofReduceBool|^.*error:' "$mod.log"; then return 1; fi
        if [[ "$archivo" == "$a/lean/"* ]]; then
            test "$(grep -c '^#print axioms ' "$mod.lean")" = "$(grep -Ec 'depends on axioms|does not depend on any axioms' "$mod.log")"
            grep -E 'depends on axioms|does not depend on any axioms' "$mod.log" >> axiomas.txt
        fi
        echo "Verificado $mod"
    done
    diff -u <(tail -n +2 "$e/axiomas.txt") <(tail -n +2 axiomas.txt)
}
controles() {
    captura 01.txt escena.py --resto 212383 --indices 0
    captura 02.txt pareja.py --cantidad 1048576
    captura 03.txt barrios.py --padres "$lista"
    captura 04.txt ciudad.py --padres "$lista" --periodos 128
    captura 05.txt raices.py --bits 512
    captura 06.txt especie.py --tope 64
    captura 07.csv vueltas.py --tope 22
    captura 09.txt denominador.py --tope 14
    captura 11.txt vecinos.py --bits 15
    captura 12.txt traslacion.py --bits 22
    captura 13.txt segunda.py --tope 18 --limite 200000
    captura 14.txt cinco.py --padres "$lista" --vueltas 127 --cantidad 128
    bash "$a/control/cortes.sh" > 16.csv
    cmp "$e/16.csv" 16.csv
    captura 17.csv ganancia.py --cortes 16.csv --detalle 17_estados.csv --fin 128
    cmp "$e/17_estados.csv" 17_estados.csv
    captura 18.txt fisico.py --cortes 16.csv --ganancia 17.csv --h 46
    captura 19.txt relevo.py --padres "$lista" --vueltas 9 10 12 16 32 64 128 256 --casos 2048
}
nuevas() {
    captura 22.txt coeficientes.py --bits 15
    captura 23.txt cuatro.py --padres "$lista" --vueltas 9 10 11 13 32 81 128 384 --casos 2048
    captura 25.txt entrada.py --padres "$lista" --vueltas 9 10 11 12 --indices 0
    captura 26.txt encima.py --padres "$lista" --casos 25,0,3 26,0,1 26,0,3 26,1,1 27,7,3 29,18,1 64,32,3 128,64,1
}
descuentos() {
    if [[ -n "${2:-}" ]]; then
        bash "$a/control/ciudad30.sh" "$2" > 28.csv
    else
        bash "$a/control/ciudad30.sh" > 28.csv
    fi
    cmp "$e/28.csv" 28.csv
    captura 29.txt persisten.py --tabla 28.csv --detalle 29.csv --tope 93
    cmp "$e/29.csv" 29.csv
}
precision() {
    local base="$z/cruce20261218/evidencia"
    local c
    captura 30.txt cortas.py --padres "$lista" --tope 29
    captura 31.txt acortar.py --tabla "$e/28.csv" --previo "$e/17.csv"
    captura 32.txt creciente.py --tabla "$base/per30.csv" --base "$base/plazos.csv" --fin 46 --maximos 6 7 8
    for c in pesoInicial sitios citasFisicas; do
        g++ -std=c++17 -Wall -Wextra -O3 "$a/control/$c.cpp" -o "$c"
    done
    echo D,j,resto > 33.csv
    for c in 6 7 8 10 13 16 19 22; do
        ./pesoInicial "$base/per30.csv" "$c" "fin$c.csv" >> 33.csv
    done
    cmp 33.csv "$e/33.csv"
    cmp fin22.csv "$e/33_final.csv"
    ./sitios fisico.csv
    captura 34.txt celdas.py --tabla "$base/per30.csv" --fisico fisico.csv --codigos fin22.csv --cortes 33.csv
    captura 36.txt cruceCitas.py --cinco "$e/16.csv" --ciudad "$e/28.csv" --restos 33.csv
    ./citasFisicas "$e/16.csv" "$e/28.csv" > 37.csv
    cmp 37.csv "$e/37.csv"
    captura 37.txt sumarCitas.py --fisica 37.csv --cruce 36.txt --restantes 33.csv
}
corte() {
    local base="$z/cruce20261218/evidencia"
    local c
    captura 38.txt margenCasas.py --m30 "$base/m30.csv" --per30 "$base/per30.csv" --continuaciones "$e/33_final.csv" --entradas "$e/28.csv"
    shift
    bash "$a/control/ciudad30.sh" --unos "$@" > 39.csv
    cmp 39.csv "$e/39.csv"
    captura 39.txt masasUnos.py --unos 39.csv --anteriores "$e/28.csv"
    captura 40.txt trasCorte.py --tabla 39.csv --casos 30,1 30,3 30,4 46,4 47,5 64,9 128,21 256,128
    captura 42.txt separar.py --unos 39.csv --ciudad "$e/28.csv"
    for c in pesoInicial sitios citasFisicas; do
        g++ -std=c++17 -Wall -Wextra -O3 "$a/control/$c.cpp" -o "$c"
    done
    ./pesoInicial "$base/per30.csv" 22 precios.csv llegan.csv > cuentas.csv
    cmp cuentas.csv <(grep '^22,' "$e/33.csv")
    cmp precios.csv "$e/33_final.csv"
    ./sitios fisico.csv llegan2.csv
    cmp fisico.csv "$e/33_final.csv"
    cmp llegan.csv llegan2.csv
    ./citasFisicas "$e/16.csv" "$e/28.csv" cinco.csv > nuevas.csv
    cmp nuevas.csv "$e/37.csv"
    captura 43.txt agrupar46.py --per30 "$base/per30.csv" --tabla "$e/16.csv" --codigos llegan.csv --fisicos llegan2.csv --cinco46 cinco.csv --detalle 43.csv
    cmp 43.csv "$e/43.csv"
    captura 44.txt doble46.py --original "$base/per30.csv" --llegada llegan2.csv --descuento cinco.csv --grupos 43.csv
}
uniforme() {
    captura 46.txt franja.py --bases 1 2 4 --pasos 6 12 24 48 96
    captura 47.txt potencial.py --unidad 1000000 --ensayos 4,0 4,4 4,12 4,24 8,4 8,8 8,16 8,32 16,8 16,32 16,64 32,64 64,128 32,32 --tabla 47.csv
    cmp "$e/47.csv" 47.csv
    captura 49.txt signo46.py --tabla "$e/43.csv"
    captura 51.txt relojUno.py --tabla "$e/43.csv" --topes 0 1 2 4 8 16 32 64 128 256 512 1024 --detalle 51.csv
    cmp "$e/51.csv" 51.csv
}
regresos() {
    captura 53.txt regresos.py --bases 2 3 4 5 6 --anchos 1 4 8 12 16 32 64 96 128 --fisico 12
    captura 55.txt barrera.py --anchos 1 6 8 12 16 32 46 64 96 128 195 256 384 512 --fisico 16 --detalle 55.csv
    cmp "$e/55.csv" 55.csv
}
case "${1:-planilla}" in
    planilla) python3 -B -I "$a/control/planilla.py" ;;
    cuentas) controles ;;
    nuevas) nuevas ;;
    descuentos) descuentos "$@" ;;
    precision) precision ;;
    corte) corte "$@" ;;
    uniforme) uniforme ;;
    regresos) regresos ;;
    lean) control_lean ;;
    *) echo 'Elegir planilla, cuentas, nuevas, descuentos, precision, corte, uniforme, regresos o lean' >&2; exit 2 ;;
esac
