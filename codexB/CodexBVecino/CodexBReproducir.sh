#!/usr/bin/env bash
# Codex B. Reproducción del recuento de la cabecera 65535 en una carpeta local.
# Los ficheros de entrada del laboratorio se leen sin alterarlos.
set -euo pipefail
export LC_ALL=C.UTF-8
if [[ $# -lt 3 || $# -gt 4 || ! "$2" =~ ^[1-5]$ ]]; then
    echo "Uso: bash CodexBReproducir.sh laboratorio hilos carpeta_local [carpeta_de_fronteras]" >&2
    exit 2
fi
lab=$(realpath "$1")
hilos=$2
d=$(cd "$(dirname "$0")" && pwd)
f="$lab/depuracion/fase4_20261218"
e="$f/evidencia"
c="$f/control"
padres="$lab/depuracion/zorro20261213/padres_tres_20261215.txt"
if [[ $# == 4 ]]; then
    cache=$(realpath "$4")
fi
mkdir -- "$3"
cd "$3"
mkdir control
for i in corteVecino directoAltura palabrasSigno unSigno alturaVecino iguales34 vueltaA vueltaB semillasCorte bandasCorte firmasCorte columnasCorte contrasteCorte progresionRamas semillasRamas; do
    cp "$c/$i.cpp" control/
done
compilar_codex_b() {
    g++ -std=c++17 -Wall -Wextra -Werror -Wno-unused-function -O3 -march=native -fopenmp -Icontrol "$@"
}
verificar_huella_codex_b() {
    sha256sum "$1" | cut -d' ' -f1 | cmp - "$2.sha256"
}
python3 -B -I "$c/umbralesAltura.py" --tritos 10 --vecino "$f/lean/TablaVecino.lean" --salida aristas > inversas
for i in iguales34 vueltaA vueltaB corteVecino firmasCorte columnasCorte contrasteCorte; do
    compilar_codex_b "control/$i.cpp" -o "$i"
done
./iguales34 "$hilos" "$padres" pares
verificar_huella_codex_b pares "$e/pares34"
./vueltaA 15 aristas > vueltaUno
./vueltaB 15 aristas < inversas > vueltaDos
cmp vueltaUno vueltaDos
verificar_huella_codex_b vueltaUno "$e/vueltas49"
if [[ $# == 4 ]]; then
    for i in tabla68A tabla68B frontera69A frontera69B; do
        cp "$cache/$i" .
    done
else
    compilar_codex_b "$d/CodexBFrontera.cpp" -o motorA
    compilar_codex_b "$d/CodexBFrontera.cpp" -DSEGUNDA -o motorB
    ./motorA "$hilos" frontera69A tabla68A
    ./motorB "$hilos" frontera69B tabla68B
fi
cmp tabla68A tabla68B
cmp frontera69A frontera69B
verificar_huella_codex_b tabla68A "$e/corte34/tabla68A"
sha256sum -c "$d/CodexBHuellasFrontera.txt"
./corteVecino "$hilos" 34 aristas tabla68A pares vueltaUno < inversas > v34a
./firmasCorte 34 "$hilos" v34a firmas34 > clases34
./columnasCorte firmas34 "$hilos" > ternA34
./contrasteCorte firmas34 "$hilos" "$padres" > ternB34
cmp ternA34 ternB34
for i in v34a firmas34 clases34 ternA34; do
    verificar_huella_codex_b "$i" "$e/corte34/$i"
done
python3 -B -I "$d/CodexBSeleccion.py" --base aristas --estados 300 > CodexB300.txt
cmp CodexB300.txt "$d/CodexB300.txt"
python3 -B -I "$d/CodexBCopia.py" --control control --destino m300 --estados 300
for modo in directo contraste; do
    opciones=()
    if [[ "$modo" == contraste ]]; then
        opciones+=(-DCONTRASTE)
    fi
    compilar_codex_b m300/corteVecino.cpp -o "corto$modo" "${opciones[@]}"
    compilar_codex_b "$d/CodexBRetorno.cpp" -o "largo$modo" "${opciones[@]}"
done
./cortodirecto "$hilos" 34 CodexB300.txt tabla68A pares vueltaUno < inversas > v300
./cortocontraste "$hilos" 34 CodexB300.txt tabla68B pares vueltaDos < inversas > v300b
cmp v300 v300b
./largodirecto "$hilos" 34 aristas frontera69A pares vueltaUno CodexB300.txt < inversas > v300p
cmp control68 tabla68A
./largocontraste "$hilos" 34 aristas frontera69B pares vueltaDos CodexB300.txt < inversas > v300pb
cmp control68 tabla68B
cmp v300p v300pb
for n in 300 300p; do
    python3 -B -I "$d/CodexBSaldo.py" --antes v34a --nueva "v$n" --clases clases34 --columnas ternA34 \
        --evidencia "$e" --saldo "CodexBSaldo$n.csv" --union "CodexBUnion$n.csv" > "CodexBSaldo$n.txt"
    for i in "CodexBSaldo$n.csv" "CodexBUnion$n.csv" "CodexBSaldo$n.txt"; do
        cmp "$i" "$d/$i"
    done
    sha256sum -c "$d/CodexBHuellas$n.txt"
done
echo "Verificada la cabecera 65535 en los quince niveles"
