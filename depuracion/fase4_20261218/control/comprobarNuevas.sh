#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
e="$base/evidencia"
d="$e/nuevas"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
if [[ "$#" == 1 && "$1" == formal ]]; then
    export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
    python3 -B -I "$c/formalNuevas.py" --destino "$tmp/lean" \
        --directas "$d/directas.csv" --arboles "$e/siguientes/arboles.csv" > "$tmp/axiomas.txt"
    cmp "$tmp/axiomas.txt" "$d/axiomas.txt"
    exit 0
fi
if ! [[ "$#" == 3 && "$1" =~ ^(todo|saldo)$ && "$2" =~ ^[1-5]$ ]]; then
    echo "Uso: bash comprobarNuevas.sh formal | todo|saldo hilos directorio_de_corte" >&2
    exit 2
fi
corte=$(realpath "$3")
cd "$tmp"
huella_nuevas() {
    sha256sum "$1" | cut -d' ' -f1 > valor
    cmp valor "$2.sha256"
}
huella_nuevas "$corte/detalle69" "$e/peso69/detalle69"
huella_nuevas "$corte/pares" "$e/pares34"
huella_nuevas "$corte/columnas" "$e/ramas/columnas"
huella_nuevas "$corte/puente" "$e/ramas/puente68"
huella_nuevas "$corte/tabla68A" "$e/corte34/tabla68A"
python3 -B -I "$c/umbralesAltura.py" --tritos 10 --vecino "$base/lean/TablaVecino.lean" \
    --salida aristas > inversas
op=(--inversas inversas --evidencia "$e" --pares "$corte/pares")
python3 -B -I "$c/familiasNuevas.py" "${op[@]}" --salida .
python3 -B -I "$c/ordenNuevas.py" "${op[@]}" --familias familias.csv --salida orden.csv
for p in directas familias exclusiones orden; do
    cmp "$p.csv" "$d/$p.csv"
done
g++ -std=c++17 -Wall -Wextra -Werror -O3 "$c/columnasNuevas.cpp" -o puntuales
./puntuales orden.csv
for v in A B; do
    for n in consulta68 consultaFinal puertoSigno; do
        if [[ $n == puertoSigno && $1 != todo ]]; then continue; fi
        g++ -O3 -std=c++17 -Wall -Wextra -Werror -Wno-unused-function -fopenmp \
            "-DPROGRAMA_$v" "$c/$n.cpp" -o "$n"
    done
    ./consulta68 "$2" cortas "$corte/tabla68A" "$corte/puente" > "bajas$v"
    awk '$1==389' largas | ./consultaFinal > "final$v"
    if [[ "$1" == todo ]]; then
        ./puertoSigno "$2" largas "tabla$v" > "altas$v"
        cmp "tabla$v" "$corte/tabla68A"
    else
        awk '$1>68' "$d/respuestas" > "altas$v"
    fi
done
for p in altas bajas final; do cmp "${p}A" "${p}B"; done
op=(--evidencia "$e" --previo "$corte/detalle69" --salida . --detalle detalle)
python3 -B -I "$c/saldoNuevas.py" "${op[@]}" --bajas bajasA --altas altasA --final finalA \
    --columnas "$corte/columnas"
python3 -B -I "$c/contrasteNuevas.py" "${op[@]}" --bajas bajasB --altas altasB --final finalB \
    --pares "$corte/pares" --ternarias "$corte/columnas"
for p in saldo.csv union.csv respuestas; do cmp "$p" "$d/$p"; done
huella_nuevas detalle "$d/detalle"
if [[ -n "${F4_PESO:-}" ]]; then
    cp detalle "$corte/detalleNuevas"
fi
echo "Control de las familias y los nuevos saldos completo para $1"
