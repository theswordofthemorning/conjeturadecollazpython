#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
e="$base/evidencia"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
case "$1" in
    datos)
        python3 -B -I "$c/intervaloVisita.py" --tabla "$e/minimos373.csv" --salida a \
            --fecha 389 --tritos 14 --bloque 14
        python3 -B -I "$c/potenciasVisita.py" --tabla "$e/minimos373.csv" --salida b \
            --fecha 389 --tritos 14
        cmp a b
        cmp a "$e/visitasCompletas.csv"
        python3 -B -I "$c/contrastarIntervalo.py" --evidencia "$e" --familias doce \
            --limite 128 --destinos 256 --peso 9
        cmp doce "$e/sociosCompletos.csv"
        ;;
    formal)
        python3 -B -I "$c/formalIntervalo.py" --tabla "$e/visitasCompletas.csv" \
            --destino formal > axiomas
        cmp axiomas "$e/intervaloAxiomas.txt"
        ;;
    *) echo "Uso: bash comprobarIntervalo.sh datos|formal" >&2; exit 2;;
esac
echo "Control terminado para $1"
