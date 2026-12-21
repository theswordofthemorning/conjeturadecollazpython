#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
e="$base/evidencia"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
case "${1:-}" in
    datos)
        python3 -B -I "$c/franjaA.py" --techos 1 2 3 4 5 6 7 8 9 10 11 12 14 16 19 23 \
            32 40 53 64 96 128 192 256 389 512 768 1024 --minimo 1 --maximo 40 \
            --paso 1 --final 8 --ahorro 130 --testigos casos --salida cotas
        cmp casos "$e/capasFranja.csv"
        cmp cotas "$e/franjas.csv"
        python3 -B -I "$c/franjaB.py" --tabla cotas --testigos casos --exhaustivo 12
        ;;
    formal)
        python3 -B -I "$c/formalFranja.py" --testigos "$e/capasFranja.csv" \
            --techos 32 64 --destino formal > axiomas
        cmp axiomas "$e/franjaAxiomas.txt"
        ;;
    *) echo "Uso: bash comprobarFranja.sh datos|formal" >&2; exit 2;;
esac
echo "Control terminado para $1"
