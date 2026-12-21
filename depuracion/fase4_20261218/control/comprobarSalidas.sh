#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
e="$base/evidencia"
c="$base/control"
d="$e/salidas"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
if [[ "$#" == 1 && "$1" == formal ]]; then
    export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
    python3 -B -I "$c/formalSalidas.py" --destino "$tmp/lean" > "$tmp/axiomas.txt"
    cmp "$tmp/axiomas.txt" "$d/axiomas.txt"
elif [[ "$#" == 1 && "$1" == datos ]]; then
    op=(--perfil "$e/racha/perfilRacha.csv" --fecha 389 --tritos 14 --bits 4)
    python3 -B -I "$c/ventanaBandas.py" --tabla "$e/visitasCompletas.csv" "${op[@]}" \
        --bloque 14 --salida "$tmp/ventanas.csv"
    python3 -B -I "$c/potenciasBandas.py" --minimos "$e/minimos373.csv" "${op[@]}" \
        --salida "$tmp/potencias.csv"
    cmp "$tmp/ventanas.csv" "$tmp/potencias.csv"
    python3 -B -I "$c/perfilSalidas.py" --tabla "$e/visitasCompletas.csv" "${op[@]}" \
        --ventanas "$tmp/ventanas.csv" --bordes 512 --reloj 10 --salida "$tmp"
    for f in ventanas minimos salidas bordes; do
        cmp "$tmp/$f.csv" "$d/$f.csv"
    done
else
    echo "Uso: bash comprobarSalidas.sh datos | formal" >&2
    exit 2
fi
echo "Control de bandas completo para $1"
