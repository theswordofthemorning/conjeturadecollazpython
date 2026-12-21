#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
e="$base/evidencia"
c="$base/control"
d="$e/siguientes"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
if (( $# != 2 )) || ! [[ "$2" =~ ^[1-8]$ ]]; then
    echo "Uso: bash comprobarSiguientes.sh datos|formal hilos" >&2
    exit 2
fi
hilos=$2
if [[ "$1" == formal ]]; then
    export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
    python3 -B -I "$c/formalSiguientes.py" --destino "$tmp/lean" --trabajos "$hilos" \
        --tabla "$d/nuevos.csv" > "$tmp/axiomas.txt"
    cmp "$tmp/axiomas.txt" "$d/axiomas.txt"
elif [[ "$1" == datos ]]; then
    for v in siguienteGiro contrastarSiguiente; do
        g++ -std=c++17 -O3 -Wall -Wextra -Werror -fopenmp "$c/$v.cpp" -o "$tmp/$v"
    done
    python3 -B -I - <<'PY' > "$tmp/pisos"
for j in range(689):
    w = next(i for i in range(j+2) if 3**i > 2**j)
    assert w == 4961*j//7863+1
    if j <= 389:
        print(w)
PY
    op=(--minimos "$e/minimos373.csv" --perfil "$e/racha/perfilRacha.csv" --fecha 389
        --tritos 14 --salida "$tmp" --intervalos "$tmp/intervalos")
    python3 -B -I "$c/siguientes.py" "${op[@]}" --giro "$tmp/siguienteGiro" \
        --bits 35 --profundidad 12 --hilos "$hilos"
    "$tmp/contrastarSiguiente" "$tmp/pisos" "$tmp/intervalos" "$hilos"
    python3 -B -I "$c/validarSiguientes.py" "${op[@]}" --descenso 2048
    for v in arboles nuevos plazos primeros resumen; do
        cmp "$tmp/$v.csv" "$d/$v.csv"
    done
else
    echo "Uso: bash comprobarSiguientes.sh datos|formal hilos" >&2
    exit 2
fi
echo "Control de primeros parámetros abiertos completo para $1"
