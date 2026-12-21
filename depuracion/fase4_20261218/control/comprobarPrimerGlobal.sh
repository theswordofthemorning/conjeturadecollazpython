#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
d="$base/evidencia/primerGlobal"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

if [[ "$#" == 1 && "$1" == formal ]]; then
    export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
    python3 -B -I "$c/formalCimas.py" --destino "$tmp/lean" --globales > "$tmp/axiomas.txt"
    cmp "$tmp/axiomas.txt" "$d/axiomas.txt"
elif [[ "$#" == 1 && "$1" == datos ]]; then
    tope=2788009000
    cd "$tmp"
    python3 -B -I - <<'PY' > piso
w = 0
for j in range(1, 379):
    while 3**w < 1 << j:
        w += 1
    print(w)
PY
    for tipo in Peso Sitio; do
        g++ -std=c++17 -O3 -Wall -Wextra -Werror -pedantic "$c/alturaPor$tipo.cpp" -o "$tipo"
        "./$tipo" "$tope" < piso | sort -n > "altas$tipo"
        for b in 1 27 128724 217740014 217740015; do
            "./$tipo" "$b" < piso | sort -n > borde
            awk -v B="$b" '$1<=B' "altas$tipo" | cmp - borde
        done
    done
    cmp altasPeso altasSitio
    python3 -B -I "$c/primerGlobal.py" --pesos altasPeso --sitios altasSitio \
        --tope "$tope" --plazo 448 --salida .
    for f in alturas bandas citas minimos; do cmp "$d/$f.csv" "$f.csv"; done
else
    echo "Uso: bash comprobarPrimerGlobal.sh formal | datos" >&2
    exit 2
fi
echo "Primeros inicios globales comprobados para $1"
