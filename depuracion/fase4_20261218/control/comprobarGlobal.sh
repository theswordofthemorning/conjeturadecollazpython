#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
e="$base/evidencia/global"
b="$base/../../codexB/CodexBGlobal"
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT

if (( $# != 1 )); then
    echo "Uso: bash comprobarGlobal.sh datos | formal" >&2
    exit 2
fi
(cd "$b" && sha256sum --check "$e/lecturasB.sha256")
if [[ $1 == formal ]]; then
    export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
    python3 -B -I "$c/formalGlobal.py" --destino "$d/lean" --referencia "$b" > "$d/axiomas.txt"
    cmp "$d/axiomas.txt" "$e/axiomas.txt"
elif [[ $1 == datos ]]; then
    for n in energia columnas centros; do
        g++ -std=c++17 -O3 -Wall -Wextra -Werror "$c/${n}Global.cpp" -o "$d/$n"
    done
    python3 -B -I "$c/prepararGlobal.py" --salida "$d/costes"
    "$d/energia" base "$d/costes" "$d"
    "$d/energia" avisos "$d/costes" "$d"
    for a in 1 4 5 7 8; do
        "$d/columnas" "$a" > "$d/col$a.txt"
    done
    (cd "$d" && sha256sum --check "$e/matrices.sha256")
    "$d/centros" "$d/costes" "$d" 15
    mkdir "$d/contraste"
    python3 -B -I "$c/contrastarCentros.py" --datos "$d" --destino "$d/contraste" --corte 15
    for t in interseccion centros; do
        cmp "$d/$t.csv" "$d/contraste/$t.csv"
    done
    python3 -B -I "$c/saldoGlobal.py" --datos "$d" --corte 15 --horizonte 128
    python3 -B -I "$c/contrastarGlobal.py" --datos "$d" --referencia "$b" --horizonte 128
    for t in base.txt interseccion.csv centros.csv pasos.csv largos.csv saldo.csv; do
        cmp "$d/$t" "$e/$t"
    done
else
    echo "Uso: bash comprobarGlobal.sh datos | formal" >&2
    exit 2
fi
echo "Control de bandas a toda precisión completo para $1"
