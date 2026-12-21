#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 2 ]];then
    echo 'Uso: bash CodexBRepetir.sh laboratorio salida_local_nueva' >&2
    exit 2
fi
c=$(cd "$(dirname "$0")" && pwd)
e="$(realpath "$1")/depuracion/fase4_20261218/evidencia"
mkdir -- "$2"
cd "$2"
python3 -B -I "$c/CodexBMarcha.py" 76 >a
python3 -B -I "$c/CodexBVuelta.py" 76 >b
cmp a b
sha256sum --check "$c/CodexBHuella.txt"
python3 -B -I "$c/CodexBEntornos.py" --tabla a --evidencia "$e" |tee resumen
cmp resumen "$c/CodexBEntornos.txt"
