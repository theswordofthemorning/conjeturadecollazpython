#!/usr/bin/env bash
# Codex B. Rehacer en un directorio nuevo del HP.
set -euo pipefail
if [[ $# != 2 ]];then
    echo "Uso: bash CodexBRepetir9.sh laboratorio destino_local_nuevo" >&2
    exit 2
fi
c=$(cd "$(dirname "$0")" && pwd)
p=$(realpath "$1/depuracion/zorro20261213/padres_tres_20261215.txt")
mkdir -- "$2"
cd "$2"
g++ -O3 -std=c++17 -Wall -Wextra -Werror "$c/CodexBNueve.cpp" -o directa
g++ -O3 -std=c++17 -Wall -Wextra -Werror "$c/CodexBNueveF.cpp" -o firma
for j in 0 1 2 3 4 5;do
    ./directa 25 "$j" >"directa$j" 2>>logA
    ./firma 25 "$j" >"firma$j" 2>>logB
    cmp "directa$j" "firma$j"
done
cmp logA logB
python3 -I -B "$c/CodexBCertificados.py" . "$p" . |tee CodexBControl9.txt
python3 -I -B "$c/CodexBGenerar9.py" . CodexBTabla9.lean
sha256sum -c "$c/CodexBHuellas9.txt"
