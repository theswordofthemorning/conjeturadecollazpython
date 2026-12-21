#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 2 ]]; then
    echo "Uso: bash CodexBRepetir.sh laboratorio directorio_local_nuevo" >&2
    exit 2
fi
lab=$(realpath "$1")
b=$(cd "$(dirname "$0")" && pwd)
mkdir "$2"
cd "$2"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2 LEAN_PATH="$PWD"
cp "$b/CodexBAncho.lean" .
lean --version
lean -DautoImplicit=false -o CodexBAncho.olean CodexBAncho.lean
leanchecker -v CodexBAncho
mkdir original
cp "$lab"/depuracion/fase4_20261218/control/{firmasLargas,semillasCorte,bandasCorte}.cpp original/
python3 -I -B "$b/CodexBAmpliar.py" original ampliada
for d in original ampliada;do
    g++ -std=c++17 -O3 -Wall -Wextra -Werror -fopenmp "$d/firmasLargas.cpp" -o "$d/ensayo"
    python3 -I -B "$b/CodexBPrueba.py" "$d/ensayo" "$d/datos" > "$d/informe"
    cmp "$d/informe" "$b/CodexBPrueba.txt"
done
echo 'Coinciden las cinco listas de control'
