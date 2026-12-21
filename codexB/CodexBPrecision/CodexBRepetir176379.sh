#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
if [[ $# != 4 ]];then
  echo 'Uso: bash CodexBRepetir176379.sh laboratorio datos_vecino datos_cinco directorio_local_nuevo' >&2
  exit 2
fi
c=$(cd "$(dirname "$0")" && pwd)
lab=$(realpath "$1")
d=$(realpath "$2")
p=$(realpath "$3")
f="$lab/depuracion/fase4_20261218"
mkdir "$4"
cd "$4"
mkdir insumos
cp "$f"/control/{inicioDesdeCero.py,leerVisitas.py,consulta68.cpp,unSigno.cpp,palabrasSigno.cpp,directoAltura.cpp} insumos/
sha256sum "$d/pares" | cut -d' ' -f1 | cmp - "$f/evidencia/pares34.sha256"
sha256sum "$p/tb13" | cut -d' ' -f1 | cmp - "$f/evidencia/corte34/tabla68A.sha256"
sha256sum "$p/tb14" | cut -d' ' -f1 | cmp - <(awk '$2=="tb14"{print $1}' "$c/CodexBHuellas14.txt")
op=(--control insumos --inversas "$d/inversas" --pares "$d/pares" --pedidos p176)
python3 -B -I "$c/CodexB176379.py" "${op[@]}"
for s in A B; do
    g++ -std=c++17 -O3 -march=native -fopenmp -Wall -Wextra -Werror -Wno-unused-function \
        "-DPROGRAMA_$s" insumos/consulta68.cpp -o consultar
    for k in 13 14; do
        ./consultar 2 p176 "$p/tb$k" > "p176_$k$s"
    done
done
cmp p176_13A p176_13B
cmp p176_14A p176_14B
python3 -I -B "$c/CodexB176379.py" "${op[@]}" --cuentas p176_13A p176_14A > resultado
cmp resultado "$c/CodexB176379.txt"
cat resultado
