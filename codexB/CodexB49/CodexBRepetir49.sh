#!/usr/bin/env bash
# Codex B. Conservar los tres contadores por hoja antes de volver a la fecha 36.
set -euo pipefail
export LC_ALL=C.UTF-8
if [[ $# -lt 8 || $# -gt 9 ]];then
    echo "Uso: bash CodexBRepetir49.sh laboratorio vecino todos quince treintayseis intermedia plena salida_local_nueva [tablas_locales_49]" >&2
    exit 2
fi
c=$(cd "$(dirname "$0")" && pwd)
lab=$(realpath "$1")
d=$(realpath "$2")
j=$(realpath "$3")
p=$(realpath "$4")
k=$(realpath "$5")
m=$(realpath "$6")
t=$(realpath "$7")
v="$lab/codexB/CodexBVecino"
i="$lab/codexB/CodexBIntermedia"
if [[ $# == 9 ]];then cache=$(realpath "$9");fi
mkdir -- "$8"
cd "$8"
mkdir control finalB
cp "$k"/control/{motorRetorno.h,directoAltura.cpp} control/
cp "$m/palabrasSigno.cpp" control/
compilar_escalon_b() {
    g++ -std=c++17 -O3 -march=native -fopenmp -Icontrol -Wall -Wextra -Werror -Wno-unused-function "$@" -lgmpxx -lgmp
}
compilar_escalon_b -DCONTRASTE "$c/CodexB49.cpp" -o escalonb
compilar_escalon_b "$c/CodexB49.cpp" -o escalona
compilar_escalon_b "$i/CodexBColumnas.cpp" -o columnas
if [[ $# == 9 ]];then
    for f in prefijosA prefijosB;do ln -s "$cache/$f" "$f";done
else
    ./escalonb 4 "$d/aristas" "$v/CodexB300.txt" "$p/fr15B" "$k/contraste36" "$m/nuevoB36" "$d/vueltaDos" "$m/capa49" - prefijosB <"$d/inversas"
    cmp control68 "$p/tb15B"
    ./escalona 5 "$d/aristas" "$v/CodexB300.txt" "$p/fr15" "$k/prefijos" "$m/nuevo15_36" "$d/vueltaUno" "$m/capa49" "$j/control" prefijosA <"$d/inversas"
    cmp control68 "$p/tb15"
fi
cmp prefijosA prefijosB
python3 -I -B "$i/CodexBMezcla.py" --corte "$k" --primera "$m/mixta/prefijos" --segunda prefijosB --previo "$t/J23/detalle" --salida finalB | tee finalB/resultado
cmp prefijosB finalB/prefijos
./columnas "$m/mixta/prefijos" prefijosA "$k/claves" finalB/prefijos "$k/tb" >finalB/control
cut -d, -f1,2,4 finalB/saldo.csv |cmp - finalB/control
cmp finalB/resultado "$c/CodexBResultado49.txt"
cmp finalB/saldo.csv "$c/CodexBSaldo49.csv"
cmp finalB/union.csv "$c/CodexBUnion49.csv"
sha256sum --check "$c/CodexBHuellas49.txt"
