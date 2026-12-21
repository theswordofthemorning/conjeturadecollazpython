#!/usr/bin/env bash
# Codex B. Cruza los pesos de 15 de Codex B con las columnas de F4-310.
set -euo pipefail
export LC_ALL=C.UTF-8
if [[ $# -lt 4 || $# -gt 5 ]];then
    echo "Uso: bash CodexBRepetir36.sh laboratorio vecino quince salida_local_nueva [tablas_locales_36]" >&2
    exit 2
fi
b=$(cd "$(dirname "$0")" && pwd)
lab=$(realpath "$1")
v="$lab/codexB/CodexBVecino"
d=$(realpath "$2")
p=$(realpath "$3")
if [[ $# == 5 ]];then cache=$(realpath "$5");fi
mkdir -- "$4"
cd "$4"
c="$lab/depuracion/fase4_20261218/control"
mkdir control
cp "$c"/{desdoblarCorte,firmasLargas,bandasCorte,semillasCorte,semillasRamas,progresionRamas,columnasCorte,contrasteCorte,unSigno,palabrasSigno,directoAltura}.cpp control/
cp "$c"/{saldoImpar,saldoLargas,proyectarLargas,cuadrarCatorce,inicioDesdeCero,leerVisitas,intervaloVisita,cruceRamas}.py control/
sed '/^int main(/,$d' "$v/CodexBRetorno.cpp" >control/motorRetorno.h
sha256sum --check "$b/CodexBFuentes36.txt"
if [[ $# == 5 ]];then
    for x in prefijos contraste36 listas claves ta tb; do ln -s "$cache/$x" "$x";done
else
compilar_corte_b() {
    g++ -std=c++17 -O3 -march=native -fopenmp -Wall -Wextra -Werror -Wno-unused-function -Icontrol "$@"
}
for a in DIRECTO CONTRASTE; do compilar_corte_b -D"$a" control/desdoblarCorte.cpp -o "$a";done
for f in firmasLargas columnasCorte contrasteCorte;do compilar_corte_b "control/$f.cpp" -o "$f";done
./DIRECTO 3 36 "$d/aristas" "$p/fr15" "$d/pares" "$d/vueltaUno" "$v/CodexB300.txt" <"$d/inversas" >prefijos
cmp control68 "$p/tb15"
./firmasLargas 36 3 prefijos listas >claves
./columnasCorte listas 3 >ta
./contrasteCorte listas 3 "$lab/depuracion/zorro20261213/padres_tres_20261215.txt" >tb
cmp ta tb
./CONTRASTE 3 36 "$d/aristas" "$p/fr15B" "$d/pares" "$d/vueltaDos" "$v/CodexB300.txt" <"$d/inversas" >contraste36
cmp control68 "$p/tb15B"
fi
cmp prefijos contraste36
cmp ta tb
wc -l prefijos claves ta
sha256sum claves ta
mkdir viejo
ln -s "$p/v15" viejo/v300p
ln -s "$d/clases34" "$d/ternA34" viejo/
python3 -I -B control/saldoLargas.py --fecha 36 --datos . --previo "$p/c15/detalle" --salida .
python3 -I -B control/proyectarLargas.py --fecha 36 --datos . --corte viejo
sha256sum --check "$b/CodexBHuellas36.txt"
cmp saldo.csv "$b/CodexBSaldo36.csv"
cmp union.csv "$b/CodexBUnion36.csv"
cmp cambios.csv "$b/CodexBCambios36.csv"
cmp piloto.csv "$b/CodexBPiloto36.csv"
