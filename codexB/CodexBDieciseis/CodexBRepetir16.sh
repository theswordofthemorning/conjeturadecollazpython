#!/usr/bin/env bash
# Codex B. Todas las escrituras van al destino local nuevo.
set -euo pipefail
export LC_ALL=C.UTF-8
ulimit -c 0
if [[ $# -lt 8 || $# -gt 9 ]];then
    echo "Uso: bash CodexBRepetir16.sh laboratorio vecino todos quince treintayseis intermedia 49 destino_local_nuevo [cache_local_16]" >&2
    exit 2
fi
c=$(cd "$(dirname "$0")" && pwd)
lab=$(realpath "$1")
d=$(realpath "$2")
j=$(realpath "$3")
p=$(realpath "$4")
k=$(realpath "$5")
m=$(realpath "$6")
prev=$(realpath "$7")/finalB
e="$lab/depuracion/fase4_20261218/evidencia"
v="$lab/codexB/CodexBVecino"
h="$lab/codexB/CodexBPrecision"
q="$lab/codexB/CodexBQuince"
i="$lab/codexB/CodexBIntermedia"
l="$lab/codexB/CodexBPlena"
if [[ $# == 9 ]];then cache=$(realpath "$9");fi
mkdir -- "$8"
cd "$8"
mkdir control J23 cotejo final16
t=J23
cp "$j"/control/{CodexBRapida.py,CodexBRepaso.cpp,inicioDesdeCero.py,leerVisitas.py,directoAltura.cpp,palabrasSigno.cpp} control/
cp "$k/control/motorRetorno.h" control/
python3 -I -B "$l/CodexBAdaptar.py" control 49
sed -i -e 's/palabras\[17\]/palabras[18]/' -e 's/k>=10\&\&k<=15/k>=10\&\&k<=16/' control/palabrasSigno.cpp
python3 -I -B "$c/CodexBAdaptar16.py" "$q/CodexBQuince.cpp"
cp "$c"/{CodexBFranja.cpp,CodexBFisica16.cpp,CodexBCruce16.cpp,CodexBCotejo16.cpp,CodexBLecturas16.h} .
compilar_tritos_b() {
    g++ -O3 -march=native -std=c++17 -fopenmp -Wall -Wextra -Werror -Wno-unused-function -Icontrol -I"$h" "$@" -lgmpxx -lgmp
}
compilar_tritos_b control/visitas.cpp -o visitas
compilar_tritos_b "$h/CodexBGanancia.cpp" -o tabular
compilar_tritos_b CodexBFranja.cpp -o franja
compilar_tritos_b CodexBFisica16.cpp -o fisica
compilar_tritos_b CodexBCotejo16.cpp -o cotejo16
compilar_tritos_b CodexBCruce16.cpp -o escalona
compilar_tritos_b -DCONTRASTE CodexBCruce16.cpp -o escalonb
compilar_tritos_b "$i/CodexBColumnas.cpp" -o columnas
./tabular 16 control
op=(--fecha 23 --tritos 16 --evidencia "$e" --pares "$d/pares" --inversas "$d/inversas" --salida "$t" --altas /dev/null)
python3 -I -B control/plena.py "${op[@]}" >consulta.log
test ! -s "$t/ultima"
if [[ $# == 9 ]];then
    cmp "$cache/J23/consultas" J23/consultas
    for f in capa49A capa49B J23/sA J23/sB prefijos16A prefijos16B control68;do ln -s "$cache/$f" "$f";done
else
    ./franja 36 6 "$t/consultas" capa49A >"$t/sA" 2>normal.log
    ./fisica 36 6 "$t/consultas" capa49B >"$t/sB" 2>fisica.log
fi
cmp "$t/sA" "$t/sB"
./cotejo16 5 capa49A capa49B >comparacion.log
python3 -I -B control/plena.py "${op[@]}" --valores "$t/sA"
./visitas 23 "$e" "$d/pares" 16 "$t"
sed '1s/,nivel,/,b,/' "$prev/saldo.csv" >"$t/peso.csv"
python3 -I -B "$h/CodexBUnir.py" --control "$j/insumos" --datos "$t" --salida "$t" --firmas "$j/J23_13" --padres "$j/padres" --evidencia "$e" --peso "$t/peso.csv" --previo "$j/J23_13/detalle" >"$t/verificacion"
python3 -I -B "$l/CodexBSegunda.py" "$t" "$j/J23_13" cotejo
python3 -I -B "$j/insumos/saldoCasas.py" --fecha 23 --datos cotejo --ternaria "$j/J23_13/tb" --previo "$j/J23_13/detalle" --salida cotejo
cmp cotejo/ajustes.csv "$t/ajustes.csv"
python3 -I -B "$l/CodexBContrastar.py" "$j/J23_13" "$prev" "$t" cotejo |tee registro
if [[ $# == 8 ]];then
    ./escalona 5 "$d/aristas" "$v/CodexB300.txt" "$p/fr15" "$k/prefijos" "$m/nuevo15_36" "$d/vueltaUno" capa49A control prefijos16A <"$d/inversas"
    cmp control68 "$p/tb15"
    ./escalonb 5 "$d/aristas" "$v/CodexB300.txt" "$p/fr15B" "$k/contraste36" "$m/nuevoB36" "$d/vueltaDos" capa49B - prefijos16B <"$d/inversas"
fi
cmp control68 "$p/tb15B"
cmp prefijos16A prefijos16B
python3 -I -B "$i/CodexBMezcla.py" --corte "$k" --primera "$prev/prefijos" --segunda prefijos16B --previo J23/detalle --salida final16 | tee final16/resultado
./columnas "$prev/prefijos" prefijos16A "$k/claves" final16/prefijos "$k/tb" >final16/control
cut -d, -f1,2,4 final16/saldo.csv |cmp - final16/control
cmp prefijos16B final16/prefijos
python3 -I -B "$c/CodexBResumen16.py" "$prev" final16 J23 |tee resumen.log
sha256sum -c "$c/CodexBHuellas16.txt"
python3 -I -B "$c/CodexBRecibo16.py"
