#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
if [[ $# -lt 5 || $# -gt 6 ]];then
    echo "Uso: bash CodexBRepetirPlena.sh laboratorio vecino todos intermedia salida_local_nueva [carpeta_previa_J23]" >&2
    exit 2
fi
c=$(cd "$(dirname "$0")" && pwd)
lab=$(realpath "$1")
d=$(realpath "$2")
j=$(realpath "$3")
m=$(realpath "$4")
p="$lab/codexB/CodexBPrecision"
e="$lab/depuracion/fase4_20261218/evidencia"
if [[ $# == 6 ]];then cache=$(realpath "$6");fi
mkdir -- "$5"
cd "$5"
t=J23
mkdir control "$t" cotejo
cp "$j"/control/{CodexBRapida.py,CodexBRepaso.cpp,inicioDesdeCero.py,leerVisitas.py,directoAltura.cpp,palabrasSigno.cpp} control/
for k in {10..16};do ln -s "$j/control/ganancia$k" control/;done
python3 -I -B "$c/CodexBAdaptar.py" control 49
compilar_plena_b() {
    g++ -O3 -march=native -std=c++17 -fopenmp -Wall -Wextra -Werror -Wno-unused-function -Icontrol -I"$m" -I"$p" "$@"
}
compilar_plena_b control/visitas.cpp -o visitas
compilar_plena_b "$c/CodexBRecuperar.cpp" -o recuperarA
compilar_plena_b -DFISICA "$c/CodexBRecuperar.cpp" -o recuperarB
op=(--fecha 23 --tritos 15 --evidencia "$e" --pares "$d/pares" --inversas "$d/inversas" --salida "$t" --altas /dev/null)
python3 -I -B control/plena.py "${op[@]}"
test ! -s "$t/ultima"
for a in A B;do
    if [[ $# == 6 ]];then
        ln -s "$cache/s$a" "$t/s$a"
    else
        "./recuperar$a" "$m/capa49" "$t/consultas" 4 >"$t/s$a"
    fi
done
cmp "$t/sA" "$t/sB"
python3 -I -B control/plena.py "${op[@]}" --valores "$t/sA"
./visitas 23 "$e" "$d/pares" 15 "$t"
sed '1s/,nivel,/,b,/' "$m/mixta/saldo.csv" >"$t/peso.csv"
python3 -I -B "$p/CodexBUnir.py" --control "$j/insumos" --datos "$t" --salida "$t" --firmas "$j/J23_13" --padres "$j/padres" --evidencia "$e" --peso "$t/peso.csv" --previo "$j/J23_13/detalle" >"$t/verificacion"
python3 -I -B "$c/CodexBSegunda.py" "$t" "$j/J23_13" cotejo
python3 -I -B "$j/insumos/saldoCasas.py" --fecha 23 --datos cotejo --ternaria "$j/J23_13/tb" --previo "$j/J23_13/detalle" --salida cotejo
cmp cotejo/ajustes.csv "$t/ajustes.csv"
python3 -I -B "$c/CodexBContrastar.py" "$j/J23_13" "$m/mixta" "$t" cotejo |tee registro
cmp registro "$c/CodexBContraste.txt"
cmp "$t/medidas.csv" "$c/CodexBMedidas.csv"
cmp "$t/cruces.csv" "$c/CodexBCruces.csv"
cmp "$t/cercanos.csv" "$c/CodexBCercanos.csv"
sha256sum -c "$c/CodexBHuellas.txt"
