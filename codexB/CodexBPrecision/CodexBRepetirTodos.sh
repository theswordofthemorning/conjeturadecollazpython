#!/usr/bin/env bash
# Codex B. Todos los ficheros de trabajo se crean en la nueva carpeta local.
set -euo pipefail
export LC_ALL=C.UTF-8
if [[ $# -lt 4 || $# -gt 5 || ( $# == 5 && $5 != completas ) ]]; then
    echo 'Uso: bash CodexBRepetirTodos.sh laboratorio vecino cinco salida_local_nueva [completas]' >&2
    exit 2
fi
lab=$(realpath "$1")
d=$(realpath "$2")
p=$(realpath "$3")
c=$(cd "$(dirname "$0")" && pwd)
v="$lab/codexB/CodexBVecino"
f="$lab/depuracion/fase4_20261218"
e="$f/evidencia"
mkdir -- "$4"
cd "$4"
mkdir insumos
cp "$f"/control/{inicioDesdeCero.py,leerVisitas.py,repartirRamas.py,firmasCasas.cpp,bandasCorte.cpp,saldoCasas.py,intervaloVisita.py,cruceRamas.py,unSigno.cpp,palabrasSigno.cpp,consulta68.cpp,directoAltura.cpp,puertoSigno.cpp} insumos/
cp "$f/../zorro20261213/padres_tres_20261215.txt" padres
sha256sum "$d/pares"|cut -d' ' -f1|cmp - "$e/pares34.sha256"
cmp "$d/tabla68A" "$p/tb13"
(cd "$p" && sha256sum -c "$c/CodexBHuellas14.txt")
cmp "$p/CodexBCinco14.csv" "$c/CodexBCinco14.csv"
python3 -B -I "$c/CodexBPreparar.py" insumos control
cp "$c"/{CodexBPrefijos.py,CodexBRepaso.cpp} control/
cp insumos/{inicioDesdeCero,leerVisitas,repartirRamas}.py control/
python3 -B -I "$c/CodexBAcelera.py" control
compilar_casas_b() {
    g++ -std=c++17 -O3 -march=native -fopenmp -Wall -Wextra -Werror -Wno-unused-function "$@"
}
compilar_casas_b control/CodexBRepaso.cpp -o repaso
compilar_casas_b "$c/CodexBGanancia.cpp" -o tablaG
./tablaG 15 control
compilar_casas_b insumos/firmasCasas.cpp -o firmasCasas
for t in A B; do
    compilar_casas_b -DPROGRAMA_"$t" insumos/consulta68.cpp -o "consulta$t"
done
for k in 13 14; do
    j=J23_$k
    mkdir "$j"
    op=(--fecha 23 --tritos "$k" --evidencia "$e" --pares "$d/pares" --inversas "$d/inversas" --salida "$j" --altas /dev/null)
    python3 -I -B control/CodexBRapida.py "${op[@]}"
    for t in A B; do
        "./consulta$t" 2 "$j/consultas" "$p/tb$k" > "$j/corta$t"
    done
    altas="$c/CodexBAltas$k.txt"
    if [[ $# == 5 ]]; then
        if [[ $k == 13 ]]; then
            compilar_casas_b -DPROGRAMA_A insumos/puertoSigno.cpp -o puerto13
            ./puerto13 3 "$j/ultima" tabla68prueba > "$j/altaA"
            cmp tabla68prueba "$p/tb13"
        else
            compilar_casas_b "$c/CodexBCompacta.cpp" -o compacta
            compilar_casas_b -Icontrol "$c/CodexBFisica.cpp" -o fisica
            ./compacta 14 13 4 frA tbA "$j/ultima" > "$j/altaA"
            ./fisica 5 frB tbB "$j/ultima" > "$j/altaB"
            for t in A B; do
                cmp "fr$t" "$p/fr14"
                cmp "tb$t" "$p/tb14"
            done
            cmp "$j/altaA" "$j/altaB"
        fi
        cmp "$j/altaA" "$altas"
    fi
    for t in A B; do
        cat "$j/corta$t" "$altas" > "$j/s$t"
    done
    cmp "$j/sA" "$j/sB"
    python3 -I -B control/CodexBRapida.py "${op[@]}" --valores "$j/sA"
    ./repaso 23 "$e" "$d/pares" "$k" "$j"
    if [[ $k == 13 ]]; then
        ./firmasCasas 23 3 "$j/prefijos" "$j/listas" > "$j/claves"
        "$d/columnasCorte" "$j/listas" 3 > "$j/ta"
        "$d/contrasteCorte" "$j/listas" 3 padres > "$j/tb"
        cmp "$j/ta" "$j/tb"
        pp=(--peso "$v/CodexBSaldo300p.csv" --original)
    else
        cp J23_13/claves J23_14/
        pp=(--peso "$p/CodexBCinco14.csv" --previo J23_13/detalle)
    fi
    python3 -I -B "$c/CodexBUnir.py" --control insumos --datos "$j" --salida "$j" --firmas J23_13 --padres padres --evidencia "$e" "${pp[@]}" > "$j/verificacion"
    cat "$j/verificacion"
done
sha256sum -c "$c/CodexBHuellasTodos.txt"
cmp J23_14/verificacion "$c/CodexBTodos14.txt"
cmp J23_14/union.csv "$c/CodexBUnion14.csv"
mkdir otro14
python3 -B -I insumos/saldoCasas.py --fecha 23 --datos J23_14 --ternaria J23_13/tb --previo J23_13/detalle --salida otro14
cmp otro14/ajustes.csv J23_14/ajustes.csv
python3 -B -I - <<'PY'
from csv import DictReader
def lee(d):
    with open(d+'/detalle') as f:
        return {(int(v['padre']),int(v['nivel'])):int(v['abiertas']) for v in DictReader(f)}
x,y,z=map(lee,('J23_13','J23_14','otro14'))
assert x.keys()==y.keys()==z.keys() and len(x)==102000
assert all(z[r,b]==(x if r%65536==65535 else y)[r,b] for r,b in x)
print('102000 saldos comprobados con las dos sumas y el control separado de peso 16')
PY
