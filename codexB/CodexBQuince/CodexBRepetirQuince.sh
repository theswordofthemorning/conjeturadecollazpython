#!/usr/bin/env bash
# Codex B. Con sexto argumento se cotejan las tablas locales ya generadas.
set -euo pipefail
export LC_ALL=C.UTF-8
if [[ $# -lt 5 || $# -gt 6 ]];then
    echo 'Uso: bash CodexBRepetirQuince.sh laboratorio vecino todos inicial salida_local_nueva [tablas_locales_15]' >&2
    exit 2
fi
c=$(cd "$(dirname "$0")" && pwd)
lab=$(realpath "$1")
d=$(realpath "$2")
j=$(realpath "$3")
i=$(realpath "$4")
v="$lab/codexB/CodexBVecino"
p="$lab/codexB/CodexBPrecision"
a="$lab/codexB/CodexBInicial"
e="$lab/depuracion/fase4_20261218/evidencia"
if [[ $# == 6 ]];then cache=$(realpath "$6");fi
mkdir -- "$5"
cd "$5"
compilar_quince_b() {
    g++ -std=c++17 -O3 -march=native -fopenmp -Wall -Wextra -Werror -Wno-unused-function "$@"
}
(cd "$j" && sha256sum --check --quiet "$p/CodexBHuellasTodos.txt")
t=J23_15
mkdir "$t"
op=(--fecha 23 --tritos 15 --evidencia "$e" --pares "$d/pares" --inversas "$d/inversas" --salida "$t" --altas /dev/null)
python3 -B -I "$j/control/CodexBRapida.py" "${op[@]}"
if [[ $# == 6 ]];then
    for f in fr15 fr15B tb15 tb15B altas15 altas15B v15 v15b;do
        ln -s "$cache/$f" "$f"
    done
else
    compilar_quince_b -I"$p" "$c/CodexBQuince.cpp" -o quince
    compilar_quince_b -I"$p" -I"$j/control" "$c/CodexBFisica15.cpp" -o fisica15
    ./quince 15 13 5 fr15 tb15 "$t/ultima" >altas15
    ./fisica15 5 fr15B tb15B "$t/ultima" >altas15B
fi
cmp fr15 fr15B
cmp tb15 tb15B
cmp altas15 altas15B
cmp altas15 "$c/CodexBAltas15.txt"
if [[ $# == 5 ]];then
    compilar_quince_b -I"$d/control" "$v/CodexBRetorno.cpp" -o retorno
    compilar_quince_b -DCONTRASTE -I"$d/control" "$v/CodexBRetorno.cpp" -o perdida
    ./retorno 3 34 "$d/aristas" fr15 "$d/pares" "$d/vueltaUno" "$v/CodexB300.txt" < "$d/inversas" >v15
    cmp control68 tb15
    ./perdida 3 34 "$d/aristas" fr15B "$d/pares" "$d/vueltaDos" "$v/CodexB300.txt" < "$d/inversas" >v15b
    cmp control68 tb15B
fi
cmp v15 v15b
python3 -I -B "$p/CodexBCinco.py" --vecino "$v" --entradas "$d" --evidencia "$e" --nueva v15 --saldo CodexBCinco15.csv --union unionCinco.csv >CodexBCinco15.txt
cmp CodexBCinco15.csv "$c/CodexBCinco15.csv"
for r in A B;do
    "$j/consulta$r" 2 "$t/consultas" tb15 > "$t/corta$r"
    cat "$t/corta$r" altas15 > "$t/s$r"
done
cmp "$t/sA" "$t/sB"
python3 -B -I "$j/control/CodexBRapida.py" "${op[@]}" --valores "$t/sA"
"$j/repaso" 23 "$e" "$d/pares" 15 "$t"
cp "$j/J23_13/claves" "$t/"
python3 -B -I "$p/CodexBUnir.py" --control "$j/insumos" --datos "$t" --salida "$t" --firmas "$j/J23_13" --padres "$j/padres" --evidencia "$e" --peso CodexBCinco15.csv --previo "$j/J23_13/detalle" >"$t/verificacion"
cmp "$t/verificacion" "$c/CodexBTodos15.txt"
mkdir otro15
python3 -B -I "$j/insumos/saldoCasas.py" --fecha 23 --datos "$t" --ternaria "$j/J23_13/tb" --previo "$j/J23_14/detalle" --salida otro15
cmp "$t/ajustes.csv" otro15/ajustes.csv
python3 -B -I - "$j/J23_14" <<'PY'
from csv import DictReader
from sys import argv
def lee(p):
    with open(p+'/detalle') as f:
        return {(int(k['padre']),int(k['nivel'])):int(k['abiertas']) for k in DictReader(f)}
a,b,c=map(lee,(argv[1],'otro15','J23_15'))
assert a.keys()==b.keys()==c.keys() and len(c)==102000
assert all(c[k]<a[k] and b[k]==(a if k[0]%65536==65535 else c)[k] for k in c)
PY
"$i/normal" 3 tb15 base15
"$i/fisica" 3 tb15B base15B
cmp base15 base15B
"$i/temprano" 15 3 "$e/avisos.csv" "$d/pares" base15 14 1 >diez
python3 -I -B "$a/CodexBTemprana.py" 15 "$e" "$d/pares" base15B "$j/control" >diezB
cmp diez diezB
mkdir c15
python3 -I -B "$a/CodexBMejor.py" --previo "$t/detalle" --columnas "$i/columnas" --breve diez --salida c15 | tee c15/resumen
cmp c15/resumen "$c/CodexBQuince.txt"
cmp c15/union.csv "$c/CodexBUnion15.csv"
sha256sum --check "$c/CodexBHuellas.txt"
