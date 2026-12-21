#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
e="$base/evidencia"
d="$e/catorce"
b="$base/../../codexB/CodexBPrecision"
v="$base/../../codexB/CodexBVecino"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
(cd "$b" && sha256sum --check --quiet "$d/fuentesB.sha256")
if [[ "$#" == 1 && "$1" == formal ]]; then
    export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
    python3 -B -I "$c/formalCatorce.py" --destino "$tmp/lean" --fuentes "$b/.." > "$tmp/axiomas.txt"
    cmp "$tmp/axiomas.txt" "$d/axiomas.txt"
    echo 'Cotas y avisos de Codex B comprobados en Lean'
    exit 0
fi
if ! [[ "$#" == 4 && "$1" =~ ^(todo|saldo)$ && "$2" =~ ^[1-5]$ ]]; then
    echo 'Uso: bash comprobarCatorce.sh formal | todo|saldo hilos corte36 directorio14' >&2
    exit 2
fi
h=$2
p=$(realpath "$3")
if [[ "$1" == todo ]]; then mkdir -- "$4"; fi
u=$(realpath "$4")
cd "$tmp"
compilar_catorce() {
    g++ -std=c++17 -O3 -march=native -Wall -Wextra -Werror -Wno-unused-function -fopenmp "$@"
}
comparar_huella() {
    local t
    t=$(sha256sum "$1" | cut -d' ' -f1)
    test "$t" == "$(awk -v x="$3" '$2==x {print $1}' "$2")"
}
for n in clases34 ternA34; do
    sha256sum "$p/$n" | cut -d' ' -f1 | cmp - "$e/corte34/$n.sha256"
done
sha256sum "$p/pares" | cut -d' ' -f1 | cmp - "$e/pares34.sha256"
sha256sum "$p/vueltaUno" | cut -d' ' -f1 | cmp - "$e/vueltas49.sha256"
comparar_huella "$p/detalleCasas" "$e/casas/huellas.sha256" casas23/detalle
comparar_huella "$p/detalle36" "$e/corte36/huellas.sha256" detalle
comparar_huella "$p/prefijos36" "$e/corte36/huellas.sha256" prefijos
comparar_huella "$p/clases36" "$e/corte36/huellas.sha256" claves
comparar_huella "$p/ternA36" "$e/corte36/huellas.sha256" ta
python3 -B -I "$b/CodexBPreparar.py" "$c" control
cp "$c/repasarCasas.cpp" control/
compilar_catorce control/repasarCasas.cpp -o repaso
python3 -B -I "$c/umbralesAltura.py" --tritos 10 --vecino "$base/lean/TablaVecino.lean" \
    --salida aristas > inversas
for j in 16 23; do
    mkdir "f$j"
    python3 -B -I "$c/prefijosCasas.py" --tritos 14 --fecha "$j" --inversas inversas \
        --pares "$p/pares" --evidencia "$e" --salida "f$j"
    comparar_huella "f$j/consultas" "$e/casas/huellas.sha256" "casas$j/consultas"
done
cmp f16/ultima f23/ultima
if [[ "$1" == todo ]]; then
    compilar_catorce "$b/CodexBCompacta.cpp" -o compacta
    compilar_catorce -Icontrol "$b/CodexBFisica.cpp" -o fisica
    ./compacta 14 13 "$h" "$u/fr14" "$u/tb14" f23/ultima > "$u/altasA"
    ./fisica "$h" fr14B tb14B f23/ultima > altasB
    cmp "$u/fr14" fr14B
    cmp "$u/tb14" tb14B
    cmp "$u/altasA" altasB
fi
(cd "$u" && sha256sum --check --quiet "$b/CodexBHuellas14.txt")
cmp "$u/altasA" "$b/CodexBAltas14.txt"
for n in fr14 tb14 altasA; do ln -s "$u/$n" "$n"; done
for n in A B; do compilar_catorce "$c/consulta68.cpp" -DPROGRAMA_"$n" -o "consulta$n"; done
for n in firmasCasas columnasCorte contrasteCorte; do compilar_catorce "$c/$n.cpp" -o "$n"; done
for j in 16 23; do
    f="f$j"
    for n in A B; do
        "./consulta$n" "$h" "$f/consultas" "$u/tb14" > "$f/s$n"
        cat "$u/altasA" >> "$f/s$n"
    done
    cmp "$f/sA" "$f/sB"
    python3 -B -I "$c/prefijosCasas.py" --tritos 14 --fecha "$j" --inversas inversas \
        --pares "$p/pares" --evidencia "$e" --valores "$f/sA" --salida "$f"
    ./repaso "$j" "$e" "$p/pares" --catorce "$f"
    ./firmasCasas "$j" "$h" "$f/prefijos" "$f/listas" > "$f/claves"
    ./columnasCorte "$f/listas" "$h" > "$f/ta"
    ./contrasteCorte "$f/listas" "$h" "$base/../zorro20261213/padres_tres_20261215.txt" > "$f/tb"
    cmp "$f/ta" "$f/tb"
    for a in listas claves ta; do comparar_huella "$f/$a" "$e/casas/huellas.sha256" "casas$j/$a"; done
    ant=detalleNuevas
    if [[ "$j" == 23 ]]; then ant=detalleCasas; fi
    python3 -B -I "$c/saldoCasas.py" --fecha "$j" --tritos 14 --datos "$f" --ternaria "$f/ta" \
        --previo "$p/$ant" --salida "$f"
done
python3 -B -I "$c/proyectarCasas.py" --fecha 23 --datos f23 --base f16 \
    --previo f16/detalle --columnas "$p/columnas"
mkdir corte36
if [[ "$1" == todo ]]; then
    (cd "$v" && sha256sum --check --quiet "$e/peso69/fuentesB.sha256")
    sed '/^int main(/,$d' "$v/CodexBRetorno.cpp" > motorRetorno.h
    for m in DIRECTO CONTRASTE; do
        compilar_catorce -I. -I"$c" "-D$m" "$c/desdoblarCorte.cpp" -o motor
        ./motor "$h" 36 aristas "$u/fr14" "$p/pares" "$p/vueltaUno" "$v/CodexB300.txt" \
            < inversas > "$m"
        cmp control68 "$u/tb14"
    done
    cmp DIRECTO CONTRASTE
    mv DIRECTO corte36/prefijos
else
    ln -s "$u/corte36/prefijos" corte36/prefijos
fi
ln -s "$p/clases36" corte36/claves
ln -s "$p/ternA36" corte36/ta
ln -s "$p/ternA36" corte36/tb
op=(--fuentes "$b" --previos f23/detalle --salida corte34 --corte "$p" --datos corte36)
python3 -B -I "$c/cuadrarCatorce.py" "${op[@]}" --modo proyectar
for n in clases34 ternA34; do ln -s "$p/$n" "corte34/$n"; done
python3 -B -I "$c/saldoLargas.py" --fecha 36 --datos corte36 --previo corte34/detalle --salida corte36
python3 -B -I "$c/cuadrarCatorce.py" "${op[@]}" --modo comparar
python3 -B -I "$c/proyectarLargas.py" --fecha 36 --datos corte36 --corte corte34
sha256sum --check --quiet "$d/huellas.sha256"
for a in medidas solapes cruces saldo union piloto cambios; do cmp "corte36/$a.csv" "$d/$a.csv"; done
if [[ "$1" == todo ]]; then
    cp -r f16 f23 corte34 corte36 "$u/"
fi
echo "Reproducidos los dos cruces en las 102000 filas"
