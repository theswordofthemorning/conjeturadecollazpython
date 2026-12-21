#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
e="$base/evidencia"
d="$e/corte36"
b="$base/../../codexB/CodexBVecino"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
if [[ "$#" == 1 && "$1" == formal ]]; then
    export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
    python3 -B -I - "$c" "$tmp/lean" > "$tmp/axiomas.txt" <<'PY'
import os
from pathlib import Path
import sys
sys.path.insert(0, sys.argv[1])
from formalGiro import BASE, FASE, compilar, ejecutar
destino = Path(sys.argv[2]).resolve()
destino.mkdir(exist_ok=False)
entorno = dict(os.environ, LEAN_PATH=str(destino))
print(ejecutar(['lean', '--version'], destino, entorno).strip(), flush=True)
for ruta in [*BASE[:2], FASE/'lean/UnSigno.lean', FASE/'lean/PrimerSignoVecino.lean']:
    print(compilar(ruta, destino, entorno), flush=True)
PY
    cmp "$tmp/axiomas.txt" "$d/axiomas.txt"
    echo "Primer signo y dos visitantes comprobados en Lean"
    exit 0
fi
if ! [[ "$#" == 3 && "$1" =~ ^(todo|saldo)$ && "$2" =~ ^[1-5]$ ]]; then
    echo "Uso: bash comprobarLargas.sh formal | todo|saldo hilos directorio_de_corte" >&2
    exit 2
fi
h=$2
p=$(realpath "$3")
cd "$tmp"
huella_largas() {
    sha256sum "$1" | cut -d' ' -f1 > valor
    cmp valor "$2.sha256"
}
compilar_largas() {
    g++ -std=c++17 -O3 -Wall -Wextra -Werror -Wno-unused-function -fopenmp \
        -I. -I"$c" "$c/$1.cpp" -o "$2" "${@:3}"
}
for n in clases34 tabla68A ternA34; do huella_largas "$p/$n" "$e/corte34/$n"; done
for n in v300p peso69; do huella_largas "$p/$n" "$e/peso69/$n"; done
huella_largas "$p/pares" "$e/pares34"
huella_largas "$p/vueltaUno" "$e/vueltas49"
test "$(sha256sum "$p/detalleCasas" | cut -d' ' -f1)" == \
    "$(awk '$2=="casas23/detalle" {print $1}' "$e/casas/huellas.sha256")"
if [[ "$1" == todo ]]; then
    (cd "$b" && sha256sum --check --quiet "$e/peso69/fuentesB.sha256")
    sed '/^int main(/,$d' "$b/CodexBRetorno.cpp" > motorRetorno.h
    python3 -B -I "$c/umbralesAltura.py" --tritos 10 --vecino "$base/lean/TablaVecino.lean" \
        --salida aristas > inversas
    for v in DIRECTO CONTRASTE; do
        compilar_largas desdoblarCorte motor "-D$v"
        ./motor "$h" 36 aristas "$p/peso69" "$p/pares" "$p/vueltaUno" "$b/CodexB300.txt" \
            < inversas > "$v"
        cmp control68 "$p/tabla68A"
    done
    cmp DIRECTO CONTRASTE
    mv DIRECTO prefijos
else
    ln -s "$p/prefijos36" prefijos
fi
for n in firmasLargas columnasCorte contrasteCorte; do compilar_largas "$n" "$n"; done
./firmasLargas 36 "$h" prefijos listas > claves
./columnasCorte listas "$h" > ta
./contrasteCorte listas "$h" "$base/../zorro20261213/padres_tres_20261215.txt" > tb
cmp ta tb
python3 -B -I "$c/saldoLargas.py" --fecha 36 --datos . --previo "$p/detalleCasas" --salida .
python3 -B -I "$c/proyectarLargas.py" --fecha 36 --datos . --corte "$p"
sha256sum --check --quiet "$d/huellas.sha256"
for n in saldo union piloto cambios; do cmp "$n.csv" "$d/$n.csv"; done
if [[ -n "${F4_LARGAS:-}" ]]; then
    if [[ "$1" == todo ]]; then cp prefijos "$p/prefijos36"; fi
    cp detalle "$p/detalle36"
    cp claves "$p/clases36"
    cp ta "$p/ternA36"
fi
echo "Cruce y proyección de los cinco padres comprobados"
