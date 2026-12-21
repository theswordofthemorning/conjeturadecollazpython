#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
e="$base/evidencia"
d="$e/casas"
b="$base/../../codexB"
padres="$base/../zorro20261213/padres_tres_20261215.txt"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
if [[ "$#" == 1 && "$1" == formal ]]; then
    export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
    (cd "$b" && sha256sum --check --quiet "$d/lecturasB.sha256")
    python3 -B -I "$c/formalCasas.py" --destino "$tmp/lean" --piloto "$b/CodexBTransportes" > "$tmp/axiomas.txt"
    cmp "$tmp/axiomas.txt" "$d/axiomas.txt"
    echo "Cambio de coordenada y piloto comprobados en Lean"
    exit 0
fi
if ! [[ "$#" == 4 && "$1" == datos && "$2" =~ ^[1-5]$ ]]; then
    echo "Uso: bash comprobarCasas.sh formal | datos hilos directorio_de_corte respuestaPA" >&2
    exit 2
fi
h=$2
p=$(realpath "$3")
altas=$(realpath "$4")
cd "$tmp"
huella_casas() {
    sha256sum "$1" | cut -d' ' -f1 > valor
    cmp valor "$2.sha256"
}
huella_casas "$p/detalleNuevas" "$e/nuevas/detalle"
huella_casas "$p/pares" "$e/pares34"
huella_casas "$p/columnas" "$e/ramas/columnas"
huella_casas "$p/tabla68A" "$e/corte34/tabla68A"
huella_casas "$altas" "$e/corte34/respuestaPA"
python3 -B -I "$c/umbralesAltura.py" --tritos 10 --vecino "$base/lean/TablaVecino.lean" \
    --salida aristas > inversas
compilar_casas() {
    g++ -std=c++17 -O3 -Wall -Wextra -Werror -Wno-unused-function -fopenmp "$c/$1.cpp" -o "$2" "${@:3}"
}
for n in repasarCasas firmasCasas columnasCorte contrasteCorte; do
    compilar_casas "$n" "$n"
done
for s in A B; do
    compilar_casas consulta68 "consulta$s" -DPROGRAMA_"$s"
    compilar_casas consultaFinal "final$s" -DPROGRAMA_"$s"
done
for j in 16 23; do
    f="casas$j"
    mkdir "$f"
    op=(--fecha "$j" --evidencia "$e" --pares "$p/pares" --altas "$altas" --inversas inversas --salida "$f")
    python3 -B -I "$c/prefijosCasas.py" "${op[@]}"
    for s in A B; do
        "./consulta$s" "$h" "$f/consultas" "$p/tabla68A" > "$f/s$s"
        "./final$s" < "$f/ultima" >> "$f/s$s"
    done
    cmp "$f/sA" "$f/sB"
    python3 -B -I "$c/prefijosCasas.py" "${op[@]}" --valores "$f/sA"
    ./repasarCasas "$j" "$e" "$p/pares" "$altas" "$f"
    ./firmasCasas "$j" "$h" "$f/prefijos" "$f/listas" > "$f/claves"
    ./columnasCorte "$f/listas" "$h" > "$f/ta"
    ./contrasteCorte "$f/listas" "$h" "$padres" > "$f/tb"
    cmp "$f/ta" "$f/tb"
    python3 -B -I "$c/saldoCasas.py" --fecha "$j" --datos "$f" --ternaria "$f/ta" \
        --previo "$p/detalleNuevas" --salida "$f"
done
python3 -B -I "$c/proyectarCasas.py" --fecha 23 --datos casas23 --base casas16 \
    --previo "$p/detalleNuevas" --columnas "$p/columnas"
sha256sum --check --quiet "$d/huellas.sha256"
for n in ajustes mixtas solapes piloto union; do cmp "casas23/$n.csv" "$d/$n.csv"; done
for n in ajustes mixtas; do cmp "casas16/$n.csv" "$d/${n}16.csv"; done
if [[ -n "${F4_CASAS:-}" ]]; then
    cp casas23/detalle "$p/detalleCasas"
fi
echo "Comprobadas las dos fechas y los descuentos en las 102000 cuentas"
