#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
if ! [[ "$#" == 3 && "$1" =~ ^(formal|todo|saldo)$ && "$2" =~ ^[1-5]$ ]]; then
    echo "Uso: bash comprobarImpar.sh formal|todo|saldo hilos directorio_de_corte" >&2
    exit 2
fi
dir=$(realpath "$3")
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
e="$base/evidencia"
d="$e/peso69"
b=$(realpath "${F4_VECINO_B:-$base/../../codexB/CodexBVecino}")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
huella_impar() {
    sha256sum "$1" | cut -d' ' -f1 > "$tmp/valor"
    cmp "$tmp/valor" "$2.sha256"
}
(cd "$b" && sha256sum -c "$d/fuentesB.sha256")
python3 -B -I "$c/umbralesAltura.py" --tritos 10 --vecino "$base/lean/TablaVecino.lean" \
    --salida aristas > inversas
if [[ "$1" == formal ]]; then
    export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
    python3 -B -I "$c/formalImpar.py" --destino "$tmp/lean" --tabla "$b/CodexB300.txt" \
        --anterior aristas > axiomas.txt
    cmp axiomas.txt "$d/axiomas.txt"
    exit 0
fi
huella_impar "$dir/detalleRacha" "$e/racha/detalle"
for t in tabla68A v34a clases34 ternA34; do
    huella_impar "$dir/$t" "$e/corte34/$t"
done
huella_impar "$dir/pares" "$e/pares34"
huella_impar "$dir/vueltaUno" "$e/vueltas49"
if [[ "$1" == todo ]]; then
    op=(-O3 -std=c++17 -Wall -Wextra -Werror -fopenmp -Wno-unused-function)
    g++ "${op[@]}" "$c/fronteraPeso.cpp" -o frontera
    ./frontera "$2" 69 peso69 base
    cmp base "$dir/tabla68A"
    huella_impar peso69 "$d/peso69"
    for v in CONTRASTE DIRECTO; do
        g++ "${op[@]}" -I"$c" "$b/CodexBRetorno.cpp" -D"$v" -o procesar
        ./procesar "$2" 34 aristas peso69 "$dir/pares" "$dir/vueltaUno" "$b/CodexB300.txt" \
            < inversas > "$v"
        cmp control68 base
    done
    cmp CONTRASTE DIRECTO
    mv DIRECTO v300p
else
    huella_impar "$dir/peso69" "$d/peso69"
    ln -s "$dir/v300p" v300p
fi
huella_impar v300p "$d/v300p"
mkdir previo final
python3 -B -I "$c/saldoImpar.py" --vecino "$b" --anterior aristas --datos "$dir/detalleRacha" \
    --salida previo --detalle anterior
python3 -B -I "$c/unionImpar.py" --clases "$dir/clases34" --columnas "$dir/ternA34" \
    --viejo "$dir/v34a" --nuevo v300p --saldo previo/saldo.csv \
    --datos "$dir/detalleRacha" --salida final --detalle detalle69
cmp detalle69 anterior
huella_impar detalle69 "$d/detalle69"
for t in saldo union ajustes; do
    cmp "final/$t.csv" "$d/$t.csv"
done
if [[ -n "${F4_PESO:-}" ]]; then
    cp detalle69 "$dir/"
fi
echo "Control del vecino y los 75 saldos completo para $1"
