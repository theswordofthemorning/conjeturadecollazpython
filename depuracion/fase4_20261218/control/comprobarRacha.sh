#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
if ! [[ "$#" == 1 && ( "$1" == visitas || "$1" == formal ) ||
        "$#" == 2 && "$1" == saldo ]]; then
    echo "Uso: bash comprobarRacha.sh visitas | saldo carpeta_de_corte | formal" >&2
    exit 2
fi
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
e="$base/evidencia"
d="$e/racha"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
huella_racha() {
    sha256sum "$1" | cut -d' ' -f1 > "$tmp/valor"
    cmp "$tmp/valor" "$2.sha256"
}
case "$1" in
    formal)
        python3 -B -I "$c/formalRacha.py" --destino "$tmp/lean" > "$tmp/axiomas.txt"
        cmp "$tmp/axiomas.txt" "$d/axiomas.txt"
        ;;
    visitas)
        for p in prolongarVisitas separarVisitas; do
            python3 -B -I "$c/$p.py" --minimos "$e/minimos373.csv" --fecha 389 --tritos 14 \
                --unos 416 --salida "$tmp/$p.csv"
        done
        cmp "$tmp/prolongarVisitas.csv" "$tmp/separarVisitas.csv"
        huella_racha "$tmp/prolongarVisitas.csv" "$d/visitas"
        python3 -B -I "$c/perfilRacha.py" --casos "$tmp/prolongarVisitas.csv" \
            --evidencia "$e" --salida "$tmp"
        cmp "$tmp/perfilRacha.csv" "$d/perfilRacha.csv"
        cmp "$tmp/clasesRacha.csv" "$d/clasesRacha.csv"
        ;;
    saldo)
        huella_racha "$2/detalle" "$e/corte34/detalle"
        python3 -B -I "$c/umbralesAltura.py" --tritos 10 --vecino "$base/lean/TablaVecino.lean" \
            --salida "$tmp/aristas" > "$tmp/inversas"
        cmp "$tmp/inversas" "$2/inversas"
        python3 -B -I "$c/saldoRacha.py" --inversas "$2/inversas" --evidencia "$e" \
            --perfil "$d/perfilRacha.csv" --pares "$2/pares" --columnas "$2/columnas" \
            --previo "$2/detalle" --salida "$tmp" --detalle "$tmp/detalle"
        python3 -B -I "$c/contrastarRacha.py" --saldos "$tmp/saldoRacha.csv" --columnas "$2/columnas"
        cmp "$tmp/saldoRacha.csv" "$d/saldoRacha.csv"
        cmp "$tmp/unionRacha.csv" "$d/unionRacha.csv"
        huella_racha "$tmp/detalle" "$d/detalle"
        if [[ -n "${F4_PESO:-}" ]]; then
            cp "$tmp/detalle" "$2/detalleRacha"
        fi
        ;;
esac
echo "Control de racha completo para $1"
