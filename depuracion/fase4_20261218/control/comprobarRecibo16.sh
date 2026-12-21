#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
e="$base/evidencia"
b="$base/../../codexB/CodexBDieciseis"
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
if [[ "$#" != 1 ]]; then
    echo 'Uso: bash control/comprobarRecibo16.sh carpeta_de_F4_332' >&2
    exit 2
fi
(cd "$1" && grep '  parcial$' "$e/recibo49/huellas.sha256" | sha256sum --check --quiet)
(cd "$b" && sha256sum --check --quiet "$e/recibo16/fuentesB.sha256")
python3 -B -I "$base/control/recibirDieciseis.py" --evidencia "$e" --fuente "$b" \
    --parcial "$1/parcial" --destino "$d/recibido"
for nombre in balance.csv pendientes.csv cruces.csv fuentesB.sha256; do
    cmp "$e/recibo16/$nombre" "$d/recibido/$nombre"
done
echo 'Coinciden las entradas y los saldos de 16'
