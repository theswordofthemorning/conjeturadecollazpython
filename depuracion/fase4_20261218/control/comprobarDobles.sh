#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
e="$base/evidencia/dobles"
b="$base/../../codexB"
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT

case "${1:-}" in
    formal)
        export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
        python3 -B -I "$c/formalDobles.py" --destino "$d/lean" --entrada "$e/familias.csv" > "$d/axiomas.txt"
        cmp "$d/axiomas.txt" "$e/axiomas.txt"
        ;;
    datos)
        (cd "$b" && sha256sum --check --quiet "$e/lecturasB.sha256")
        mkdir "$d/contraste"
        python3 -B -I "$c/reflejarUnos.py" --hasta 20 --salida "$d/reflejo.csv"
        python3 -B -I "$c/centrosDobles.py" --evidencia "$base/evidencia" --salida "$d" --cortes 10 --inversos 48
        python3 -B -I "$c/contrastarDobles.py" --entrada "$d/familias.csv" --salida "$d/contraste" --cortes 10 --inversos 48
        python3 -B -I "$c/minimosEspera.py" --evidencia "$base/evidencia" --dobles "$d" --codexB "$b" --salida "$d"
        python3 -B -I "$c/contrastarEspera.py" --entrada "$base/evidencia/siguientes/plazos.csv" --salida "$d/contraste"
        for f in costes centros primeroH; do
            cmp "$d/$f.csv" "$d/contraste/$f.csv"
        done
        for f in reflejo familias costes primeroH cambios resumen; do
            cmp "$d/$f.csv" "$e/$f.csv"
        done
        (cd "$d/contraste" && sha256sum --check "$e/centros.sha256")
        ;;
    previos)
        (cd "$b" && sha256sum --check --quiet "$e/lecturasB.sha256")
        bash "$b/CodexBCentros/CodexBRepite.sh" "$base/../.." 3 "$d/previos"
        bash "$b/CodexBPlazo/CodexBComprobar.sh" "$base/../.." 2 "$d/ampliadas"
        ;;
    *)
        echo "Uso: bash comprobarDobles.sh formal | datos | previos" >&2
        exit 2
        ;;
esac
echo "Control de las esperas completo para $1"
