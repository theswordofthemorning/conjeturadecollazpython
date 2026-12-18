#!/usr/bin/env bash
# Reproduce los controles con las fuentes y tablas del laboratorio.
set -euo pipefail
carpeta=$(cd "$(dirname "$0")" && pwd -P)
zorro=$(realpath "$carpeta/..")
controles="$carpeta/controles"
evidencia="$carpeta/evidencia"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.32.2
temporales=$(mktemp -d)
trap 'rm -rf -- "$temporales"' EXIT
cd "$temporales"
export LEAN_PATH="$PWD"
lean --version
mkdir datos
python3 -B -s -E "$controles/piloto.py" --salida datos > piloto.txt
python3 -B -s -E "$controles/indice.py" --ramas datos/ramas_ipp.csv --control > indice.txt
python3 -B -s -E "$controles/descensos.py" --salida datos/descensos.csv > descensos.txt
(cd datos; sha256sum --quiet -c "$evidencia/tablas.sha256")
echo "Coincide el recuento exacto." >> descensos.txt
python3 -B -s -E "$controles/contraste.py" --datos datos > contraste.txt
for programa in indice piloto descensos contraste; do
    cmp "$programa.txt" "$evidencia/$programa.txt"
    echo "Comprobado $programa"
done
python3 -B -I "$controles/control_numerico.py" --cotas "$zorro/victus2_20261218/evidencia/cotas.txt" > aritmetica.txt
cmp aritmetica.txt "$evidencia/aritmetica.txt"
echo "Comprobado control_numerico"
for programa in contraste_local cruce_plazo cruce_directo control_borde; do
    case "$programa" in
        contraste_local) argumentos=(--zorro "$zorro");;
        cruce_plazo) argumentos=(--hasta 8192 --registro fracciones_8192.txt);;
        cruce_directo) argumentos=(--registro fracciones_8192.txt);;
        control_borde) argumentos=(--lean "$controles/Borde.lean");;
    esac
    python3 -B -I "$controles/$programa.py" --paquete "$PWD" "${argumentos[@]}" > "$programa.txt"
    cmp "$programa.txt" "$evidencia/$programa.txt"
    echo "Comprobado $programa"
done
cmp fracciones_8192.txt "$evidencia/fracciones_8192.txt"
for f in Salidas PuenteFases Contraofensiva Reinicios TresCimas QuinceMenos BasesPadres IdentidadBase RedBase Ramas Cota Revision Borde; do
    case "$f" in
        Salidas|PuenteFases|Contraofensiva) cp "$zorro/../raton20261212/$f.lean" .;;
        Ramas|Cota|Revision|Borde) cp "$controles/$f.lean" .;;
        *) cp "$zorro/$f.lean" .;;
    esac
    lean -j2 -s 131072 -o "$f.olean" "$f.lean" > "$f.txt" 2>&1 || { cat "$f.txt"; exit 1; }
    if grep -E 'sorryAx|uses .sorry.|error:' "$f.txt"; then exit 1; fi
    if [[ -f "$evidencia/$f.txt" ]]; then cmp "$f.txt" "$evidencia/$f.txt"; fi
    echo "Compilado $f"
done
echo 'Coinciden todos los controles locales. Certificado.lean requiere las fuentes externas.'
