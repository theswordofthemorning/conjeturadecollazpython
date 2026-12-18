#!/usr/bin/env bash
# Reproduce sólo las verificaciones locales. No llama a servicios externos.
set -euo pipefail
carpeta=$(cd "$(dirname "$0")" && pwd -P)
archivo=$(realpath "${1:-$carpeta/HP-Victus-212383.zip}")
lab=$(realpath "${2:-$carpeta/../../..}")
ref=05ea14b3f9be9654ae2f544716d00a2327ede7ae
huella=8405c73177b6e26fefd98d7a5ebbc4478bd38636701d636b202f7e077ba20291
test "$(sha256sum "$archivo" | cut -d' ' -f1)" = "$huella"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.32.2 GIT_OPTIONAL_LOCKS=0
temporales=$(mktemp -d)
trap 'rm -rf -- "$temporales"' EXIT
cd "$temporales"
export LEAN_PATH="$PWD"
lean --version
python3 -B -I -m zipfile -e "$archivo" .
paquete="$PWD/HP-Victus-212383"
controles="$carpeta/controles"
evidencia="$carpeta/evidencia"
(cd "$paquete"; sha256sum --quiet -c SHA256SUMS)
mkdir zorro
for fichero in control_diez_padres.py evidencia_diez_padres.txt padres_tres_20261215.txt; do
    git -C "$lab" show "$ref:depuracion/zorro20261213/$fichero" > "zorro/$fichero"
done
cmp zorro/padres_tres_20261215.txt "$paquete/datos/padres_tres_20261215.txt"
for programa in indice piloto descensos contraste; do
    argumentos=()
    if [[ "$programa" = indice ]]; then argumentos=(--control); fi
    python3 -B -s -E "$paquete/control/$programa.py" "${argumentos[@]}" > "$programa.txt"
    cmp "$programa.txt" "$evidencia/$programa.txt"
    echo "Comprobado $programa"
done
for programa in control_numerico contraste_local cruce_plazo cruce_directo control_borde; do
    argumentos=()
    case "$programa" in
        contraste_local) argumentos=(--zorro "$PWD/zorro");;
        cruce_plazo) argumentos=(--hasta 8192 --registro fracciones_8192.txt);;
        cruce_directo) argumentos=(--registro fracciones_8192.txt);;
        control_borde) argumentos=(--lean "$controles/Borde.lean");;
    esac
    python3 -B -I "$controles/$programa.py" --paquete "$paquete" "${argumentos[@]}" > "$programa.txt"
    cmp "$programa.txt" "$evidencia/$programa.txt"
    echo "Comprobado $programa"
done
cmp fracciones_8192.txt "$evidencia/fracciones_8192.txt"
for f in Salidas PuenteFases Contraofensiva Reinicios TresCimas QuinceMenos BasesPadres IdentidadBase RedBase Ramas Cota Revision Borde; do
    case "$f" in
        Salidas|PuenteFases|Contraofensiva)
            git -C "$lab" show "$ref:depuracion/raton20261212/$f.lean" > "$f.lean";;
        Ramas|Cota) cp "$paquete/lean/$f.lean" .;;
        Revision|Borde) cp "$controles/$f.lean" .;;
        *) git -C "$lab" show "$ref:depuracion/zorro20261213/$f.lean" > "$f.lean";;
    esac
    lean -j2 -s 131072 -o "$f.olean" "$f.lean" > "$f.txt" 2>&1 || { cat "$f.txt"; exit 1; }
    if grep -E 'sorryAx|uses .sorry.|error:' "$f.txt"; then exit 1; fi
    if [[ -f "$evidencia/$f.txt" ]]; then cmp "$f.txt" "$evidencia/$f.txt"; fi
    echo "Compilado $f"
done
echo 'Coinciden todos los controles locales. Certificado.lean requiere las fuentes externas.'
