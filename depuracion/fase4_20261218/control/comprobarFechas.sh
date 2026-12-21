#!/usr/bin/env bash
# Ejecución aislada. La compilación usa las dependencias ya verificadas del cruce.
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
control="$base/control"
e="$base/evidencia"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
reproducir() {
    local fichero=$1
    shift
    python3 -B -I "$@" > "$fichero"
    cmp "$e/$fichero" "$fichero"
    printf '%s coincide\n' "$fichero"
}
piloto() {
    local opciones=(-O3 -std=c++17 -Wall -Wextra -Werror)
    g++ "${opciones[@]}" -o directo "$control/ceros.cpp"
    g++ "${opciones[@]}" -o bloques "$control/bloquesCeros.cpp"
    ./directo 212383 32 389 > signo
    ./directo 212383 32 389 pendiente > pendiente
    ./bloques 212383 32 389 > bloques.txt
    reproducir 58.csv "$control/ceros.py" --fecha 389 testigos --padre 212383 \
        --bits 32 --techo 1000 --listas signo bloques.txt
    reproducir 63.csv "$control/descensosPiloto.py" --fecha 389 --techo 501 \
        --listas pendiente bloques.txt --lean "$base/lean/DescensosPiloto.lean"
}
padres() {
    local opciones=(-O3 -std=c++17 -Wall -Wextra -Werror)
    local archivo="$base/../zorro20261213/padres_tres_20261215.txt"
    local panel=(--padres "$archivo" --bits 21 --fecha 389)
    g++ "${opciones[@]}" -o bifurca "$control/ceros.cpp"
    g++ "${opciones[@]}" -o bloques "$control/bloquesCeros.cpp"
    for modo in bifurca bloques; do
        python3 -B -I "$control/lanzarPadres.py" "${panel[@]}" \
            --modo "$modo" --programa "./$modo" > "$modo.panel"
    done
    python3 -B -I "$control/familiasPadres.py" "${panel[@]}" --tope 1200 --solo-bajos > 70.txt
    python3 -B -I "$control/familiasPadres.py" "${panel[@]}" --tope 1200 \
        --bifurca bifurca.panel --bloques bloques.panel --salida 70.csv >> 70.txt
    cmp "$e/70.csv" 70.csv
    cmp "$e/70.txt" 70.txt
    echo '70.csv y 70.txt coinciden'
}
ternarias() {
    local archivo="$base/../zorro20261213/padres_tres_20261215.txt"
    g++ -O3 -std=c++17 -Wall -Wextra -Werror -o digitos "$control/digitosPadres.cpp"
    cut -d' ' -f1 "$archivo" | ./digitos 12 > 76.csv
    cmp 76.csv "$e/76.csv"
    reproducir 76_total.csv "$control/digitosPadres.py" --padres "$archivo" \
        --tabla 76.csv --casillas "$e/57.csv" --cifras 12
}
socios() {
    g++ -O3 -std=c++17 -Wall -Wextra -Werror -o cuenta "$control/masaCentros.cpp"
    ./cuenta 188 "$(python3 -B -I -c 'print(2**188//3**100)')" > 80.csv
    cmp 80.csv "$e/80.csv"
    reproducir 80.txt "$control/masaCentros.py" --exponente 100 --alto 188 --paso 15
    tail -n+3 80.txt | cut -d, -f1,2 > centros
    tail -n15 80.csv | cmp centros -
}
fechas() {
    reproducir 72.csv "$control/encuentrosRacha.py" --hasta 100 --radio 200000 \
        --fecha 389 --ejemplos 72_ejemplos.csv
    cmp 72_ejemplos.csv "$e/72_ejemplos.csv"
    reproducir 74.txt "$control/diecinueve.py" --tabla 72_ejemplos.csv --fechas 2 3 16 389 1024
    reproducir 68.csv "$control/casillasAbiertas.py" --tabla "$e/57.csv" --fin 389 \
        --padre 212383 --guardar 68_piloto.csv
    cmp "$e/68_piloto.csv" 68_piloto.csv
    python3 -B -I "$control/tablaPadres.py" --tabla "$e/70.csv" > DescensosPadres.lean
    cmp "$base/lean/DescensosPadres.lean" DescensosPadres.lean
    python3 -B -I "$control/emiteCien.py" --paso 256 > Cien.lean
    cmp "$base/lean/Cien.lean" Cien.lean
    reproducir 57.csv "$control/ceros.py" --fecha 389 casillas \
        --padres "$base/../zorro20261213/padres_tres_20261215.txt"
    reproducir visita75.txt "$control/visitaCorta.py" --n 57975747591583 --pasos 411 --socio 75
    reproducir 65.csv "$control/traslacionTernaria.py" --pasos 4 9 16 --inicio 0 --traslaciones 1 2 3 9 27
    reproducir 67.csv "$control/leyTernaria.py" --nivel 5 --pasos 4
    reproducir 60.txt "$control/dosImpares.py" --base 212383 --paso 589824 --bits 14 --fin 1024
    reproducir 61.csv "$control/fechasComunes.py" --datos "$e/58.csv" --bits 8 --corte 389 --fin 6000
}
formal() {
    : "${LEAN_PATH:?Faltan los objetos verificados de los 430 módulos, Banthia y Mathlib}"
    export LEAN_PATH="$tmp:$LEAN_PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2 LEAN_NUM_THREADS=1
    lean --version > fechaAxiomas.txt
    for nombre in ColaCeros DescensosPiloto PlazoPiloto DosImpares FechaComun MarcaPositiva FechaProgresion TraslacionTernaria \
            CasillasAbiertas DescensosPadres EscalonPadres PlazoPadres \
            ImparesSocio CentroSocio ConstruyeSocio FechaSocio Diecinueve SocioUnico CincoClases CompruebaCentro Cien; do
        cp "$base/lean/$nombre.lean" .
        if ! lean -j1 -s 131072 -DautoImplicit=false -o "$nombre.olean" "$nombre.lean" > "$nombre.log" 2>&1; then
            cat "$nombre.log" >&2
            exit 1
        fi
        test "$(grep -c '^#print axioms ' "$nombre.lean")" = "$(grep -Ec 'depends on axioms|does not depend on any axioms' "$nombre.log")"
        if grep -Ev "^'[^']+' (does not depend on any axioms|depends on axioms: \\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\\])$" "$nombre.log"; then
            exit 1
        fi
        cat "$nombre.log" >> fechaAxiomas.txt
    done
    cat fechaAxiomas.txt
    cmp "$e/fechaAxiomas.txt" fechaAxiomas.txt
}
if (($# == 0)); then
    echo 'Elegir piloto, padres, ternarias, socios, fechas o formal.' >&2
    exit 2
fi
for grupo in "$@"; do
    case "$grupo" in
        piloto|padres|ternarias|socios|fechas|formal) "$grupo" ;;
        *) echo "Control desconocido $grupo" >&2; exit 2 ;;
    esac
done
