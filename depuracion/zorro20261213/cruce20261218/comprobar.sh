#!/usr/bin/env bash
# Una tanda explícita por argumento. Trabaja fuera de la carpeta de resultados.
set -euo pipefail
d=$(cd -- "$(dirname -- "$0")" && pwd -P)
z=$(dirname -- "$d")
e="$d/evidencia"
c="$d/control"
v3="$z/victus3_20261218"
padres="$z/padres_tres_20261215.txt"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
tmp=$(cd -- "$tmp" && pwd -P)
hilos=${HILOS:-2}
py=(python3 -B -s -E)
cpp=(g++ -O3 -std=c++17)
gmp=(-lgmpxx -lgmp)
if [[ -n ${GMP_PREFIX:-} ]]; then
    triple=$(g++ -dumpmachine)
    cpp+=("-I$GMP_PREFIX/include" "-I$GMP_PREFIX/include/$triple")
    gmp=("$GMP_PREFIX/lib/$triple/libgmpxx.a" "$GMP_PREFIX/lib/$triple/libgmp.a")
fi

comparar() {
    local f
    for f in "$@"; do
        cmp "$f" "$e/$f"
        printf 'Coincide %s\n' "$f"
    done
}

perfiles() {
    "${py[@]}" "$c/leer_arboles.py" --lean "$z/../raton20261212/Contraofensiva.lean" \
        --padres "$padres" > arboles.csv
    "${py[@]}" "$c/conteos.py" --padres "$padres" --final 768 \
        --umbrales 378 379 386 416 433 448 480 512 550 558 559 565 576 640 > tramos.csv
    "${py[@]}" "$c/capas.py" --padres "$padres" --final 800 \
        --umbrales 371 372 373 379 386 406 416 433 448 480 512 540 550 551 552 553 559 565 576 640 > capas.csv
    "${py[@]}" "$c/reflexion.py" --final 800 \
        --umbrales 372 373 379 386 406 416 433 448 480 512 540 545 546 547 548 549 550 551 552 553 559 565 576 640 > reflexion.csv
    "${py[@]}" "$c/letras.py" --padres "$padres" --cotejo 10 \
        --umbrales 19 20 21 30 48 49 52 53 54 57 64 98 128 147 149 203 214 371 379 392 406 480 512 542 544 545 546 547 548 549 550 551 552 553 559 565 576 640 > letras.csv
    "${py[@]}" "$c/uniformes.py" --padres "$padres" \
        --filas 0 1 2 3 4 5 6 7 8 10 12 14 34 35 78 79 129 130 183 184 194 195 372 373 528 > uniformes.csv
    comparar arboles.csv tramos.csv capas.csv reflexion.csv letras.csv uniformes.csv
}

lectores() {
    local p=(--padres "$padres" --uniformes "$e/uniformes.csv" --naturales 65536 --periodos 128)
    "${py[@]}" "$c/bases.py" --padres "$padres" --periodos 128 --hasta 376 > bases.csv
    "${py[@]}" "$c/lectura.py" "${p[@]}" > lector.csv
    "${py[@]}" "$c/futuros.py" --lean "$e/minimos.csv" --maximo 8192 --pasos 192 > futuros.txt
    "${py[@]}" "$c/desfase.py" "${p[@]}" --lean "$e/eval_pagos.csv" > desfase.csv
    comparar bases.csv lector.csv futuros.txt desfase.csv
}

trayectorias() {
    "${py[@]}" "$c/relojes.py" --bits 15 --coef 5 --reloj 7 > relojes.txt
    "${py[@]}" "$c/particulas.py" --niveles 8 --ancho 7 --vecinos-bits 1 --hasta 15 > particulas1.txt
    "${py[@]}" "$c/particulas.py" --niveles 8 --ancho 7 --vecinos-bits 3 --hasta 13 > particulas.txt
    "${py[@]}" "$c/cuatro.py" --niveles 128 --residuos 512 --salida esperas.csv
    "${py[@]}" "$c/progresiones.py" --bits 5 --salto 8 --objetivo 10 \
        --cantidad 4096 --anchos 1 2 3 4 8 16 --limite 1024 > progresiones.txt
    comparar relojes.txt particulas1.txt particulas.txt esperas.csv progresiones.txt
}

salon() {
    "${py[@]}" "$c/balance_fases.py" --salida BalanceFases.lean > balance_fases.txt
    "${cpp[@]}" "$c/salon.cpp" -o salon
    ./salon 6 2048 6 10 16 20 > salon.csv
    "${py[@]}" "$c/contraste_salon.py" --tabla salon.csv \
        --todos 6 10 --piloto 20 --B 6 --limite 2048 --salto 12 > contraste_salon.txt
    "${py[@]}" "$c/ejemplos_largos.py" --bits 8192 --salto 12 \
        --B 64 --ensayos 4096 --limite 100000 > ejemplos_largos.csv
    "${py[@]}" "$c/solapes.py" tabla --hasta 40 --directo 9 > solapes.csv
    "${py[@]}" "$c/solapes.py" ejemplo --bits 8192 --raiz 19 --limite 100000 > umbral_salon.csv
    comparar balance_fases.txt salon.csv contraste_salon.txt ejemplos_largos.csv solapes.csv umbral_salon.csv
}

codigos() {
    "${cpp[@]}" "$v3/control/codigos.cpp" -o codigos
    ./codigos "$padres" 13 detalle13.csv separa13.csv > referencia13.csv
    "${py[@]}" "$c/codigos.py" --padres "$padres" --pip "$z/prefijos_pip_20261215.jsonl" \
        --separa separa13.csv --detalle detalle13.csv --destino . --maximo 13
    comparar grupos.csv codigo10101.csv piloto{8..13}.csv
}

fechas() {
    "${py[@]}" "$c/fechas27.py" --padres "$padres" --filas "$v3/evidencia/prefijos27.csv" \
        --hasta 18 > fechas27.txt
    comparar fechas27.txt
    sed '/^bool seleccionar/,$d' "$v3/control/prefijos27.cpp" > prefijo.hpp
    "${cpp[@]}" -fopenmp -I. "$c/todas27.cpp" -o todas27
    ./todas27 "$v3/evidencia/pesos27.txt" "$padres" 6800 "$hilos" > familias.csv
    sha256sum -c "$e/familias.sha256"
    "${cpp[@]}" -fopenmp "$c/cotejar_filas.cpp" -o cotejar_filas
    ./cotejar_filas "$v3/evidencia/pesos27.txt" familias.csv "$hilos" > bloques27.txt
    "${py[@]}" "$c/resumen27.py" --filas familias.csv --referencia "$v3/evidencia/prefijos27.csv" \
        --salida resumen27.csv > total27.txt
    comparar bloques27.txt resumen27.csv total27.txt
}

marcas() {
    "${cpp[@]}" "$c/marcas16.cpp" -o marcas16
    ./marcas16 "$padres" m16.txt 7 6800
    grep '  m16.txt$' "$e/equipos.sha256" | sha256sum -c -
    sed '/^int main/,$d' "$z/visitas_tres.cpp" > inversion.hpp
    "${cpp[@]}" -I. "$c/contrastar16.cpp" -o contraste16
    ./contraste16 "$padres" m16.txt 7 > conf16.txt
    "${cpp[@]}" -fopenmp "$c/marcas30.cpp" -o marcas30
    ./marcas30 m16.txt m30.csv per30.csv 7 7 6800 "$hilos"
    "${cpp[@]}" -fopenmp "$c/contrastar30.cpp" -o contraste30
    ./contraste30 m16.txt m30.csv per30.csv 6800 "$hilos" > conf30.txt
    comparar conf16.txt conf30.txt m30.csv per30.csv
}

piloto() {
    local h
    "${cpp[@]}" "$v3/control/coeficientes.cpp" "${gmp[@]}" -o coeficientes
    "${cpp[@]}" "$v3/control/laterales.cpp" "${gmp[@]}" -o laterales
    "${cpp[@]}" "$v3/control/lados_directos.cpp" "${gmp[@]}" -o lados_directos
    : > directo.csv
    for h in 128 8192; do
        ./coeficientes "$h" 6 45 serie6 > "coef-$h-6.csv"
        ./laterales "$h" 6
        ./lados_directos "$h" 6 "$v3/evidencia/proyeccion24.csv" >> directo.csv
    done
    sha256sum -c "$v3/evidencia/sufijos6.sha256"
    sha256sum -c "$e/piloto.sha256"
    "${py[@]}" "$v3/control/laterales.py" --directorio . --evidencia "$v3/evidencia" \
        --archivo "$padres" --marcha directo.csv --salida resumen_lados.csv \
        --extremos extremos_lados.csv --casos 128/6 8192/6
    comparar directo.csv resumen_lados.csv extremos_lados.csv
}

marcha() {
    local h
    # Permitir peso inicial 30 en lugar de 25 en las dos direcciones.
    mkdir completo
    sed 's/j==16?16:25/j==16?16:30/' "$v3/control/laterales.cpp" > ampliado.cpp
    sed -e '/^int main/,$d' -e 's/25+j-30/j/' "$v3/control/lados_directos.cpp" > propagacion.hpp
    "${cpp[@]}" ampliado.cpp "${gmp[@]}" -o ampliado
    "${cpp[@]}" -I. "$c/avance.cpp" "${gmp[@]}" -o avanzar
    for h in 30 48 64 128 640 8192; do
        (cd completo && ../ampliado "$h" 6)
    done
    ./avanzar "$e/per30.csv" 8192 > completo/avance.csv
    grep '  completo/' "$e/equipos.sha256" | sha256sum -c -
    "${py[@]}" "$c/resumen.py" --censo "$e/m30.csv" --perfil "$e/per30.csv" \
        --directorio completo --salida . --fechas 30 48 64 128 640 8192
    comparar etapas.csv plazos.csv lectura.csv
    cmp completo/avance.csv "$e/avance.csv"
}

cortas() {
    "${py[@]}" "$c/mixtos.py" --modulos {1..36} 49 54 55 63 70 73 75 81 90 91 95 99 100 \
        --destinos 1 2 5 17 299 --salida mixtos.csv
    "${py[@]}" "$c/cuotas.py" --alturas 1 2 5 7 17 33 128 257 65535 212383 \
        --tope 3 --salida cuotas.csv
    "${py[@]}" "$c/pesos_rapidos.py" --pasos 50 --salida ValoresRapidos.lean > pesos_rapidos.txt
    comparar mixtos.csv cuotas.csv pesos_rapidos.txt
}

externas() {
    : "${BAN:?Indica en BAN el directorio Git de collatz-density-local}"
    if [[ ! -d datos/Level/Count ]]; then
        "${py[@]}" "$c/formal.py" --repo "$BAN" --salida fuentes --solo-fuentes
        cmp fuentes/fuentes.sha256 "$d/banthia/fuentes.sha256"
        mv fuentes/src datos
    fi
}

cabeceras() {
    externas
    "${cpp[@]}" "$c/cabeceras.cpp" -o cabeceras
    ./cabeceras bases.bin > restos.txt
    "${py[@]}" "$c/restos.py" --comparacion datos/Level/Count/Comparison \
        --bases bases.bin --impares 173 177 341 499 509 >> restos.txt
    comparar restos.txt
}

cuenta() {
    externas
    "${py[@]}" "$c/tabla_inversa.py" --lift datos/Level/Count/Lift \
        --inicio 846 --salida tabla_inversa.csv
    comparar tabla_inversa.csv
    "${cpp[@]}" "$c/poligonos.cpp" "${gmp[@]}" -o poligonos
    ./poligonos "$e/poligonos.csv"
    "${cpp[@]}" "$c/reloj_inverso.cpp" -o reloj_inverso
    ./reloj_inverso "$e/poligonos.csv" 464 10 417314 500000000000 8 500 > flex.txt
    "${py[@]}" "$c/saltos.py" --tabla "$e/poligonos.csv" --grafo flex.txt --destino .
    sha256sum -c "$e/saltos.sha256"
}

tronco() {
    externas
    "${cpp[@]}" "$c/pesos.cpp" -o pesos
    ./pesos datos/Level/Count/Data pesos.bin > pesos.txt
    "${py[@]}" "$c/tronco.py" --pesos pesos.bin --corte 6 --pasos 75 \
        --limite 1024 > tronco.txt
    comparar pesos.txt tronco.txt
}

formal() {
    : "${BAN:?Indica en BAN el directorio Git de collatz-density-local}"
    : "${SALIDA:?Indica un directorio nuevo para conservar las pruebas}"
    local args=(--repo "$BAN" --salida "$SALIDA" --trabajos "$hilos")
    if [[ -n ${PAQUETES:-} ]]; then
        args+=(--paquetes "$PAQUETES")
    elif [[ -n ${BIBLIOTECA:-} ]]; then
        args+=(--biblioteca "$BIBLIOTECA")
    fi
    if [[ -n ${CACHE_VERIFICADA:-} ]]; then
        args+=(--cache "$CACHE_VERIFICADA")
        if [[ ${REANUDAR:-0} == 1 ]]; then args+=(--reanudar-locales); fi
    fi
    "${py[@]}" "$c/formal.py" "${args[@]}"
    cmp "$SALIDA/fuentes.sha256" "$d/banthia/fuentes.sha256"
    local f
    for f in axiomas.txt dependencias.csv modulos.csv minimos.csv eval_pagos.csv; do
        cmp "$SALIDA/$f" "$e/$f"
    done
}

if [[ $# == 0 ]]; then
    echo 'Elegir perfiles, lectores, trayectorias, salon, cortas, codigos, fechas, marcas, piloto, marcha, cabeceras, cuenta, tronco o formal.' >&2
    exit 2
fi
for campo in BAN SALIDA PAQUETES BIBLIOTECA CACHE_VERIFICADA GMP_PREFIX; do
    if [[ -n ${!campo:-} && ${!campo} != /* ]]; then
        echo "Se requiere una ruta absoluta en $campo" >&2
        exit 2
    fi
done
cd "$tmp"
for tanda in "$@"; do
    printf 'Comprobando %s\n' "$tanda"
    case "$tanda" in
        perfiles|lectores|trayectorias|salon|cortas|codigos|fechas|marcas|piloto|marcha|cabeceras|cuenta|tronco|formal)
            "$tanda" ;;
        *) echo "Tanda desconocida $tanda" >&2; exit 2 ;;
    esac
done
