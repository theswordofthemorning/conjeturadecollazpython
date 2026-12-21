#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C.UTF-8
base=$(cd "$(dirname "$0")/.." && pwd)
c="$base/control"
e="$base/evidencia"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"

if (($# != 1)) || [[ "$1" != padres && "$1" != salto ]]; then
    echo "Elegir padres o salto" >&2
    exit 2
fi
for fuente in precioReserva precioPorAltura candidatosReserva reservasPorGrupo; do
    g++ -std=c++17 -Wall -Wextra -Werror -O3 -o "$fuente" "$c/$fuente.cpp"
done

if [[ "$1" = padres ]]; then
    cp "$e/118.csv" inicial.csv
else
    python3 -B -I "$c/porSalto.py" --origen 524287 --hasta 389 > porSalto.csv
    cmp porSalto.csv "$e/porSalto.csv"
    sed 's/^524287,.*/524287,0,524287,344373767,16/' "$e/118.csv" > inicial.csv
fi
tail -n +2 inicial.csv | cut -d, -f3,4 | tr , ' ' | ./precioReserva 28 > a.csv
tail -n +2 inicial.csv | cut -d, -f3 | ./precioPorAltura 28 > b.csv
cmp a.csv b.csv

if [[ "$1" = padres ]]; then
    cmp a.csv "$e/precios28.csv"
    cp inicial.csv tabla.csv
    python3 -B -I "$c/ventanasReserva.py" --tabla tabla.csv --costes a.csv \
        --reserva 373 --tolerancia 49/100000000 --salida ventanas --detalle tramos > cola.csv
    python3 -B -I "$c/limitesReserva.py" --tabla tabla.csv --costes b.csv \
        --reserva 373 --tolerancia 49/100000000 --salida otras --detalle bruto > prueba.csv
    cmp ventanas otras
    cmp tramos bruto
    cmp cola.csv prueba.csv
    marca=
    cantidad=6800
    umbral=1/2000000
else
    python3 -B -I "$c/costeSalto.py" --coste a.csv --tabla tabla.csv \
        --corte 636 --reserva 373 --ventanas ventanas --cola cola.csv --resultado etiqueta.csv
    cmp etiqueta.csv "$e/etiquetaD.csv"
    marca=D
    cantidad=1
    umbral=1/125000000
fi
echo "Etiquetas y ventanas comprobadas"
./candidatosReserva < ventanas > posibles 2> cuenta1
./reservasPorGrupo < ventanas > altos 2> cuenta2
python3 -B -I "$c/centrosReserva.py" --tabla tabla.csv --cola cola.csv --ventanas ventanas \
    --lista1 posibles --lista2 altos --cuenta1 cuenta1 --cuenta2 cuenta2 --detalle centros.csv \
    --cotas cotas.csv --reserva 373 --cantidad "$cantidad" --umbral "$umbral" > resumen.csv
python3 -B -I "$c/repasarCentros.py" --tabla tabla.csv --cola cola.csv --lista altos \
    --detalle centros.csv --resumen resumen.csv --cotas cotas.csv --reserva 373 --umbral "$umbral"
python3 -B -I "$c/identidadesPar.py" --tabla tabla.csv --centros centros.csv --reserva 373 > visitas.csv
for salida in centros resumen cotas visitas; do
    cmp "$salida.csv" "$e/$salida$marca.csv"
done
echo "Recuentos, centros, cotas e identidades comprobados"
