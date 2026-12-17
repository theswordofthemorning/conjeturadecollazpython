# Ratón, Leonas, Cigarras y Vicuñas · Particiones reconstruidas sólo por fechas

16 de diciembre de 2026 · C136, B127 y A126 · [Evidencia](evidencia_ventana_exacta.txt)

Se usa T positivo. En [la reconstrucción](RECONSTRUCCION_HOJAS.md) sólo hacen falta valores ordinarios del prefijo, λ y el indicador final de 1. El [cálculo en C++](red_por_visitas.cpp) une lados por etiquetas n+1 y reserva cero para el indicador. No ramifica ni consulta las componentes anteriores hasta terminar cada partición.

Para h=13,…,21 se comparan L=2^(h+1), H=⌊6h/5⌋ y H+5, manteniendo L fijo. Se comprobaron el mínimo bruto de cada código, el mínimo elegido por componente (también su ausencia), sus lados y su número de etiquetas contra los inventarios de [transición](CONTROL_TRANSICION.md) y [sincronía](CONTROL_SINCRONIA.md). No hubo discrepancias.

| Suma sobre 18 cortes | Casos |
|---|---:|
| Lados con repetición entre cortes | 33 488 896 |
| Etiquetas distintas por corte | 23 282 265 |
| Componentes | 398 509 |
| Lados fuera de la componente de 1 | 712 591 |
| Lados que tienen la hoja 1 | 472 089 |
| Visitas ordinarias 20 módulo 27 leídas | 164 944 391 |
| Pasos de T para leer los prefijos | 1 253 664 765 |

En [el corte h=21, H=25](particiones_visitas_20261216.txt), 78 391 lados tienen la hoja 1 y 8 198 173 están en su componente. La diferencia mide el efecto del cierre por contactos. Los pasos no incluyen el cálculo de λ.

El [control pequeño](control_marcas_anidadas.py) comparó las huellas con todas las ramas por separado en 147 456 pares de entrada y plazo (1…16 384 y 0…8), con 287 628 incidencias. Incluye 1, 3, 5, 11, 17 y 35. En las [cadenas](MARCAS_ANIDADAS.md) se verificaron las ramas testigo y las fechas de 8 385 marcas para j=0…128, sin enumerar todas las hojas de los enteros grandes.

## Reproducción

Desde esta carpeta, usar rutas absolutas B para los inventarios, G para los grupos, P para las [prolongaciones](CONTROL_PROLONGACIONES.md) y E para [los extremos](CONTROL_EXTREMOS.md). Incluir en LEAN_PATH los módulos anteriores.

    set -eu
    R=$(mktemp -d)
    export LEAN_PATH="$R:$LEAN_PATH"
    lean --version
    for n in PlazoHojas RelojCorte TodasLasPrevias VentanaExacta PrefijoExacto PuntoFinal ReconstruccionHojas LongitudVentana MarcasAnidadas DescensoAnidado
    do
        lean -j1 -o "$R/$n.olean" "$n.lean"
    done
    python3 -B control_marcas_anidadas.py 16384 8 128
    g++ -std=c++17 -O3 -Wconversion -Wall -Wextra -Wpedantic -Werror red_por_visitas.cpp -o "$R/visitas"
    "$R/visitas" 13 21 "$B" "$G" > "$R/particiones"
    python3 -B control_ventana_exacta.py "$B" "$P" "$E" "$R/cruce" 13 21 > "$R/calendario"
    cmp "$R/particiones" particiones_visitas_20261216.txt
    cmp "$R/calendario" ventana_exacta_20261216.txt
    cmp "$R/cruce" cruce_ventana_exacta_20261216.jsonl

El [segundo contraste](ENTRADAS_BASE.md) utiliza las fechas K previamente medidas. La reconstrucción completa de las particiones prescinde de ellas.
