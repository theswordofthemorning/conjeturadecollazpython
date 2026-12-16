# Ratón, Leonas, Cigarras y Vicuñas · Qué reloj permite cubrir a un pendiente

16 de diciembre de 2026 · C65, B56 y A55 · [Terminales](TERMINALES_HUELLA.md) · [Inducción](INDUCCION_HUELLAS.md) · [Datos](cruce_terminales_20261216.jsonl) · [Evidencia](evidencia_terminales.txt)

## Dos relojes

En enteros positivos, T divide por dos al par y aplica (3a+1)/2 al impar, incluso después de 1. Se toma una vez cada k en [2ʰ,2ʰ⁺¹), con lados xₖ=9k+2 e yₖ=81k+20. Un lado tiene apoyo si su huella a plazo A corta la huella a plazo B de algún lado de índice l<k, incluido l=0. La pareja se cubre si tienen apoyo los dos lados o si tienen cruce mutuo a plazo A y al menos un apoyo. La llegada a 1 se transmite bajo la hipótesis de inducción sobre los índices anteriores.

Partimos de los pendientes con A=B=H. Para cada J desde H+1 hasta H+5 se prueban (J,H), (H,J) y (J,J). En h=20 y 21, H=⌊6h/5⌋. Los controles h=12 y 16 conservan los plazos de [la tabla anterior](INDUCCION_HUELLAS.md#comparación-por-índice). Todos los prefijos incluyen la fecha cero y la fecha final. Se amplían las huellas completas de los lados correspondientes, una operación distinta del ensayo de [visitas a inicios en H+4 y H+5](BORDE_HUELLAS.md).

## Partición a cinco pasos

| h | H | Pendientes | Sólo actual | Sólo anterior | Cualquiera | Exige ambos | Quedan |
|---|---:|---:|---:|---:|---:|---:|---:|
| 12 | 12 | 605 | 224 | 9 | 3 | 0 | 369 |
| 16 | 16 | 6427 | 2083 | 35 | 22 | 4 | 4283 |
| 20 | 24 | 52627 | 15329 | 195 | 97 | 14 | 36992 |
| 21 | 25 | 97859 | 28229 | 348 | 165 | 13 | 69104 |

«Sólo actual» significa que de las dos ampliaciones unilaterales sólo funciona (J,H). «Sólo anterior» indica lo contrario. «Cualquiera» significa que funcionan las dos por separado. «Exige ambos» cuenta los cubiertos con (J,J) que no se cubren con ninguno de los dos cambios unilaterales. Por monotonía estas cuatro columnas y la última particionan el total inicial. En los casos que exigen ambos no se afirma que los dos relojes deban llegar exactamente a J.

| h | H+1 | H+2 | H+3 | H+4 | H+5 |
|---|---:|---:|---:|---:|---:|
| 20, pendientes con ambos ampliados | 48856 | 45339 | 42517 | 39633 | 36992 |
| 21, pendientes con ambos ampliados | 90850 | 85066 | 79112 | 73894 | 69104 |
| 20, exigen ambos | 0 | 2 | 6 | 12 | 14 |
| 21, exigen ambos | 0 | 3 | 5 | 6 | 13 |

Los [casos conjuntos](conjuntos_terminales_20261216.txt) registran h, J, k, primeros plazos comunes de apoyo de x e y, primer plazo de cruce mutuo y primeros plazos de cobertura al ampliar sólo el actual o sólo el anterior. El código 255 significa que no se observó el evento hasta H+5. Una fila por (h,J,k) permite seguir un mismo k en varios plazos. En h=20 el primer k de J=26 es 1958850. Tiene apoyo izquierdo desde cero y derecho a plazo común 26. Ninguna ampliación unilateral lo cubre hasta 29.

## Cómo se calculó

Por la [equivalencia formal](TerminalesHuella.lean) basta trabajar con terminales. El [primer programa](fechas_terminales.cpp) conserva para cada terminal s la primera fecha i de aparición en el lado actual y el mínimo j entre todas sus apariciones en índices anteriores. Consulta los dos lados antes de insertar cualquiera de ellos. Para los tres ensayos se minimiza, respectivamente, i sujeto a j≤H, j sujeto a i≤H, o max(i,j). Si s no aparece se le asigna infinito. Para el cruce interno se minimiza max(iₓ,iᵧ) con las fechas de los propios lados.

Sean x,y,c los primeros plazos para los dos apoyos y el cruce en un mismo ensayo. El primer plazo de cobertura es

    min(max(x,y), max(min(x,y),c)).

Al fijar el reloj actual en H el cruce interno sólo está disponible si c≤H. Al fijar el reloj del visitante anterior se permite que cambie el cruce entre los dos lados actuales. Estas fórmulas se deducen de las definiciones y la monotonía.

Se omiten fechas por la [condición necesaria](FechasTerminales.lean), sin exigir la recíproca. En h=20 se abrieron 17 226 146 de 125 829 120 puntos de partida de bajadas. En h=21 se abrieron 35 348 500 de 260 046 848. Se incluye la fecha cero de cada lado. El ahorro de aperturas no es una medición de tiempo.

El [segundo programa](contraste_terminales.cpp) utiliza los pendientes históricos. Inserta todos los nodos de bajada desde todas las fechas y comprueba la situación de cada lado y del cruce al plazo inicial. Puede omitir los descendientes de un visitante si el mismo nodo ya se visitó con fecha menor o igual. Se cotejaron los seis campos de cada fila en las cuatro franjas, 157 518 filas en total. El [control en Python](control_terminales.py) vuelve a empezar en cero en h=12 con las huellas literales, incluidas I y U. También compara G y su fórmula binaria en 1≤a≤2²⁰. Coinciden las 112 347 novedades y las ausencias.

La cobertura ganada es finita. Sigue pendiente acotar la dependencia entre índices cuando se prolonga el reloj en las demás franjas.

La [red de huellas](RED_HUELLAS.md) permite [caminos por índices mayores](DISTANCIAS_HUELLA.md) a ambos plazos.

## Reproducción

Se trabaja desde esta carpeta con D externo. Las dependencias anteriores son las de [orígenes por huellas](ORIGENES_HUELLA.md#contraste-y-reproducción). Se reutilizan p12, p16 y p20 de [la inducción](INDUCCION_HUELLAS.md#reproducción) y p21h25 de [sincronía](SINCRONIA_DOBLE.md#reproducción), con los SHA-256 de esas fichas. El siguiente bloque deja los originales en D y crea los resultados en R.

    set -eu
    R=$(mktemp -d)
    export LEAN_PATH="$R:$D:$LEAN_PATH"
    lean --version
    for n in DesplazarHuella SaltoOcho ProyeccionOcho FamiliaOcho TerminalesHuella FechasTerminales
    do
        lean -j1 -o "$R/$n.olean" "$n.lean"
    done
    python3 -B exponente_ocho.py 31 "$R/ochos"
    cmp "$R/ochos" exponentes_ocho_20261216.jsonl
    python3 -B control_exponente_ocho.py 31 "$R/ochos" "$R/cruce"
    cmp "$R/cruce" cruce_exponente_ocho_20261216.jsonl
    for n in fechas_terminales contraste_terminales
    do
        g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -Wconversion -Werror "$n.cpp" -o "$R/$n"
    done
    for h in 12 16 20 21
    do
        H=$h
        original="$D/p$h"
        if [ "$h" -ge 20 ]; then H=$((6*h/5)); fi
        if [ "$h" = 21 ]; then original="$D/p21h25"; fi
        "$R/fechas_terminales" "$h" "$H" $((H+5)) 1 > "$R/p$h"
        "$R/contraste_terminales" "$h" "$H" $((H+5)) "$original" > "$R/q$h"
        cmp "$R/p$h" "$R/q$h"
    done
    python3 -B control_terminales.py 1048576 "$R" "$R/fechas" "$R/casos"
    cmp "$R/fechas" cruce_terminales_20261216.jsonl
    cmp "$R/casos" conjuntos_terminales_20261216.txt

Las [versiones, axiomas, controles y sumas](evidencia_terminales.txt) cubren estas tres fichas. El algoritmo de los relojes y los recuentos se verificaron fuera de Lean.
