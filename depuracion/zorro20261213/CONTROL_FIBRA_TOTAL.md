# Ratón, Leonas, Cigarras y Vicuñas · Control de los regresos y las salidas

16 de diciembre de 2026 · C98, B89 y A88 · [Programa](control_fibra_total.py) · [Cruces](cruce_fibra_total_20261216.jsonl) · [Ejemplos](ejemplos_fibra_total_20261216.txt) · [Evidencia](evidencia_fibra_total.txt)

## Prefijos y población

Con T par igual a la mitad e impar igual a (3x+1)/2, prolongado tras 1, se enumeraron todos los antecedentes de xⱼ para 0≤j<4096. Se cotejó la ficha con la primera visita directa y se compararon los conjuntos obtenidos por bajadas desde cada fecha con la [escala](ESCALA_TOTAL.md). Los 16 384 antecedentes dieron 151 558 prefijos de H=0 a t+3. En los 8191 casos con j≡2 módulo 3 se buscó por anchura la primera fecha de contacto. Se comprobaron asimismo los tres [bordes aritméticos](PLAZO_TOTAL.md) y el [desvío](RECORTE_TOTAL_Y.md).

En los 18 escenarios se reutilizan las [tablas de ambos motores](CONTROL_DERECHAS.md#población-y-plazos), idénticas byte a byte por escenario. Se cuentan apariciones para h=13…21 con L=2^(h+1) y H=⌊6h/5⌋ o cinco pasos más. A cada plazo se vuelven a seleccionar las componentes cuyo mínimo elegido w pertenece a [L,2L). Un mismo código puede contarse en varios escenarios. Los inventarios incluyen todos los lados de cada componente seleccionada.

## Regresos interiores

| h | H | Códigos | Regresos interiores | Destinos distintos | Exteriores | Cadena interior máxima |
|---|---:|---:|---:|---:|---:|---:|
| 19 | 22 | 25 925 | 2358 | 25 790 | 23 499 | 7 |
| 19 | 27 | 18 161 | 1635 | 18 069 | 16 481 | 7 |
| 20 | 24 | 44 136 | 4041 | 43 907 | 39 989 | 7 |
| 20 | 29 | 31 192 | 2853 | 31 028 | 28 263 | 7 |
| 21 | 25 | 82 622 | 7342 | 82 210 | 75 111 | 5 |
| 21 | 30 | 58 219 | 5092 | 57 942 | 53 007 | 5 |
| 18 escenarios | — | 310 399 | 27 811 | 308 813 | 281 890 | 7 |

Se compararon hojas, conexiones y mínimos. En cada red se verificó que ninguna etiqueta ni destino se repartía entre componentes de mínimos distintos. Se reconstruyó cada grupo por tres vías, con todos los prefijos, con representantes y con la [red interior](RED_INTERIOR.md). En esta última se conservaron todos los terminales. Contando incidencias por código y una arista por regreso interior se pasó de 1 669 089 a 1 576 187 entradas. Este conteo no mide el tiempo de ejecución.

Sólo tres de los 310 399 códigos regresaron después de H y sus destinos eran exteriores. En 1586 fibras hubo varios códigos, en 1512 varios valores iniciales y en 550 conjuntos de hojas distintos. De los 23 247 códigos inferiores a w, 2450 regresaron dentro de la red y 476 a otro código inferior.

En 197 525 de las 234 959 componentes hubo una única salida distinta. En 12 201 el mínimo elegido tuvo regreso interior y en 3133 su destino fue un código inferior. Se hallaron cadenas de al menos dos regresos interiores en 2856 componentes. Desde cada código se siguieron los regresos hasta salir, con máximo siete. Esto no excluye la [alternativa de ciclo](SALIDA_INTERIOR.md) a otras alturas.

## Recortes conjuntos

De los 2825 giros con l≥L, m<L y E+3≤H, 609 tienen visita derecha y 198 izquierda desde otro código a tiempo. Hay 39 con ambas. Los **159 sólo izquierdos** reúnen 200 códigos testigo. En todos los casos se cotejó la búsqueda por bajadas a 72m+17 con la posesión de las dos etiquetas para cada elección de t. Se verificó además la llegada de cada marca a uno por iteración entera.

Contando pares de giro y testigo se obtuvieron 999 contactos. Al escoger para cada par el camino de menos bajadas y luego la menor fecha, hubo 803 visitas a A y 196 a 2A+1 seguidas de V. El último x antes de esa visita era exterior en los 999 casos. En la lista de antecedentes ordenada por índice, 243 ocuparon la primera posición, 755 la segunda y uno la tercera.

En cada escenario se mantuvieron las incidencias iniciales de los giros recortados y los demás lados enteros. La prueba de [recorte](RECORTE_TOTAL_Y.md) y la llegada de las marcas a uno hacen necesario que quede algún testigo por giro. De los 768 recortables por separado, sólo dos carecían de testigo fuera del conjunto de candidatos.

| h | H | w | Código conservado | Único testigo |
|---|---:|---:|---:|---:|
| 14 | 16 | 53879 | 37841 | 26577 |
| 21 | 25 | 5997935 | 4559825 | 7205649 |

Cada par impide retirar sus dos extremos. Al conservar el primero de cada par todos los demás candidatos tienen una visita desde fuera de la familia retirada. El programa reconstruye también las particiones antes y después. Por tanto, el máximo sumado en estos escenarios es **766**. Esta optimización afecta sólo a los 2825 giros indicados y preserva la conectividad de todos los lados.

## Unidades de las series

| Serie | Voto | Fórmula | Copa |
|---|---|---|---|
| fibra_apoyo | código inferior a w | destino admitido | código de destino inferior a w |
| fibra_cadena | componente | cadena de longitud al menos dos | destino de w inferior a w |
| fibra_destino | destino distinto | varios códigos de origen | destino admitido |
| fibra_igual | destino distinto | varios valores de origen | etiquetas desiguales |
| fibra_lado | código de lado | destino admitido | regreso dentro del plazo |
| fibra_recorte | giro con enlace | recortable individualmente | retirado en la solución máxima elegida |
| fibra_salida | componente | una única salida | destino de w admitido |
| fibra_visita | giro con enlace | visita derecha | visita izquierda |

## Reproducción

Usar la carpeta de las [tablas auxiliares](CONTROL_DERECHAS.md#reproducción) como primer argumento. La salida va a un directorio separado.

```sh
z=depuracion/zorro20261213
salida=$(mktemp -d)
python3 -B "$z/control_fibra_total.py" "$d" "$salida" --destinos 4096
cmp "$salida/cruce_fibra_total_20261216.jsonl" "$z/cruce_fibra_total_20261216.jsonl"
cmp "$salida/ejemplos_fibra_total_20261216.txt" "$z/ejemplos_fibra_total_20261216.txt"
```

La [evidencia](evidencia_fibra_total.txt) conserva la versión de Lean, las dependencias axiomáticas, el orden de compilación, los totales por escenario y las huellas SHA-256. Las mediciones finitas son externas a Lean.
