# Ratón, Leonas, Cigarras y Vicuñas · Qué cambia al borrar un apoyo

16 de diciembre de 2026 · C92, B83 y A82 · [Red comprimida](RED_GIRO_Y.md) · [Criterio local](CORTE_LOCAL_Y.md) · [Cruces](cruce_giro_y_20261216.jsonl) · [Casos](ejemplos_giro_y_20261216.txt) · [Evidencia](evidencia_giro_y.txt)

## Dos operaciones diferentes

Se reutilizan las [tablas de los dos motores](CONTROL_DERECHAS.md#población-y-plazos) para h de 13 a 21, L=2ʰ⁺¹ y los plazos H=⌊6h/5⌋ y H+5. Cada escenario selecciona de nuevo las componentes cuyo menor código elegido w está en [L,2L). Se usa T positivo incluso tras 1. Sólo se analizan aquí las componentes que contienen algún [giro](GIRO_Y.md). Pueden repetirse códigos a plazos distintos.

En la red original se borra un único código derecho 2n+1 y se recalculan por intersecciones directas las componentes de los demás lados. En la comprimida se suprime en cambio su enlace s con una hoja inicial de yₘ y su incidencia colgante. Las demás sustituciones permanecen. Se reconstruyen los grupos por unión de vértices. En ambas se pregunta si aparecen dos mínimos elegidos donde antes había uno.

| h | Plazo | Giros | l admitido | Enlaces | Ambos índices fuera¹ | Cortes entre lados originales | Entre elegidos originales | Entre elegidos comprimidos |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 19 | 22 | 418 | 88 | 248 | 82 | 5 | 2 | 2 |
| 19 | 27 | 293 | 58 | 173 | 62 | 1 | 1 | 1 |
| 20 | 24 | 686 | 142 | 399 | 145 | 8 | 4 | 4 |
| 20 | 29 | 461 | 97 | 270 | 94 | 2 | 1 | 1 |
| 21 | 25 | 1283 | 254 | 755 | 274 | 19 | 11 | 12 |
| 21 | 30 | 867 | 176 | 506 | 185 | 8 | 5 | 5 |
| 18 escenarios | — | 4823 | 992 | 2825 | 1006 | 52 | 29 | 30 |

¹ Se cuentan los casos l≥L y m≥L. Ningún caso de l exterior tuvo H<E+3. En total se reconstruyeron 15 037 lados de 4666 componentes. Los 817 giros con E>5 se mantienen en el análisis. De los 476 enlaces entre apoyos perdidos, 170 tienen l admitido y 306 requieren la tercera regla. Se verificó el recorte conjunto de los [diez intermedios observados](CONTROL_DERECHAS.md#caminos-observados).

## Dos etiquetas frente a un recorrido

Entre las 2825 aplicaciones de la tercera regla, 2005 hojas s eran privadas y 820 compartidas. En 768 de las compartidas otro lado reunía s y una hoja del destino. En 609 de ellas bastaba la [visita temporal](RED_GIRO_Y.md#una-visita-que-permite-el-recorte). Las 52 restantes coincidieron exactamente con los borrados que separaron lados en la red original. Para cada caso se comprobaron todas las elecciones de t∈S(54m+13) y se iteró T desde s hasta 1 con enteros. El máximo observado fue de 365 pasos. Las 29 separaciones entre elegidos incluyen tres apariciones de enlaces internos, dos de ellas del mismo apoyo a plazos distintos. Estos son conteos finitos, sin extrapolación.

## Ejemplos de cuatro lados

- En h=19, H=22, w=1364695, el apoyo de índice 504872 regresa al de índice 479234. Su hoja 6815775 es el único contacto con el elegido 1494231. Al borrar el primer apoyo quedan los dos mínimos 1364695 y 1494231.
- En h=21, H=25, w=5997935, la cadena 3602824→2279912→3246203 permite prescindir del lado intermedio en la red original. La primera fecha es 7 y el contacto siguiente está garantizado tras otros 6 pasos. El primero sigue uniendo las dos partes. En la red ya comprimida su información se redujo a un enlace hasta la hoja del intermedio. Cortar entonces el segundo enlace separa los elegidos 5997935 y 6492407. Es la única discrepancia de los 2825 ensayos individuales.

El [archivo de casos](ejemplos_giro_y_20261216.txt) incluye las etiquetas completas de esos dos ejemplos y los 30 cortes de la red comprimida. En sus filas «destino» es la menor hoja de yₘ que se usó para el enlace, no necesariamente la menor de 54m+13.

## Unidades de las series

| Serie | Un voto por | Fórmula | Copa |
|---|---|---|---|
| giro_admision | giro | l<L | m<L |
| giro_exponente | giro | E>5 | c=1 |
| giro_minimo | giro | n<⌊w/2⌋ | m<⌊w/2⌋ |
| giro_compartido | enlace añadido | s compartida | ambos índices inferiores al de w |
| giro_visita | enlace añadido | otro lado reúne s y una etiqueta del destino | hay visita a tiempo |
| giro_lados | enlace añadido | se separan lados originales | se separan elegidos originales |
| giro_corte | enlace añadido | se separan elegidos en la comprimida | se separan elegidos en la original |
| giro_componente | componente con giros | se añade algún enlace | quitar todos crea otro mínimo elegido |

## Reproducción

Preparar un directorio temporal absoluto d con los dos juegos de tablas como en el [censo anterior](CONTROL_DERECHAS.md#reproducción). Desde la raíz del repositorio ejecutar con esa misma variable.

```sh
z=depuracion/zorro20261213
python3 -B "$z/control_giro_y.py" "$d" "$d"
cmp "$z/cruce_giro_y_20261216.jsonl" "$d/cruce_giro_y_20261216.jsonl"
cmp "$z/ejemplos_giro_y_20261216.txt" "$d/ejemplos_giro_y_20261216.txt"
```

[El programa](control_giro_y.py) coteja también los 4096 índices 8 módulo 16 menores que 65 536, 14 casos de frontera hasta E=40 y los 144 pares por búsqueda y por T. Para Lean, con los módulos anteriores ya compilados en LEAN_PATH, compilar los doce nuevos en el orden de [la evidencia](evidencia_giro_y.txt), desde GiroY hasta CorteLocalY. Se conservan 40 consultas de axiomas, hashes de las tablas y resultados y los controles de altura.
