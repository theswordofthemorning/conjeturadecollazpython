# Ratón, Leonas, Cigarras y Vicuñas · Censo de enlaces internos

16 de diciembre de 2026 · C86, B77 y A76 · [Cadenas](CADENAS_Y.md) · [Cruce](cruce_derechas_20261216.jsonl) · [Ejemplos](ejemplos_derechas_20261216.txt) · [Evidencia](evidencia_derechas.txt)

## Población y plazos

Para T positivo (a/2 al par, (3a+1)/2 al impar, incluso tras 1), se toma la [red](RED_HUELLAS.md) con xₖ=9k+2 e yₖ=81k+20 para 0≤k<L=2ʰ⁺¹. A cada altura h de 13 a 21 se reconstruye la red dos veces, hasta H=⌊6h/5⌋ y hasta H+5. En cada plazo se consideran las componentes cuyo menor código elegido w está en [L,2L). Se cuentan todos los apoyos yₘ con m<⌊w/2⌋, incluso cuando varios pertenecen a la misma componente.

Los dos motores de la red dieron tablas idénticas, con 310 399 filas acumuladas por motor. Cada fila contiene un código de lado, w, el mínimo sin selección y el número de lados de la componente. [El control](control_derechas.py) reconstruye el conjunto de apoyos y los [enlaces internos](INTERNOS_Y.md) por dos vías, iterando T desde cada apoyo e invirtiendo en cada destino.

| h | Plazo | Pendientes | Con pérdida | Apoyos | Sin antecedente y | Enlaces internos | Aislados | Caminos de 1 enlace | De 2 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 20 | 24 | 33 336 | 2753 | 3326 | 1648 | 76 | 3176 | 72 | 2 |
| 20 | 29 | 23 578 | 1892 | 2302 | 1168 | 41 | 2222 | 37 | 2 |
| 21 | 25 | 62 522 | 5158 | 6144 | 3120 | 127 | 5892 | 123 | 2 |
| 21 | 30 | 44 013 | 3646 | 4329 | 2233 | 78 | 4174 | 76 | 1 |

En h=21 a plazo 25 los 3024 apoyos con antecedente y se reparten en 127 con antecedente interno, 599 cuyo antecedente es el propio pendiente, 136 con otro antecedente admitido y 2162 con antecedente fuera de rango. De los 127 enlaces, 16 aumentan el índice. Hay 723 componentes con varios caminos desconectados en el grafo de apoyos. Una de ellas puede seguir conectada por muchos otros caminos en la red completa.

## Caminos observados

No se detectó ciclo ni camino de más de dos enlaces en los 18 escenarios. La primera cadena de dos enlaces aparece a h=18. Los [diez registros](ejemplos_derechas_20261216.txt) incluyen repeticiones al ampliar el plazo. Por ejemplo en h=20, a ambos plazos, w=3356730 contiene 1491880→472040→672104. La primera fecha de regreso es 8 y la segunda 9, ambas relativas al origen de cada enlace. La segunda arista sube. En h=21 el camino 2389544→2268200→2153018 se registra a 25 y desaparece de ese censo a 30. No se infiere una cota universal.

Cada serie registra el total, dos condiciones y su intersección. Se vuelve a seleccionar la población al ampliar el plazo.

| Serie | Unidad | Fórmula | Copa |
|---|---|---|---|
| componente_apoyos | pendiente | hay pérdida | hay al menos dos apoyos |
| apoyo_antecedente | apoyo | tiene antecedente y | es el apoyo mínimo |
| arco_interno | enlace interno | c=1 | aumenta el índice |
| minimo_interno | pendiente con pérdida | el mínimo recibe enlace | el mínimo emite enlace |
| fragmentos_apoyo | pendiente con pérdida | hay varios caminos | hay algún enlace |
| cadena_apoyo | apoyo | recibe enlace | emite enlace |

El [control de recortes](CONTROL_GIRO_Y.md) vuelve a usar estas tablas para comprobar el efecto de retirar un lado o cortar un enlace.

## Reproducción

Desde la raíz del laboratorio, con salida temporal, se reconstruyen las dos tablas completas de cada plazo. Requiere Python 3, g++ y espacio para los resultados. Los dos programas C++ reutilizan por separado los motores de [sumideros](CONTROL_SUMIDEROS.md).

```sh
z=depuracion/zorro20261213
d=$(mktemp -d)
sh "$z/medir_lados_pendientes.sh" "$d" 13 21 0
sh "$z/medir_lados_pendientes.sh" "$d" 13 21 5
python3 -B "$z/control_derechas.py" "$d" "$d"
cmp "$z/cruce_derechas_20261216.jsonl" "$d/cruce_derechas_20261216.jsonl"
cmp "$z/ejemplos_derechas_20261216.txt" "$d/ejemplos_derechas_20261216.txt"
```

El control independiente de la red compara la lista completa de antecedentes de los primeros 32 768 destinos con las [seis ecuaciones](ANTECEDENTES_Y.md). Se obtienen 20 023, 10 924 y 1821 destinos con cero, uno y dos antecedentes derechos. También recorre los primeros 65 536 orígenes y siete períodos ternarios, comprueba tres representantes de cada par de tipos y la construcción aritmética de 128 enlaces.

Con las dependencias del [regreso total](REGRESO_TOTAL.md) y del [orden](ORDEN_REGRESO.md) compiladas y accesibles en LEAN_PATH, añadir primero un directorio temporal de salida a esa variable. Desde la carpeta de esta ficha, compilar en el orden de la [evidencia](evidencia_derechas.txt), de AntecedentesY a ContarArcosY. Se registran la versión de Lean, 29 consultas de axiomas, los SHA-256 de las tablas comparadas y los de las fuentes y resultados. La [prueba de composición](CADENAS_Y.md#composición-sin-selección) y las [densidades por destino](SEIS_CLASES_Y.md#un-voto-por-destino) son escritas.
