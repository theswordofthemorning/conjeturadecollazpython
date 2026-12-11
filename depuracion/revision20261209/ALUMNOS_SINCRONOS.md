# Vicuñas. Cuánto añade un alumno menor con el mismo reloj y peso

El inventario de referencia considera al mismo candidato m≥2. A tiempo 32 exige que siga sin descenso, sin el encuentro triangular de ninguno de los signos, sin las predecesoras directas de hasta nueve impares y sin encuentro con un menor que gaste hasta siete impares. Quedaban **273 730 833 988** clases módulo 84 537 841 287 168. Añadimos una pregunta: ¿hay algún a<m tal que, a tiempo k, los valores y los conteos de impares de a y m sean iguales? Ese alumno puede gastar más de siete impares. El ascenso y el descenso se cuentan en el atajo. [Inventario anterior](INVENTARIO_POR_CANDIDATO.md).

| k | Clases adicionales tachadas entre los supervivientes | De ellas, fuera de la rampa inicial de dos divisiones ya visible a k | Siguen sin certificado |
|---:|---:|---:|---:|
| 6 | 0 | 0 | 273 730 833 988 |
| 12 | 8 036 101 324 | 0 | 265 694 732 664 |
| 16 | 12 896 536 144 | 0 | 260 834 297 844 |
| 17 | 13 173 502 456 | 0 | 260 557 331 532 |
| 18 | **13 367 215 324** | **42 114 228** | **260 363 618 664** |
| 20 | 13 638 879 129 | 191 891 049 | 260 091 954 859 |

El 4,8833 % de los supervivientes del inventario recibe así un certificado hasta k=18. De esa ganancia, 13 325 101 096 clases ya presentan el patrón inicial de al menos cuatro impares y luego dos divisiones antes o en k. La [identidad de la segunda división](DESPUES_DE_LA_RAMPA.md) proporciona entonces un alumno menor. Las 42 114 228 restantes son la diferencia respecto de esa familia y del inventario indicado. Otras pruebas con más presupuesto podrían tacharlas también.

## Tres nuevas familias a k=18

Las tres tienen una sola división al terminar su rampa. Para cada resto r de la tabla, **todos** los m≡r mod 262 144 comparten la etiqueta a tiempo 18 con m−3, m−2 y m−1. El menor representante de esa etiqueta en todo ℕ es m−3. Para contar qué añade cada familia hay que imponer además la supervivencia del inventario anterior, que depende de más bits y del resto ternario.

| r | Impares iniciales | Un m que supera el inventario | Destino común del ejemplo | Clases adicionales a plazo 32 |
|---:|---:|---:|---:|---:|
| 190 207 | 8 | 714 495 | 1 448 489 | 14 038 076 |
| 236 031 | 9 | 4 954 623 | 10 044 443 | 14 038 076 |
| 183 295 | 10 | 4 115 455 | 8 343 209 | 14 038 076 |

Todos esos encuentros tienen doce impares. La [reducción a los triángulos](ALUMNO_MENOS_TRES.md) explica por qué los cuatro se reúnen. En cada fila sobreviven al inventario anterior exactamente **10 484** clases ternarias hasta el paso 18 y **1 339** extensiones binarias de los 14 bits restantes. Los doce impares ya presentes hacen que el residuo del sitio al paso 18 módulo 3⁷ sea independiente del resto ternario inicial. Después del paso 18, la pendiente de un alumno de hasta siete impares nunca empata con la del prefijo si los denominadores y numeradores se igualan en factores 2 y 3. Por los [bordes certificados](BORDES_ENCUENTROS.md), las comparaciones siguen siendo válidas en los representantes pequeños. Así se pueden multiplicar ambos conteos por separado.

## Cómo se audita

Una igualdad de valor y peso persiste bajo pasos comunes y da un encuentro en el mapa clásico en el reloj común k+Sₖ. El [cálculo por bloques](../exploracionriemann20261122/COMPRESION_POR_ESCALAS.md) da el menor compañero comparando sólo los últimos k bits. La [recurrencia del cruce](censar_alumnos_sincronos.py) conserva la palabra hasta k y aplica al mismo tiempo los filtros de las predecesoras. Al llegar a k clasifica el candidato según el mínimo de su etiqueta y prosigue hasta 32. El total con ambos grupos reunidos reproduce la cifra anterior. Para k=17 y k=18, los restos con al menos k−1 impares iniciales son los primeros de sus respectivas etiquetas. Así una rampa de dos divisiones aún sin determinar al cerrar la palabra no esconde ninguna de las tres familias registradas.

El [segundo cotejo](cotejar_tres_familias.py) recorre los alumnos por el árbol inverso en las tres filas y calcula las 2¹⁴ extensiones sin la recurrencia conjunta. El certificado de bordes proporciona el traslado de las comprobaciones a todas las clases. La tabla es un conteo entero finito. Lean comprueba las identidades de la rampa y de los triángulos; la enumeración del inventario es Python. [Evidencia de los dos conteos](evidencia_alumnos_sincronos.txt) · [Identidades en Lean](VicunasAlumnoTres.lean).
