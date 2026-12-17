# Ratón, Leonas, Cigarras y Vicuñas · Descensos al duplicar el límite

17 de diciembre de 2026 · C150, B141 y A140 · [Pruebas](CAMBIO_ALTURA.md) · [Cruces de altura](cruce_cambio_altura_20261217.jsonl) · [Cruces de puentes](cruce_puentes_altura_20261217.jsonl) · [Distancias](cadenas_altura_20261217.jsonl) · [Evidencia](evidencia_cambio_altura.txt)

## Una población fija por altura

Se itera T sobre positivos, a/2 para pares y (3a+1)/2 para impares, prolongado tras 1. Se parte de la [inducción por elegidos](INDUCCION_IMPARES.md), con lados xₖ=9k+2 e yₖ=81k+20 para 0≤k<L=2^(h+1) y sus hojas de fechas 0…H, H=⌊6h/5⌋. Se sigue **una vez** cada componente cuyo mínimo elegido w pertenece a [L,2L). Estas franjas de códigos son disjuntas entre alturas. Un éxito exige conectar w con un elegido u<w de la red original. Los lados que incorporamos tienen código ≥2L o son duplicados de un valor antiguo. No se vuelve a seleccionar la población al ampliar.

| h | H | Inicio | E | V | R | M | F | K | Ambos |
|---|---|---|---|---|---|---|---|---|---|
| 13 | 15 | 528 | 70 | 153 | 170 | 237 | 187 | 61 | 266 |
| 14 | 16 | 959 | 124 | 276 | 313 | 427 | 346 | 157 | 530 |
| 15 | 18 | 1719 | 177 | 494 | 554 | 754 | 551 | 123 | 835 |
| 16 | 19 | 3137 | 346 | 935 | 1067 | 1421 | 996 | 235 | 1571 |
| 17 | 20 | 5760 | 641 | 1719 | 1920 | 2587 | 1823 | 442 | 2824 |
| 18 | 21 | 10573 | 1105 | 3148 | 3506 | 4699 | 3320 | 757 | 5143 |
| Total | | 22676 | 2463 | 6725 | 7530 | 10125 | 7223 | 1775 | 11169 |

Todas las columnas salvo Inicio cuentan descensos, con estas reglas.

- E agrega los primeros destinos exteriores de **todos** los lados antiguos admitidos en la altura siguiente. Se exige al destino un índice <2L en al menos una de sus dos representaciones posibles. La fecha del primer regreso puede exceder H.
- V comprende E y los lados nuevos de índice <2L visitados a fechas 1…H desde cualquier lado antiguo, incluso si se atravesaron valores no admitidos.
- R repite desde los agregados la operación de visitas de fechas 1…H hasta estabilizar. Tras la primera tanda se usa sólo esa ventana.
- M incorpora todos los lados de índice <2L. E, V, R y M mantienen H.
- F agrega todos los primeros destinos exteriores sin tope de índice con el mismo H.
- K mantiene los índices antiguos y usa el plazo ⌊6(h+1)/5⌋. Ambos cambia a la vez el límite a 2L y el plazo a K.

Entre K y M hay 1247 éxitos comunes. La unión da 10653. Otros 516 se obtienen sólo combinando los dos cambios. Quedan 11507 pendientes en Ambos. En el corte original 19242 componentes tienen una salida única, de las cuales 8511 descienden con M. La unicidad por sí sola no garantiza el descenso en la altura siguiente.

## Separar las visitas de la componente y las de otras ramas

Al permitir sólo las salidas E de la componente en estudio se obtienen 2433 descensos. Con sus propias visitas V se obtienen 6627. Los 30 y 98 éxitos adicionales respectivamente exigen la intervención de otras componentes antiguas. Se usa [el criterio de un solo lado](CAMBIO_ALTURA.md#un-solo-lado-o-una-cadena).

F y M comparten 4835 éxitos. De los 10125 de M, hay 1855 en que **fallan por separado F y R**. Llamamos restantes a estos 1855, sin afirmar que falle su combinación. Para conseguir cada uno de esos descensos M debe utilizar algún primer destino nuevo, por [el corte](DestinoNuevo.lean). En los 1855 hay 1243 con un puente de un solo lado nuevo y 612 que requieren dos o más. Un puente de un solo lado significa que su prefijo toca a la vez la componente de w y una componente antigua con mínimo elegido menor.

- 632 admiten un puente izquierdo y 940 uno derecho, con 329 en ambos. Se toma el código menor de cada mismo valor.
- En 1158 hay un puente que ya toca a w con una hoja de fecha cero. En 765 existe un puente de ese tipo visitado desde algún lado antiguo de la componente a fecha H<d≤2H. Los demás no se clasifican por visitas posteriores a 2H.
- En h=13, w=18775, el lado nuevo de código 50749 es visitado por el origen en fecha 16. Ya comparten la hoja 385371 a fechas 13 y 0. Desde el lado nuevo se obtiene 11431 en fecha 9 mediante bajadas y esta hoja pertenece a la componente de 0. En cambio w=18935 necesita dos lados nuevos, 34121 y 36437, que comparten la hoja 1400743, ausente de la red inicial.

Sobre los 22676 iniciales, 9073 admiten un solo puente, 8849 uno con contacto inicial y 8176 uno visitado en las primeras 2H fechas desde la componente. Los cruces por componente pueden tener testigos distintos. Un puente con contacto inicial no exige que el valor se visite físicamente.

## Mínimo de lados nuevos

| Población con descenso en M | Uno | Dos | Tres | Cuatro |
|---|---|---|---|---|
| 10125 descensos | 9073 | 983 | 63 | 6 |
| 1855 restantes | 1243 | 558 | 48 | 6 |

En h=13 el mínimo 20399 necesita cuatro. Se puede salir por 62031, cruzar la hoja 335343 a 49681, pasar por la componente antigua de 31439, tomar 50359 y cruzar la hoja 86139 a 57426. Este último toca la componente de 0. La longitud mínima se comprueba en la red entera. Las cifras no acotan otras alturas.

## Cómo contrastar las tablas

[Dos construcciones](cambio_altura.cpp) comprueban los mínimos de todos los códigos antiguos en las ocho redes. La primera usa los sumideros de terminales y prolonga los prefijos desde los orígenes. La segunda recorre nodos de bajada con uniones de componentes y agrega los valores visitados por una cola. En F usa el identificador del antiguo que alcanza el primer destino, con el que ya comparte una hoja. Los cálculos de T emplean enteros sin signo de 64 bits con control de desbordamiento. Para un antiguo sin elegido se reserva el centinela 2L. Los [ejemplos](ejemplos_cambio_altura_20261217.txt) dan mínimos en orden E, F, M, K, Ambos, V, R.

[El primer control](control_cambio_altura.py) coteja la población y las salidas únicas con el [censo anterior](CONTROL_FIBRA_TOTAL.md). Calcula las visitas propias con enteros Python y contrasta las uniones de prefijos. [El segundo](control_puentes_altura.py) enumera por separado los lados nuevos y sus hojas. Si F falla, comprueba por la inversa completa que el primer destino de cada puente carece de antecedente antiguo. En los [ejemplos de puentes](ejemplos_puentes_altura_20261217.txt) figuran el mínimo tocado, el contacto inicial con w y la primera fecha positiva hasta 2H, con None si no aparece.

[Las distancias](cadenas_altura.py) cuentan lados nuevos atravesados, con coste cero para la parte antigua. El programa separa las componentes sin elegido, contrae los grupos antiguos y calcula mínimos por anchura. En paralelo matemático se propaga el mínimo alcanzable por rondas simultáneas. En cada ronda un prefijo transmite el menor valor que contenía al inicio de la ronda. Se cotejan los descensos por ronda y la existencia final de descenso con M. En el [archivo](cadenas_altura_20261217.jsonl), 0 denota ausencia de descenso. Cada terna de ejemplo contiene la pieza de entrada, el código nuevo y la pieza de salida. Las piezas con elegido llevan su mínimo, las hojas s nuevas llevan −2s y los grupos antiguos sin elegido llevan −2s−1 para una hoja representante.

## Reproducción

Desde esta carpeta, con un directorio temporal vacío y absoluto como d, ejecutar

    sh medir_cambio_altura.sh "$d" 13 18
    python3 -B control_cambio_altura.py "$d" "$d" --desde 13 --hasta 18
    python3 -B control_puentes_altura.py "$d" "$d" --desde 13 --hasta 18
    python3 -B cadenas_altura.py "$d" "$d/cadenas_altura_20261217.jsonl" --desde 13 --hasta 18

Comparar los dos cruces, ambos archivos de ejemplos y el de distancias. El [script](medir_cambio_altura.sh) extrae por separado los encabezados de los dos programas históricos. Los SHA-256 de las tablas auxiliares se conservan en la [evidencia](evidencia_cambio_altura.txt).

Para Lean preparar las cuatro tablas generadas de [Fallo menor](FALLO_MENOR.md#reproducción). Con el directorio de salida en LEAN_PATH, compilar en el orden de la tercera línea de la evidencia, cada fichero desde su carpeta (Ratón, Zorro o la de las tablas). Añadir CambioAltura, DestinoNuevo, PuenteAltura y VisitaPosterior con `lean -j2 -o "$LEAN_PATH/$f.olean" "$f.lean"`. Las cifras se obtienen externamente. Lean comprueba las implicaciones y la progresión.
