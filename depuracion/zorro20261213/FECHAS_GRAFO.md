# Ratón, Leonas, Cigarras y Vicuñas · Cuándo basta el primer contacto

16 de diciembre de 2026 · [Población inicial](GRAFO_ANTERIORES.md) · [Índice mínimo en Lean](RaicesGrafo.lean) · [Cruces](cruce_fechas_grafo_20261216.jsonl) · [Evidencia](evidencia_fechas_grafo.txt)

**En 57 681 de 57 686 casos el primer contacto de y basta para resolver el paso de inducción en ese mismo plazo.** En los cinco restantes, una componente consta exactamente de un lado actual y los dos lados de una sola consulta anterior. En tres de esos casos el impedimento está en y y en dos está en x.

## Población y relojes

T divide por dos los positivos pares y lleva n impar a (3n+1)/2. Se continúa al pasar por 1. Para x=9k+2, y=81k+20 se usa el [grafo de prefijos](GRAFO_ANTERIORES.md#regla-y-orden-de-las-operaciones). P_H(a) contiene los sitios desde la fecha cero hasta H. La arista que une los dos extremos de cada índice anterior se admite como hipótesis de inducción. La arista del k actual se incorpora sólo después de la decisión.

Un voto por k en 2²⁰≤k<2²¹. De 1 048 576 índices quedan 108 514 pendientes en H=24. Entre ellos se fija una sola población de 107 524, los que a ese plazo ya tienen contacto desde x pero carecen de contacto desde y. Se conservan los mismos k en todas las filas y se registra el primer H del intervalo [24,34] en que se cumple cada condición.

* Para cada lado actual, su propio corte es la existencia en su prefijo de z>0 con 12(z+1)≤x.
* El contacto exige que el prefijo del lado actual intersecte algún prefijo de índice l<k. El contacto con corte opuesto exige además que el otro lado de ese mismo l cumpla el corte al plazo H. Puede bastar cualquiera de las coincidencias observadas hasta H.
* La reunión directa es una intersección de los dos prefijos actuales. El éxito del grafo es la conexión de esos dos lados o la existencia de un corte en ambas componentes.

Las ocho fechas se guardan por índice. El valor 24 incluye fechas anteriores y 35 significa más de 34. El éxito del grafo certifica una implicación bajo las reuniones de índices menores. El plazo acota la longitud de cada prefijo usado. No se fija un máximo de aristas en una cadena.

## Qué ocurre al pasar de 24 a 34

| Primer suceso observado | Índices |
|---|---:|
| Contacto de y y éxito del grafo en la misma fecha | 57 681 |
| Contacto de y antes del éxito | 5 |
| Éxito antes del contacto de y | 9 |
| Ninguno de los dos hasta 34 | 49 829 |

El denominador 57 686 de la primera afirmación incluye las dos primeras filas. De los 57 681 simultáneos, 50 689 ya tienen un contacto de y con corte opuesto en esa fecha. En 40 298 de ellos también se conoce el corte del propio x. Aquí basta una sola reunión anterior, como en [k=1048579](PLAZO_TREINTA_CUATRO.md). Una coincidencia de fechas por sí sola no establece que la nueva arista sea indispensable.

En toda la franja quedan 50 257 pendientes en H=34. La diferencia con los 49 829 de la última fila incluye los dos casos con contacto anterior al éxito que siguen sin resolver y los pendientes fuera de la población elegida. Los [cruces acumulados](cruce_fechas_grafo_20261216.jsonl) permiten recuperar la cuenta en cada H. En H=27 coinciden los dos totales marginales en 24 888 pero la intersección es 24 884.

## El índice mínimo de una componente

Sean k,H naturales, a uno de los dos lados de k. Si a tiene contacto y su componente carece de corte, **existe l<k con k≤12l+3** tal que los dos prefijos de l están en la componente, carecen de contacto con cualquier índice menor que l y todos sus sitios superan el corte de x.

En efecto, tomar el mínimo l del que algún extremo pertenece a la componente de a. Un contacto garantiza l<k. La arista de l coloca allí sus dos extremos y los pasos de T incorporan sus dos prefijos. Cualquier contacto con un índice menor contradice la elección. En particular 12(9l+3)>9k+2, de donde k≤12l+3. [Lean](RaicesGrafo.lean) verifica el resultado para todo k,H. Los dos extremos de l podrían reunirse directamente entre sí. No se afirma que l sea un pendiente.

En consecuencia, si un índice tiene contacto en los dos lados y sigue pendiente, existe uno de estos índices mínimos. Para excluir simultáneamente esos fallos en un intervalo basta descartar los pares sin contacto anterior en el rango permitido cuyas dos trayectorias superan el corte. La implicación inversa exigiría además que la componente corresponda a un lado de k y se mantenga separada del otro.

## Los cinco casos

La tabla usa el primer H de contacto de y. En la componente pequeña hay tres prefijos, el del lado indicado y ambos del índice l. El lado actual toca al primer extremo de l en los cinco casos. La componente opuesta contiene el valor 1.

| k | H | Lado sin corte | l | Mínimo de la componente | Primera decisión |
|---|---:|---|---:|---:|---:|
| 1221447 | 26 | y | 978261 | 6603263 | 29 |
| 1505305 | 26 | y | 1270101 | 11430911 | >34 |
| 1583331 | 25 | x | 593749 | 5343743 | 26 |
| 1629095 | 25 | x | 1374549 | 8247295 | >34 |
| 1913667 | 27 | y | 1724245 | 15518207 | 30 |

Se comprobaron los tres prefijos de cada componente por separado. Para todos sus sitios se enumeraron las preimágenes hasta H y se descartó cualquier contacto con otro extremo de índice menor que k. También se comprobó la separación del otro prefijo actual y la ausencia de corte en los tres. La [certificación posterior](CINCO_CONTACTOS.md) determina los cinco plazos mínimos del grafo. Los dos que exceden este cruce son 39 y 36. El recuento no da una ley para otras franjas.

## Controles y reproducción

[El primer algoritmo](fechas_grafo.cpp) procesa k en orden y conserva una estructura de componentes por plazo. Para cada valor conserva el representante de menor fecha. Si el sitio de fecha i ya fue visitado en fecha j≤i por un extremo anterior, ese mismo prefijo cubre la cola de todos los plazos considerados. Se pueden omitir las uniones siguientes de ese lado con el grafo anterior. El cálculo del corte opuesto conserva todas las fechas.

[El otro algoritmo](fechas_ordenadas.cpp) ordena las apariciones por sitio y extremo. Para cada H reconstruye las aristas con las apariciones de fecha permitida. Las intersecciones entre extremos de un mismo índice se contabilizan por separado de los contactos anteriores. Las dos salidas coinciden byte por byte en h=12,16,20. La [verificación por preimágenes](control_fechas_grafo.py) conserva las huellas de las tablas, los cruces y los cinco controles locales. Los datos numéricos se obtuvieron por ejecución independiente de la prueba del índice mínimo.

Desde esta carpeta con D un directorio temporal, [GrafoAnteriores](PLAZO_OCHO.md#reproducción) disponible en LEAN_PATH y memoria para ordenar 146 800 640 apariciones, ejecutar

    lean --version
    lean RaicesGrafo.lean
    g++ -std=c++17 -O3 -Wall -Wextra -pedantic fechas_grafo.cpp -o "$D/medir"
    g++ -std=c++17 -O3 -Wall -Wextra -pedantic fechas_ordenadas.cpp -o "$D/ordenar"
    for h in 12 16
    do
        "$D/medir" "$h" "$h" "$((h+10))" "$D/h$h.txt"
        "$D/ordenar" "$h" "$h" "$((h+10))" "$D/t$h.txt"
        python3 -B control_fechas_grafo.py --altura "$h" --desde "$h" --hasta "$((h+10))" --primero "$D/h$h.txt" --segundo "$D/t$h.txt"
    done
    "$D/medir" 20 24 34 "$D/h20.txt" 1221447 1505305 1583331 1629095 1913667 > "$D/componentes.txt"
    "$D/ordenar" 20 24 34 "$D/t20.txt"
    python3 -B control_fechas_grafo.py --altura 20 --desde 24 --hasta 34 --primero "$D/h20.txt" --segundo "$D/t20.txt" --muestras "$D/componentes.txt" --salida cruce_fechas_grafo_20261216.jsonl

Al final de la evidencia se reproduce la salida de componentes. Las nueve columnas son k, H, índice mínimo, número de prefijos y mínimo de sitio para x, los tres últimos datos para y y una marca de coincidencia de componentes antes de insertar la arista del par. En los cinco casos a la fecha de prueba los dos prefijos actuales son disjuntos.
