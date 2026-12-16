# Ratón, Leonas, Cigarras y Vicuñas · Encadenar las reuniones anteriores

16 de diciembre de 2026 · [Regla en Lean](GrafoAnteriores.lean) · [Axiomas](evidencia_entradas.txt) · [Recuento](evidencia_grafo.txt)

**Con h=20 y H=6h/5=24 pasos por extremo se certifica el paso de inducción para 940 062 de 1 048 576 índices.** De los 108 514 pendientes, en 107 524 solamente el lado de y carece de contacto con cualquier consulta anterior.

## Regla y orden de las operaciones

Para positivos, T divide por dos los pares y lleva n impar a (3n+1)/2, continuando después de 1. Para k natural sean x=9k+2 e y=81k+20. Bien(k) significa que x e y tienen algún iterado común con relojes independientes. Antes(x) supone Bien(l) para todo 0≤l<k. La unidad de recuento es k en 2ʰ≤k<2^(h+1), una vez por índice.

Para cada extremo a de un par de índice l≤k formar el conjunto P_H(a) de sitios Tⁱ(a) con 0≤i≤H. Se identifican todas las apariciones de un mismo entero. Cada conjunto está conectado por sus pasos de T. Se permite unir los dos extremos de cada l **estrictamente anterior a k**. Se decide el paso cuando se cumple alguna de estas condiciones.

1. Los dos extremos actuales están en una misma componente.
2. Cada componente actual contiene algún z>0 con 12(z+1)≤x.

Bajo Antes(x), la relación de tener un iterado común vale a lo largo de cada arista. Por simetría y transitividad vale en toda la componente. Esto prueba el primer criterio. En el segundo se aplica la [base de 87 hojas](FALLO_MENOR.md) a los dos z y se transfiere la llegada a 1 por las aristas. Los teoremas junta, bajo y paso formalizan esta regla.

Se añaden los dos prefijos actuales antes de medir componentes y cortes. Si ya están unidos comparten el mismo mínimo. Sólo tras la decisión se añade la arista Bien(k) para las pruebas de índices mayores. Esto incluye los índices que quedaron pendientes, pues el enunciado evaluado en cada fila es Antes(x) → Bien(k). Para concluir por inducción se necesitarían todos los pasos, incluidos los que faltan. La longitud H es local a cada extremo. Un camino puede recorrer más de H aristas en total.

## Cuánto se añade

Primero se mantuvieron fijas las [reglas anteriores](TRIANGULO.md), incluidas las consultas cortas y la exclusión por valoración. Se añadieron la [entrada por 8](PLAZO_OCHO.md) y la [entrada por 80](ENTRADA_OCHENTA.md) cuando y alcanza el corte hasta H. A continuación se buscaron llegadas de un extremo anterior exactamente a x o y en ≤H, con el otro extremo anterior bajo el corte en ≤H. Cada lado actual puede usar su propio corte o una consulta distinta. Al primero también le sirven las plantillas. Por último se permitió enlazar prefijos enteros por el grafo. Se descontaron todos los solapes entre etapas.

| Etapa | Nuevos con H=20 | Nuevos con H=24 |
|---|---:|---:|
| Reglas anteriores | 309 072 | 384 735 |
| Plantillas con corte de y | 195 | 196 |
| Entrada directa a x con y bajo | 33 722 | 36 544 |
| Entrada directa a y con x ya atendido | 54 175 | 57 456 |
| Entradas directas necesarias en ambos | 10 510 | 9 112 |
| Ampliación por el grafo | 483 625 | 452 019 |
| Total cubierto | 891 299 | 940 062 |
| Pendientes | 157 277 | 108 514 |

En estas dos mediciones todos los índices cubiertos están ya en la primera condición del grafo. El segundo criterio cubre respectivamente 891 256 y 940 049, todos comunes al primero. No se presupone esta inclusión en otros bloques. En H=20 los 195 casos de las plantillas se deben a la de 8.

El primer caso nuevo del grafo para H=20 es k=1048582. El lado x=9437240 llega a 746501 en diez pasos. Desde y=84935162 se llega en once a 30233270, segundo extremo de l=373250. Su primer extremo 3359252 llega a 629860 en cuatro. Los dos cortes permiten completar el paso. Esta consulta se alcanza después de avanzar desde y.

## Qué queda sin contacto

Un lado tiene contacto cuando su propio prefijo intersecta algún prefijo de l<k. La siguiente partición corresponde sólo a pendientes y a h=20.

| H | Falta sólo en x | Falta sólo en y | Falta en ambos | Ambos con contacto, separados | Total |
|---|---:|---:|---:|---:|---:|
| 20 | 777 | 155 702 | 527 | 271 | 157 277 |
| 24 | 632 | 107 524 | 238 | 120 | 108 514 |
| 25 | 598 | 99 917 | 195 | 101 | 100 811 |
| 30 | 432 | 66 583 | 69 | 36 | 67 120 |

En H=24 el primer pendiente es k=1048579. Desde x=9437213 hay corte al paso 12 en 559874. Desde y=84934919 no hay corte ni contacto previo. Se comprobaron por separado todas las preimágenes hasta 24 de sus 25 sitios. El [testigo de veinte pasos](ENTRADA_OCHENTA.md#el-testigo) tiene en H=20 una única coincidencia de x con un extremo anterior y ninguna de y.

La primera tarea pendiente es caracterizar las palabras de y que evitan todo contacto con una consulta anterior. Sobre esa población ampliar el número de consultas encadenables a igual plazo es inútil mientras falte la primera. La tabla mide un bloque finito. No proporciona un exponente asintótico ni prueba la [condición suficiente](UMBRAL_CONOS.md) para las reuniones físicas.

## Controles

[El censo directo](censo_entradas.py) levanta los residuos l módulo 2ʲ por su peso y usa las pendientes 9·3^w y 81·3^w. Si la pendiente no es divisible por el módulo de destino, sólo cabe el paso del extremo menor a y con menos de dos impares. En ese caso Tʲ(9l+2)≤3(9l+2+2ʲ)/2ʲ<81k+20 para l<k. [El primer grafo](grafo_anteriores.cpp) registra los sitios en orden creciente de k, con los mínimos de los extremos opuestos y un representante por sitio. [El segundo](componentes_ordenadas.cpp) ordena todas las apariciones por sitio e identificador de extremo. Activa cada coincidencia al incorporarse el último de los dos prefijos. Para un mismo sitio basta enlazar los consecutivos en ese orden.

[El cotejo](control_grafo.py) compara las entradas directas a tiempo h y las cuentas de los dos grafos en ocho parejas de parámetros, incluidos cortes y solapes. Reconstruye tres testigos por preimágenes. Se conservan los [resultados](evidencia_grafo.txt). En el primer grafo el valor 4294967295 marca la ausencia de un primer índice en una categoría. Lean cubre la validez de las implicaciones y los recuentos se obtuvieron por ejecución. Para reproducir en esta carpeta con D un directorio temporal existente y suficiente memoria para ordenar hasta 130 023 424 apariciones, ejecutar

    python3 -B censo_entradas.py --alturas 4 8 12 16 20 --tope 20 > "$D/censo.txt"
    g++ -std=c++17 -O3 -Wall -Wextra -pedantic grafo_anteriores.cpp -o "$D/grafo"
    g++ -std=c++17 -O3 -Wall -Wextra -pedantic componentes_ordenadas.cpp -o "$D/orden"
    "$D/grafo" 4 4 8 8 12 12 16 16 20 20 20 24 20 25 20 30 > "$D/grafo.txt"
    "$D/orden" 4 4 8 8 12 12 16 16 20 20 20 24 20 25 20 30 > "$D/orden.txt"
    python3 -B control_grafo.py --censo "$D/censo.txt" --grafo "$D/grafo.txt" --orden "$D/orden.txt"
