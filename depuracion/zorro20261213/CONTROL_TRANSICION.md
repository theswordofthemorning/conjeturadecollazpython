# Ratón, Leonas, Cigarras y Vicuñas · Qué cambia al activar flechas

16 de diciembre de 2026 · C108, B99 y A98 · [Coste](COSTE_ENCUENTRO.md) · [Seguimiento anterior](CONTROL_PERSISTENCIA.md) · [Resultados](distancias_20261216.txt) · [Cruces](cruce_transicion_20261216.jsonl) · [Evidencia](evidencia_transicion.txt)

## Qué explica el 98,99 %

Sobre T positivo con paso par x/2 e impar (3x+1)/2 prolongado tras 1, tomar ambos lados xₖ=9k+2 e yₖ=81k+20, k<L=2^(h+1) y fechas 0…H con H=⌊6h/5⌋. Un voto por componente inicial cuyo mínimo elegido w está en [L,2L). Las franjas iniciales son disjuntas. Se conserva w al ampliar y se cuentan sólo las flechas activadas en esa ampliación.

| Ampliación | Votos | Conservan w | Menor de la misma franja | Inferior positivo | Con 1 |
|---|---:|---:|---:|---:|---:|
| Cinco fechas, h=13…21 | 138 194 | 96 765 | 418 | 566 | 40 445 |
| Altura siguiente, h=13…20 | 75 672 | 38 043 | 256 | 383 | 36 990 |

Con cinco fechas más, 41 011 de 41 429 descensos bajan de franja. La componente de 1 reúne 40 445. Entre los **984 descensos que dejan un mínimo positivo**, sólo 566 bajan de franja, el 57,52 %. Es una frecuencia condicionada a los descensos positivos observados.

## Costes mínimos

Se busca por separado un elegido menor que w y uno menor que L. Ambos ya estaban admitidos. La componente final puede contener varios destinos. El coste mínimo en cada columna elige el más cercano que satisface la condición. Se permiten intermediarios sin elegido y terminales recién aparecidos.

| Flechas nuevas | Menor que w, cinco fechas | Menor que L, cinco fechas |
|---:|---:|---:|
| 1 | 37 809 | 37 326 |
| 2 | 3 469 | 3 523 |
| 3 | 148 | 159 |
| 4 | 3 | 3 |
| Total | 41 429 | 41 011 |

Una sola flecha basta en el 91,01 % de las bajadas de franja. Al pasar a la altura siguiente basta en 23 409 de 37 373, el 62,64 %. El máximo observado en este segundo ensayo es 13 hasta un elegido menor y 16 hasta una franja inferior.

## La dirección importa

Al añadir cinco fechas, 96 204 sumideros iniciales adquieren salida. En 54 937 casos w sigue siendo el mínimo. Entre los 41 990 que conservan el bloqueo, 162 descienden de todos modos, 68 a una franja inferior positiva y 94 dentro de la misma. Los dos fenómenos descartan identificar apertura y descenso. A altura siguiente son 13 772 aperturas sin descenso y 133 descensos sin apertura.

Para bajar a cualquier elegido menor en una flecha, se cuentan 37 469 con salida directa hacia un mínimo inferior y 480 con entrada directa desde uno inferior. Hay 140 con ambos mecanismos. Su unión tiene exactamente 37 809 miembros. En h=15 el mínimo 113399 conserva el sumidero 654651 y recibe una flecha desde 2758695, sumidero anterior del elegido 100799. El nuevo mínimo es 100799. Se puede leer la flecha sin seguir ninguna cola más allá del encuentro.

El [prefijo de dos marcas](COSTE_ENCUENTRO.md#casos-en-que-un-bloqueo-persiste) clasifica 55 163, 27 379 y 55 652 en los tres grupos iniciales. Con cinco fechas se conectan a 1 respectivamente 36 601, 3 646 y 198. Se recuperan las cifras del [seguimiento](CONTROL_PERSISTENCIA.md) usando sólo las dos primeras ausencias. En el tercer grupo no se evalúa la terminación para hacer esta clasificación.

## Masa de la mitad nueva

En todas las componentes de mínimo elegido positivo, incluidas las de franjas antiguas, se cuenta la mitad de índices k≥L/2. Las líneas «masa» dan el máximo, el menor w que lo logra y la suma sobre esas componentes para tres poblaciones. En h=20 el máximo entre todos los izquierdos, los elegidos izquierdos y los elegidos derechos es, respectivamente, 135, 39 y 48, en los tres casos en w=7087. En h=21 son 88, 22 y 31, en w=18039. Se excluyen las componentes sin elegido y la de 1. Los recuentos no estiman una cota uniforme de crecimiento. Los [terminales de grado uno](ENTRADA_NUEVA.md) muestran que el número de entradas por sí solo tampoco mide las fusiones.

## Reproducción

Desde esta carpeta, con R y S rutas absolutas de trabajo y de salida, ejecutar

    sh medir_transicion.sh "$R" 13 21
    sh contrastar_transicion.sh "$R" 13 21
    python3 -B control_transicion.py "$R" "$S"
    python3 -B control_mitad.py 128 --completo
    python3 -B control_progresiones.py 8192

[El primer motor](transicion_sumideros.cpp) usa flechas y confirma aciclicidad en los cortes medidos. [El segundo](contraste_transicion.cpp) agrupa intersecciones por unión de conjuntos y verifica tamaños, primer elegido, total izquierdo y las [consultas de terminales](consultar_transicion.py) para las dos primeras ausencias. Las raíces se identifican por su código bruto mínimo, aun sin elegido. Las salidas p y a indican cinco fechas y altura siguiente respectivamente.

[El control](control_transicion.py) contrae cada componente inicial y conserva los terminales nuevos como vértices individuales. Para cada mínimo en orden creciente se recorre su camino de flechas nuevas y se consulta en cada antepasado la menor distancia acumulada desde los mínimos anteriores. La suma de las dos distancias da un candidato por encuentro. El mismo cálculo restringido a los menores que L da el segundo coste. Una búsqueda en anchura sin orientación sobre la unión de las trazas de todos los mínimos comprueba ambos resultados. Por [la prueba del encuentro](CosteEncuentro.lean), el camino más corto se encuentra en esa unión. El cero en las líneas de coste agregado representa la falta de descenso del mínimo. Las líneas «franja» sólo incluyen éxitos.

Las diez series añaden 85 filas. El prefijo p o a fija la ampliación. Las parejas de sucesos son coste uno y descenso, coste uno a franja inferior y bajada de franja, apertura y descenso, entrada y salida directas a un mínimo menor, y por último a lo sumo dos ausencias y conexión a 1. «Base» describe la componente final, aunque el elegido inferior más cercano sea positivo. El plazo es siempre el inicial.
