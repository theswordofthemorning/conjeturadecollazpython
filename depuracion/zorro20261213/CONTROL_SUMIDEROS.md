# Ratón, Leonas, Cigarras y Vicuñas · Control de componentes y primeras salidas

16 de diciembre de 2026 · C71, B62 y A61 · [Teorema](GRAFO_TERMINALES.md) · [Salida](SALIDA_TERMINAL.md) · [Cruces](cruce_sumideros_20261216.jsonl) · [Ejemplos](ejemplos_sumideros_20261216.txt) · [Evidencia](evidencia_sumideros.txt)

## La red completa

T(a)=a/2 para a par y (3a+1)/2 para a impar positivo, incluso al pasar por 1. Para L=2ʰ⁺¹ se consideran los 2L lados xₗ=9l+2, yₗ=81l+20 para 0≤l<L. Usamos los dos plazos de [la comparación anterior](DISTANCIAS_HUELLA.md#una-vez-por-índice). En h=20 y 21 el primero es ⌊6h/5⌋. Se incluyen las fechas 0 y H.

| h | H | Terminales usados | Flechas | Componentes | Aislados | Máximo de flechas | Lados en la componente de 1 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 12 | 12 | 10782 | 10145 | 637 | 459 | 28 | 15316 |
| 12 | 17 | 11070 | 10683 | 387 | 273 | 28 | 15692 |
| 16 | 16 | 176550 | 169640 | 6910 | 4910 | 40 | 250207 |
| 16 | 21 | 180053 | 175486 | 4567 | 3229 | 40 | 254144 |
| 20 | 24 | 2902878 | 2846101 | 56777 | 39551 | 61 | 4092315 |
| 20 | 29 | 2932906 | 2893109 | 39797 | 27707 | 66 | 4123184 |
| 21 | 25 | 5820404 | 5714183 | 106221 | 73781 | 66 | 8198173 |
| 21 | 30 | 5876057 | 5801669 | 74388 | 51513 | 66 | 8253972 |

Los terminales se cuentan una vez por valor. En las ocho redes el seguimiento de las flechas terminó sin detectar ciclos. Se verificó la identidad terminales menos flechas igual a componentes, y que cada componente contiene algún lado. El máximo cuenta flechas orientadas hasta el sumidero con el selector del programa. Los aislados son componentes con un solo lado entre los 2L, no sólo en la mitad superior. La [tabla de aislamiento](AISLAMIENTO_RED.md#conteo-por-lado) restringe el recuento a la mitad superior.

## Qué explica los falsos positivos

Aquí se parte de los lados de 2ʰ≤k<L que estaban pendientes en la regla directa, incluido el cruce interno. Se reutilizan las fechas y los destinos de [la ventana alta](VENTANA_RED.md#cuánto-descartan-las-condiciones). Sea j el primer corte 2Tʲ(x)+1<9k+2. La fecha candidata i₀ es la primera novedad con las condiciones de altura y ausencia de visita ordinaria a z=T^(i₀)(x), hasta j inclusive. Un falso positivo es un lado que tiene i₀ y sí desciende por la red.

Se compara i₀ con la primera salida efectiva i hasta j. Si no hay salida hasta j, se distingue la componente de 1 de las demás.

| h | H | Falsos | i=i₀ | i posterior | Sin salida, sumidero 1 | Sin salida, otro |
|---|---:|---:|---:|---:|---:|---:|
| 12 | 12 | 29 | 9 | 0 | 19 | 1 |
| 12 | 17 | 12 | 3 | 1 | 8 | 0 |
| 16 | 16 | 213 | 63 | 9 | 139 | 2 |
| 16 | 21 | 117 | 35 | 2 | 80 | 0 |
| 20 | 24 | 1589 | 268 | 28 | 1290 | 3 |
| 20 | 29 | 995 | 140 | 12 | 842 | 1 |
| 21 | 25 | 2714 | 450 | 42 | 2218 | 4 |
| 21 | 30 | 1753 | 231 | 17 | 1504 | 1 |

En h=20 y 21 al plazo propio, z está usado por bajadas en 557 y 946 de los falsos positivos. Al comprobar el valor reducido cₙ se amplía la explicación a 1321 y 2264 casos. Los restantes 268 y 450 sí salen en i₀. La componente ya tenía un destino menor. Si se pide alguna salida efectiva hasta j en vez de una candidata, los falsos positivos bajan de 1589 a 296 y de 2714 a 492. Las salidas tampoco caracterizan por sí solas la falta de descenso.

En el [archivo de ejemplos](ejemplos_sumideros_20261216.txt) cada fila da h, H, código del lado, código mínimo de su componente, j, i₀, i, terminal de la primera reducción, sumidero, z y caso. El valor −1 indica ausencia de salida hasta j. Se conserva un ejemplo por caso y plazo, y todos los casos «despues» y «otro». Por ejemplo, para el código 2120215 en h=20 y H=24, i₀=61 pero la primera salida es en 93. Su componente tenía ya el código 1397367.

## Algoritmos

[sumideros.cpp](sumideros.cpp) expande todas las bajadas de todos los prefijos, una vez por valor. Al visitar cₙ=24n+17 activa la flecha correspondiente. Para elegir un terminal se toma la primera bajada disponible en el orden P,D,R,V. Se guardan los sumideros y las distancias dirigidas. Para cada lado se consulta sólo la hoja elegida en la fecha cero. Al recorrer su órbita se detecta la primera reducción cuya fuente es el sumidero de ese lado.

[contraste_sumideros.cpp](contraste_sumideros.cpp) une lados al coincidir en cualquier punto de bajada. Al seguir una órbita pregunta en cada fecha si todos sus terminales pertenecen al grupo inicial. Un nodo ya registrado tiene todos sus descendientes registrados en su componente. En un nodo nuevo se abren todas las ramas hasta encontrar una etiqueta ajena o hasta agotarlas. También se comprueba si z y cₙ están usados. Para la reducción se transforma 5a+1 sin repetir la regla del primer programa.

[control_sumideros.py](control_sumideros.py) coteja el primer código, el tamaño en lados y la primera salida de las 268458 filas, con repetición entre plazos. Se cotejan también las listas enteras de los lados sin descenso y de los [códigos impares pendientes](INDUCCION_IMPARES.md#comparación-por-lado). En h=12 se rehacen las componentes por una búsqueda en anchura desde todas las etiquetas. Se verifica cada sumidero por ausencia de su valor cₙ. Con enteros Python se acredita la primera llegada a 1 de los lados consultados y sus sumideros, con tope de 1024 pasos, y se compara la diferencia en pasos pares con la longitud de la cadena dirigida desde la hoja elegida. Los máximos de primera llegada en los lados de consulta son 273, 361, 457 y 477. El uso de esas llegadas es un control de las fechas calculadas. El cálculo de componentes y la regla de inducción no requieren conocerlas.

## Reproducción

En esta carpeta, D contiene los .olean anteriores y las tablas c y v con sufijo de [la medición de distancias](DISTANCIAS_HUELLA.md#reproducción). Las huellas de entrada figuran en [evidencia_red.txt](evidencia_red.txt). El sufijo es h seguido por un guion bajo y el incremento de plazo. Se usa un directorio vacío para no concatenar controles repetidos.

    set -eu
    R=$(mktemp -d)
    export LEAN_PATH="$R:$D:$LEAN_PATH"
    lean --version
    for n in SolasRed FuenteTerminal BifurcacionTerminal ComponenteTerminal SumideroTerminal SalidaTerminal ParesTerminales SalidaExacta IndiceTerminal InduccionImpares AnteriorImpar
    do
        lean -j1 -o "$R/$n.olean" "$n.lean"
    done
    for n in sumideros contraste_sumideros
    do
        g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -Wconversion -Werror "$n.cpp" -o "$R/$n"
    done
    for d in 0 5
    do
        for h in 12 16 20 21
        do
            H=$h
            if [ "$h" -ge 20 ]; then H=$((6*h/5)); fi
            J=$((H+d))
            s=${h}_$d
            "$R/sumideros" "$h" "$J" "$D/v$s" "$R/f$s" "$R/p$s" > "$R/r$s" 2>> "$R/sumideros.log"
            "$R/contraste_sumideros" "$h" "$J" "$D/v$s" "$R/o$s" > "$R/q$s" 2>> "$R/contraste.log"
        done
    done
    python3 -B control_sumideros.py "$R" "$D" 1024 65536 "$R/cruce" "$R/ejemplos"
    cmp "$R/cruce" cruce_sumideros_20261216.jsonl
    cmp "$R/ejemplos" ejemplos_sumideros_20261216.txt

La tabla r guarda código, sumidero, menor código, tamaño en lados y terminales, distancia dirigida desde la hoja elegida, primera fuente candidata o cero y fecha de salida. La tabla q da código, menor código, tamaño en lados, fecha de salida y dos indicadores de uso, z y cₙ. La tabla f da código sin descenso y tamaño. La tabla p da código elegido pendiente, menor código, tamaño en lados, tamaño en terminales y sumidero. La tabla o conserva los tres primeros campos de p. Las [sumas, versiones y consultas de axiomas](evidencia_sumideros.txt) distinguen pruebas universales y mediciones.
