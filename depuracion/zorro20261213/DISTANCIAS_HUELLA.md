# Ratón, Leonas, Cigarras y Vicuñas · Cuántos intermediarios hacen falta

16 de diciembre de 2026 · C67, B58 y A57 · [Regla](RED_HUELLAS.md) · [Pendientes de entrada](FECHAS_TERMINALES.md) · [Ventana alta](VENTANA_RED.md) · [Cruces](cruce_red_20261216.jsonl) · [Evidencia](evidencia_red.txt)

## Una vez por índice

T divide por dos al par positivo y aplica (3a+1)/2 al impar, incluso después de 1. En 2ʰ≤k<L=2ʰ⁺¹ partimos de los pendientes por huellas a plazo J común para los lados xₖ=9k+2, yₖ=81k+20 y los visitantes. H=⌊6h/5⌋ en h=20 y 21. Los controles conservan H=h en h=12 y 16. Se miden J=H y J=H+5. Cada enlace usa un terminal común a fechas 0…J, con relojes independientes.

Para cada lado se busca un camino hacia un índice estrictamente menor en la [red de todos los índices menores que L](RED_HUELLAS.md). La columna corta requiere que en ambos lados basten como máximo dos enlaces, es decir, a lo sumo un intermediario por lado. La siguiente cuenta los nuevos cubiertos al permitir más enlaces. En la última hay al menos un lado sin camino hacia abajo.

| h | J | Pendientes directos | Corta | Requieren más | Quedan |
|---|---:|---:|---:|---:|---:|
| 12 | 12 | 605 | 120 | 8 | 477 |
| 12 | 17 | 369 | 83 | 4 | 282 |
| 16 | 16 | 6427 | 1242 | 83 | 5102 |
| 16 | 21 | 4283 | 835 | 51 | 3397 |
| 20 | 24 | 52627 | 10278 | 630 | 41719 |
| 20 | 29 | 36992 | 7315 | 404 | 29273 |
| 21 | 25 | 97859 | 18733 | 1166 | 77960 |
| 21 | 30 | 69104 | 13772 | 690 | 54642 |

En la segunda tabla se vuelve siempre a los pendientes directos de H. Se ensayan la red completa a H y la cobertura directa a H+5 por separado. La columna «Combinación» exige que sólo funcione la red a H+5.

| h | Sólo red | Sólo plazo | Cualquiera | Combinación | Quedan |
|---|---:|---:|---:|---:|---:|
| 12 | 53 | 161 | 75 | 34 | 282 |
| 16 | 637 | 1456 | 688 | 249 | 3397 |
| 20 | 5480 | 10207 | 5428 | 2239 | 29273 |
| 21 | 10274 | 19130 | 9625 | 4188 | 54642 |

## Una vez por lado sin descenso directo

Se toma cada lado pendiente incluso después de permitir el cruce interno. Se mide la distancia mínima al conjunto de índices menores. En las columnas finales se cuenta a los que no tienen camino, y dentro de ellos a los que están solos en su componente. Se distinguen los vértices por lado e índice.

| h | J | Lados | 2 | 3 | 4 | 5 | Sin camino | Solos |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 | 12 | 607 | 122 | 7 | 1 | 0 | 477 | 401 |
| 12 | 17 | 370 | 84 | 4 | 0 | 0 | 282 | 235 |
| 16 | 16 | 6432 | 1244 | 80 | 3 | 0 | 5105 | 4298 |
| 16 | 21 | 4284 | 836 | 51 | 0 | 0 | 3397 | 2848 |
| 20 | 24 | 52674 | 10295 | 605 | 24 | 1 | 41749 | 34826 |
| 20 | 29 | 37014 | 7324 | 391 | 13 | 0 | 29286 | 24432 |
| 21 | 25 | 97934 | 18758 | 1125 | 44 | 0 | 78007 | 65113 |
| 21 | 30 | 69143 | 13788 | 678 | 11 | 2 | 54664 | 45524 |

Los [99 caminos de longitud al menos cuatro](caminos_red_20261216.txt) tienen campos h, J, distancia d, los d+1 vértices en orden y un terminal para cada uno de los d enlaces. El código 2k representa xₖ y el código 2k+1 representa yₖ. Pueden repetirse lados en diferentes plazos.

## El caso de cinco enlaces en h=20

Con k=1259897, J=24, el lado xₖ se une a x₅₃₁₅₁₉ por el terminal 3189115. Para yₖ se obtiene el siguiente camino.

| Desde | Hasta | Terminal |
|---|---|---:|
| y₁₂₅₉₈₉₇ | x₁₇₉₃₈₇₇ | 10763263 |
| x₁₇₉₃₈₇₇ | y₁₅₃₄₂₃₄ | 62136487 |
| y₁₅₃₄₂₃₄ | y₁₉₆₈₂₅₇ | 6305535 |
| y₁₉₆₈₂₅₇ | y₁₄₉₆₃₃₃ | 17044171 |
| y₁₄₉₆₃₃₃ | y₁₄₇₉₅ | 44991 |

Los cuatro índices intermedios son mayores que k. [CincoEnRed](CincoEnRed.lean) verifica los terminales, los dos descensos y la llegada de ambos lados bajo la hipótesis de inducción. La búsqueda exhaustiva da cinco como distancia mínima para yₖ en esta red y 1968257 como menor índice máximo posible en un camino de cualquier longitud. La minimalidad y los demás recuentos son externos a Lean.

## Algoritmos y controles

1. [componentes_huella.cpp](componentes_huella.cpp) guarda el primer dueño de cada terminal. Inserta en orden y une componentes conservando el menor índice. Cuando dos mínimos iguales corresponden a xₖ e yₖ, se guarda que deben recibir juntos la primera fecha de descenso. Si uno ya había descendido cuando se incorpora el otro, sólo se actualiza el recién incorporado. Para dos enlaces, un intermediario v sirve a un lado pendiente de k si comparte una etiqueta con él y tiene algún vecino de índice menor que k. Para cada etiqueta de v basta comprobar al primer índice que la recibió, conservando ambos lados en caso de empate. Todo dueño posterior de esa etiqueta ya dispone de un enlace directo. El menor vecino de v se conoce al insertarlo porque todos los índices siguientes son mayores o iguales.
2. [contraste_componentes.cpp](contraste_componentes.cpp) recorre todas las fechas sin criba y registra todos los valores de bajada. Al reencontrar un valor se une al primer dueño y se detiene esa rama, cuyos descendientes ya están conectados. Compartir cualquier nodo de bajada equivale para el cruce a compartir algún terminal. Un árbol binario conserva cada unión efectiva, su índice y el mínimo de cada componente. Recorriéndolo desde arriba se obtiene para cada lado la primera unión en que su mínimo disminuye. Se cotejan todos los índices pendientes y los dos primeros topes por pareja.
3. [distancias_huella.cpp](distancias_huella.cpp) conserva las incidencias completas por terminal con la criba débil a≡3 módulo 4 para el paso desde a. Recorre en anchura desde cada lado pendiente. Al detectar un vecino con enlace a un índice inferior ya tiene la distancia por ese vecino. Se agotan todos los vecinos inmediatos para comprobar también el menor tope en dos enlaces. En las componentes sin descenso se cuentan todos los vértices.
4. [control_red.py](control_red.py) comprueba los testigos por conjuntos de terminales, los pendientes de entrada y el cruce con [las ventanas](VENTANA_RED.md). En h=12 rehace todos los topes, distancias y tamaños por huellas literales con salidas I y U. Los tres programas de grafos se cotejan también en 1≤h≤8 con J=0,1,2,9,40. Las cifras binarias de los valores caben en 64 bits en los dominios de C++. El máximo de un prefijo aumentado en uno se acota por (81L+21)(3/2)ᴶ. Los tramos más largos del ensayo de ventanas se calculan en Python.

La [representación por flechas](GRAFO_TERMINALES.md) conserva las componentes. El [estudio de los aislados](AISLAMIENTO_RED.md) conduce a otra [inducción por lados elegidos](INDUCCION_IMPARES.md).

## Reproducción

En esta carpeta, D contiene los .olean anteriores y los cuatro archivos p12, p16, p20 y p21 del cálculo de [las fechas terminales](FECHAS_TERMINALES.md#reproducción). Las huellas SHA-256 de esos archivos están en [la evidencia anterior](evidencia_terminales.txt).

    set -eu
    R=$(mktemp -d)
    export LEAN_PATH="$R:$D:$LEAN_PATH"
    lean --version
    for n in RedHuellas VentanaRed RedSinPlazo CincoEnRed
    do
        lean -j1 -o "$R/$n.olean" "$n.lean"
    done
    for n in componentes_huella contraste_componentes distancias_huella visitas_red
    do
        g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -Wconversion -Werror "$n.cpp" -o "$R/$n"
    done
    for h in 12 16 20 21
    do
        cp "$D/p$h" "$R/"
        H=$h
        if [ "$h" -ge 20 ]; then H=$((6*h/5)); fi
        for d in 0 5
        do
            J=$((H+d))
            s=${h}_$d
            "$R/componentes_huella" "$h" "$J" 1 > "$R/p$s"
            "$R/contraste_componentes" "$h" "$J" > "$R/q$s"
            "$R/distancias_huella" "$h" "$J" "$R/p$s" > "$R/c$s"
        done
    done
    python3 -B ventanas_red.py "$R/visitas_red" "$R" 1024
    python3 -B control_red.py "$R" "$R/cruce" "$R/largos"
    cmp "$R/cruce" cruce_red_20261216.jsonl
    cmp "$R/largos" caminos_red_20261216.txt

Se conservan las [versiones, axiomas y sumas](evidencia_red.txt). En las tablas p con sufijo van k, topes de descenso de x e y y topes en dos enlaces de x e y. Las q conservan los tres primeros campos. El centinela L indica ausencia. En las c van vértice, distancia y resto del camino, o distancia cero y tamaño de componente si no desciende. Las v guardan vértice, n, las tres primeras fechas candidatas y el valor sin visita. Se usa 0 para la primera fecha ausente y −1 en las otras dos.
