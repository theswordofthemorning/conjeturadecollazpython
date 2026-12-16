# Ratón, Leonas, Cigarras y Vicuñas · Exclusión de nueve enlaces al plazo 6h/5

16 de diciembre de 2026 · C50, B41 y A40 · [El peso interior](PESO_INTERIOR.md) · [Primeras fechas sin apoyo](BORDE_HUELLAS.md)

## Resultado y alcance

Usamos T(n)=n/2 para pares y (3n+1)/2 para impares positivos, contando pasos desde cero. Los lados de k son xₖ=9k+2 e yₖ=81k+20. Fijar la franja 2ʰ≤k<2ʰ⁺¹ con h≥20 y H=⌊6h/5⌋. Cada enlace lleva un lado a un inicio de índice estrictamente menor en esa misma franja. Los enlaces se concatenan en el mismo valor. Admitimos cualquier fecha j≥H+4, incluidas las posteriores a una visita anterior.

**En 400 pasos totales hay a lo sumo ocho enlaces.** La cota se aplica en particular cuando cada lado de partida carece de apoyo por huellas al plazo H, pues entonces toda visita a un inicio menor exige j≥H+4. Se permite que el último destino tenga apoyo. Cada franja mantiene su propio plazo, por ejemplo H=25 para h=21.

El resultado combina una reducción universal en Lean y un recuento exhaustivo finito en dos programas independientes. Para h≥27 la prueba en Lean es completa. Para 20≤h≤26 el núcleo no ha certificado la enumeración. El [estudio siguiente](OCHO_ENLACES.md) excluye también ocho. Queda abierto cuánto se puede mejorar la cota al exigir falta de apoyo en cada salida. Tampoco se ha probado que todo lado pendiente llegue a un inicio menor.

## Las diecisiete duraciones

Sea j la duración de un enlace, p su número de impares y e,f los tipos de salida y llegada, con 0 para x y 2 para y. Por la [rigidez](PESO_INTERIOR.md#enunciado) hay un entero r=p+e−f con 2ʲ⁻¹<3ʳ<2ʲ. Para una cadena con n enlaces, las sumas J de las duraciones y R de los r cumplen las mismas desigualdades, pues los tipos se cancelan y el enlace total también es interior.

Poner c=7j−11r. Cuando 28≤j≤400, se tiene c≥3 y 7J−11R≤30 para todo total 28≤J≤400. Si n≥9, los otros tramos consumen al menos 24. Por tanto cada c≤6. De las duraciones entre 28 y 400 sólo son posibles

    29, 32, 35, 37, 40, 43, 46, 48, 51, 54, 59, 62, 65, 70, 73, 81, 92.

Además, j≥36 implica 3r+5≤2j. Si todos los enlaces duraran al menos 36, tendríamos 3R+45≤2J. Junto a 7J≤11R+30 se deduce J≥405. Luego hay una duración ≤35, que exige ⌊6h/5⌋+4≤35 y por tanto h≤26.

[DiecisieteEnlace](DiecisieteEnlace.lean) demuestra las desigualdades mediante comparaciones enteras con potencias para las 373 duraciones y las suma sobre una lista. [NueveEnlace](NueveEnlace.lean) prueba que los iterados reales de una cadena satisfacen la condición de esa lista. [SieteEnlace](SieteEnlace.lean) separa el caso h≥27 y la deducción para todas las alturas bajo la hipótesis finita Comprobacion.

## El recuento que falta en Lean

En cada una de las siete franjas se usan ambos lados de todos los índices, tengan o no apoyo. Desde un lado se consideran todas las fechas de la lista con j≥H+4. Para cada valor alcanzado se consulta si es xₘ o yₘ con 2ʰ≤m<k. Los dos intervalos de valores son disjuntos. Se cuenta cada combinación de inicio y fecha que da un enlace. No se corta la suma de las duraciones durante esta búsqueda, con lo que también se examinan cadenas que consumen más de 400 pasos.

| h | H | Enlaces en todas las visitas | Máximo de enlaces seguidos | Enlaces en primeras visitas | Máximo si son primeras |
|---:|---:|---:|---:|---:|---:|
| 20 | 24 | 315 452 | 5 | 19 504 | 2 |
| 21 | 25 | 632 070 | 5 | 39 165 | 3 |
| 22 | 26 | 1 120 008 | 5 | 67 840 | 2 |
| 23 | 27 | 2 238 113 | 5 | 135 392 | 3 |
| 24 | 28 | 4 483 970 | 5 | 271 524 | 3 |
| 25 | 30 | 7 733 830 | 5 | 437 683 | 3 |
| 26 | 31 | 15 456 052 | 7 | 876 666 | 3 |

Para la comparación de primeras visitas se detiene cada recorrido al tocar por primera vez un inicio menor, incluso por debajo de la franja y en fechas fuera de la lista. En caso de empate se elige el menor índice. Sólo se retiene ese enlace si satisface los criterios de duración y franja. La exclusión de nueve se basa en la columna de todas las visitas, con 31 979 495 enlaces examinados desde 266 338 304 lados. El máximo siete corresponde a la lista de duraciones necesarias para nueve enlaces. **Una cadena de ocho puede usar otras duraciones.**

En h=26 hay dos orígenes con siete enlaces en el recuento amplio. Lean certifica este ejemplo de 400 pasos exactos.

    x(109863421) —35→ x(100339256) —81→ x(89376887) —65→ x(88358229)
    —65→ x(87351171) —73→ y(81970346) —35→ y(74864258) —46→ x(73014838)

La suma se refiere a los pasos de T. El ejemplo sólo acredita siete enlaces con la condición de duración. No se exige que sean primeras visitas ni que sus lados carezcan de apoyo.

## Reproducción

Desde esta carpeta con D en LEAN_PATH y los objetos de la [etapa anterior](PESO_INTERIOR.md#reproducción), ejecutar

    lean --version
    for f in DiecisieteEnlace NueveEnlace SieteEnlace
    do
        lean -j1 -o "$D/$f.olean" "$f.lean" || exit 1
    done
    for f in saltos_enlace escalera_enlace
    do
        g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -Wconversion "$f.cpp" -o "$D/$f"
    done
    "$D/saltos_enlace" 20 26 todas > "$D/arbol.txt"
    "$D/escalera_enlace" 20 26 todas > "$D/escalera.txt"
    "$D/saltos_enlace" 20 26 primeras > "$D/primeras.txt"
    "$D/escalera_enlace" 20 26 primeras > "$D/inicial.txt"
    python3 -B control_nueve.py --todas "$D/arbol.txt" "$D/escalera.txt" \
        --primeras "$D/primeras.txt" "$D/inicial.txt" \
        --programas "$D/saltos_enlace" "$D/escalera_enlace" --cruce "$D/nueve.jsonl"
    cmp "$D/nueve.jsonl" cruce_nueve_20261216.jsonl

[Saltos](saltos_enlace.cpp) usa en la búsqueda amplia tablas afines de hasta doce paridades y recorre de nuevo cada rama. [Escalera](escalera_enlace.cpp) sigue los pasos ordinarios y obtiene el máximo desde cada lado sumando uno al máximo de sus destinos menores, ya calculados. En ausencia de salidas el máximo es cero. Los dos programas comprueban los límites aritméticos. Cada fila guarda h, mínimo de pasos, enlaces, longitud máxima, primer índice y lado que la alcanzan, y el histograma desde longitud cero.

[El contraste](control_nueve.py) reconstruye en enteros la lista de duraciones, comprueba los máximos con testigos y compara los histogramas completos, además de once franjas pequeñas por programa y modalidad. Los [cruces por lado](cruce_nueve_20261216.jsonl) cuentan inicios con uno o más enlaces y con dos o más enlaces. [Evidencia y axiomas](evidencia_nueve.txt).
