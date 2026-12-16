# Ratón, Leonas, Cigarras y Vicuñas · Inducción por huellas de los prefijos

16 de diciembre de 2026 · B39 y A38 · [Regla de vecinos](HUELLAS_PREFIJO.md) · [Regla anterior](INDUCCION_AISLADAS.md)

## Dos reducciones exactas

T(n)=n/2 para n par y (3n+1)/2 para n impar positivo. Se continúa después de 1. En k≥0 se consideran xₖ=9k+2 e yₖ=81k+20. El prefijo de cada lado usa las fechas 0…H(k). Los visitantes se calculan con ese mismo plazo, aunque su índice sea menor. Los relojes de los dos lados son independientes.

Hay **apoyo** si la [huella](HUELLAS_PREFIJO.md#cadenas-decrecientes) del lado considerado intersecta la de algún xₘ o yₘ con m<k. Hay **cruce** si las dos huellas de k se cortan. Una pareja queda cubierta si ambos lados tienen apoyo o si hay cruce y al menos uno tiene apoyo. Se conserva toda pareja cubierta por la regla anterior, pues cada prefijo está incluido en su huella y el corte anterior implica apoyo. El coste de certificar una intersección puede superar H.

Supóngase que para m<k ya llegan a 1 ambos lados. Por transitividad llega todo lado apoyado y el cruce transmite la llegada entre los dos lados. Para las parejas pendientes es necesario y suficiente imponer estas obligaciones en todos los índices.

- Si falta algún apoyo y tampoco hay cruce, demostrar que las dos órbitas se reúnen en tiempos cualesquiera.
- Si faltan ambos apoyos, incluso con cruce, justificar una salida de al menos uno de los lados. Se admite k=0, un contacto ordinario con un índice menor en cualquier tiempo o un valor positivo z con 12(z+1)≤xₖ en la órbita. Este último usa [la inducción anterior](INDUCCION_AISLADAS.md).

Juntas dan la llegada de ambos lados por inducción fuerte. Su necesidad se ve al llegar a 1, que también se alcanza desde x₀=2. Se usa la reducción previa desde todas las parejas a Collatz. Con h=max(20,⌊log₂ k⌋) y H=⌊6h/5⌋, se puede omitir la clase [12 módulo 16](HUELLAS_PREFIJO.md#doce-módulo-dieciséis). Para el caso sin apoyo en x siguen valiendo las [tres clases y su filtro](TRES_CLASES_IZQUIERDA.md), con el índice especial ya resuelto. Cuando hay apoyo sólo en x, se mantienen los descartes 12 módulo 27, 19 módulo 32 y las [90 clases](PRIMERA_TERCERO.md).

Una segunda reducción utiliza sólo valores iniciales. **Para cada k>0 pendiente y cada lado a sin apoyo, basta encontrar algún i con Tⁱ(a)=xₘ o yₘ, m<k.** El destino puede ser otro lado pendiente. La inducción se hace en k. La necesidad se deduce de que toda trayectoria que llega a 1 pasa después por 2. Ambas reducciones admiten cualquier función H. Queda abierta la existencia universal de estas visitas.

## Comparación por índice

Se cuentan una vez los k de 2ʰ≤k<2ʰ⁺¹. Los plazos de las dos primeras franjas son controles y el de h=21 se deja fijo en 24 para comparar con h=20. La fórmula ⌊6h/5⌋ en h=21 daría 25. Cada columna cuenta los pendientes después de añadir el criterio indicado a los anteriores.

| h | H | Regla anterior | Corte 2 | Huella frente a inicios | Frente a prefijos | Frente a huellas | Con cruce interno |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 | 12 | 1 526 | 1 464 | 677 | 624 | 606 | 605 |
| 16 | 16 | 14 225 | 13 555 | 7 174 | 6 586 | 6 428 | 6 427 |
| 20 | 24 | 108 404 | 105 177 | 57 993 | 53 282 | 52 629 | 52 627 |
| 21 | 24 | 216 321 | 209 815 | 116 104 | 106 722 | 105 444 | 105 437 |

Hasta la última columna se usa la reunión directa de los prefijos de k. La comparación con inicios busca sólo xₘ e yₘ anteriores. Siguen sus prefijos ordinarios y luego sus huellas completas. El cambio del cruce interno resuelve dos casos más en h=20. Cuando ambos lados carecen de apoyo, encontrar un cruce sólo retira la primera obligación.

| h | Falta sólo x | Falta sólo y | Faltan ambos sin cruce | Faltan ambos con cruce |
|---:|---:|---:|---:|---:|
| 12 | 1 | 602 | 2 | 0 |
| 16 | 38 | 6 384 | 4 | 1 |
| 20 | 339 | 52 241 | 41 | 6 |
| 21 | 716 | 104 627 | 88 | 6 |

En h=20, los 47 dobles están entre las [248 filas anteriores](auxilios_20261216.txt). Para cada uno la [tabla formal](DoblesHuella.lean) da k y dos fechas ≤133 en que x e y alcanzan inicios de índice menor. Esos 47 pasos de inducción quedan justificados con esos testigos. El recuento de los dobles y la exhaustividad de la lista proceden de la comparación de programas.

La [ampliación de ambos relojes](FECHAS_TERMINALES.md) mide también el efecto de aumentar por separado el plazo del índice actual y el del visitante anterior.

## Enlaces entre pendientes

En cada lado sin apoyo de una pareja pendiente se busca la primera visita de la segunda reducción. Si hay dos índices posibles se elige el menor, correspondiente a y, pues yₘ=x₍₉ₘ₊₂₎. Se sigue el enlace sólo mientras el destino sea a su vez un lado sin apoyo de una pareja pendiente de la misma franja. Salir de la franja da por terminado este recuento. La inducción sigue exigiendo las parejas menores.

| h | Lados de partida | Un enlace | Dos | Tres | Mayor primera fecha | Mayor suma de pasos |
|---:|---:|---:|---:|---:|---:|---:|
| 12 | 607 | 595 | 12 | 0 | 124 | 124 |
| 16 | 6 432 | 6 337 | 94 | 1 | 189 | 189 |
| 20 | 52 674 | 52 295 | 375 | 4 | 268 | 268 |
| 21 | 105 531 | 104 746 | 782 | 3 | 325 | 325 |

En h=20 hay 379 enlaces a otro lado pendiente de la misma franja. De ellos 373 terminan en y. El máximo de 268 se alcanza desde y de 1454696 hasta x de 439647. Las cuatro cadenas más largas en número de enlaces son las siguientes. Cada flecha lleva pasos de T.

    y(1851131) —37→ y(1267991) —46→ y(1236667) —52→ y(169610)
    y(1959331) —86→ y(1472570) —32→ x(1195477) —37→ y(818880)
    y(1986037) —48→ y(1452731) —32→ y(1179371) —59→ x(921228)
    y(2041723) —37→ y(1398543) —43→ y(1212439) —70→ y(1011336)

[Lean](DoblesHuella.lean) certifica las doce igualdades. El control entero comprueba las primeras fechas y la selección de destinos. La longitud tres es un máximo observado bajo este condicionamiento. No hay una cota general demostrada. Las [dos fechas iniciales](BORDE_HUELLAS.md) permiten nuevos descartes. El [peso de los enlaces interiores](PESO_INTERIOR.md) limita las cadenas al fijar un plazo total.

## Reproducción

Desde esta carpeta, con D externo y los objetos hasta [InduccionTercero](PRIMERA_TERCERO.md#reproducción) en LEAN_PATH, ejecutar

    export LEAN_PATH="$D:$LEAN_PATH"
    lean --version
    for f in VecinasPrefijo HuellaPrefijo RelojVecinas InduccionVecinas PlazoVecinas LimiteVecinas DoceVecinas PuertosHuella DoblesHuella
    do
        lean -j1 -o "$D/$f.olean" "$f.lean" || exit 1
    done
    g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -Wconversion huellas.cpp -o "$D/huellas"
    for h in 12 16 20 21
    do
        H=$h
        if [ "$h" -ge 20 ]; then H=24; fi
        "$D/huellas" "$h" "$H" "$D/p$h"
        python3 -B contraste_huellas.py "$h" "$H" "$D/p$h" || exit 1
    done
    python3 -B analizar_huellas.py --tope 400 --bordes "$D/huellas" \
        --caso 12 12 "$D/p12" --caso 16 16 "$D/p16" \
        --caso 20 24 "$D/p20" --caso 21 24 "$D/p21" --cruce "$D/cruce.jsonl"
    cmp "$D/cruce.jsonl" cruce_huellas_20261216.jsonl

[El programa C++](huellas.cpp) inserta los dos lados de cada k después de consultarlos, comenzando en cero. Cada fila guarda k, las dos faltas de apoyo anteriores, la reunión directa, dos indicadores de corte 2 entre los lados antes sin apoyo, dos grados y el cruce. Grado 0 indica apoyo anterior, 1 llegada a un inicio anterior por la huella, 2 a un prefijo, 3 a una huella y 4 falta de apoyo. Se da prioridad al grado menor. Las cuatro primeras columnas se pueden comparar con los archivos a12, a16 y a20 del [cálculo anterior](INDUCCION_AISLADAS.md#controles-y-reproducción).

[Python](contraste_huellas.py) reconstruye todas las filas por conjuntos, con cierre iterativo y marcas de prioridad. [El análisis](analizar_huellas.py) comprueba bordes, contrasta cada visita mediante dos divisiones por 9 y falla si se agota el tope de 400. Los [cruces](cruce_huellas_20261216.jsonl) separan las unidades índice y lado. [Evidencia](evidencia_huellas.txt) · [Inducción simultánea](InduccionVecinas.lean) · [Filtros heredados](PlazoVecinas.lean) · [Llegada a un inicio](PuertosHuella.lean)
