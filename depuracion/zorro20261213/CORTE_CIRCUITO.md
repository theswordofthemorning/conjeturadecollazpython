# Ratón, Leonas, Cigarras y Vicuñas · Concentración con un techo distinto por nodo

17 de diciembre de 2026 · C218, B209 y A208 · [Longitudes de cadenas](LIMITE_CADENAS.md) · [Evidencia](evidencia_corte_circuito.txt)

Usar T(x)=x/2 en pares y (3x+1)/2 en impares positivos, prolongado tras 1. Los circuitos son vueltas simples de las [flechas de fuentes](EMPAREJAR_FUENTE.md), incluidos los lazos. En cada circuito se toma la flecha de mayor precio cₙ=24n+17. Su índice n identifica al circuito por unicidad de las flechas.

## Concentración para techos variables

Sean X≥2, 1≤r≤X enteros y J cualquier conjunto de hasta r índices. Contar los terminales 1<x≤X para los cuales **existe algún M≥x**, permitido distinto para cada x, con x fuera de circuito activo y primera marca exterior en J. Su número es

    O(√(Xr) (1+ln(X/r))^(1/4) + E(X)),

con E(X)=X^α/√ln X, α=(1+H₂(log₃ 2))/2. No se necesita un techo superior común.

En cada octava N=2ʰ, N≤x<2N, tomar Y=⌊N^(189/200)⌋. Elegir para cada x un techo y un índice admisibles. La [clasificación](LIMITE_CADENAS.md) deja los siguientes casos.

- La entrada de la primera marca tiene fecha i<h. Su valor Tⁱ(x) es mayor que M≥x≥N y pertenece a una lista de a lo sumo 2r objetivos, dos por cada n de J. La [cota de llegadas](PESO_LLEGADA.md) con K=1 da O(√(Nr)(1+ln(N/r))^(1/4)) si N≥r. Las octavas de N<r suman O(r).
- Sin esa entrada temprana, se tiene Tʰ(x)>Y o se obtiene un índice compartido con un origen hasta Y, con precio mayor que x. Las dos cotas de [longitud de cadenas](LIMITE_CADENAS.md) usan todos los testigos y todas las franjas de precios mayores que N. Siguen dando O(E(X)) en total al variar los techos.

La suma geométrica del primer caso da el enunciado. Aun si J es infinito, las x elegidas cuya primera marca tiene fecha ≥t son O(X ρᵗ+E(X)), con ρ=(1+√3)/(2√2). En efecto, para t≤i<h se exige 3^rᵢ/2ⁱ>1/3. La raíz cuadrada de la ganancia tiene media ρⁱ en la octava. Sumar en i y N.

## Aplicación a circuitos enteros o cortados por X

Tomar hasta r circuitos cualesquiera, incluso de precios mucho mayores que X. En el circuito de máximo cₙ, retirar esa flecha. Queda para cada nodo x una ruta hasta sₙ bajo cₙ−1. Se permiten cero pasos. En ese techo x está incluido, carece de circuito y tiene primera marca n por [CorteCircuito.quitar](CorteCircuito.lean). Aplicar el resultado anterior con los índices máximos. Esto acota el total de sus nodos hasta X.

Para los tamaños ℓⱼ de las intersecciones de todos los circuitos con [1,X], omitiendo los ceros, resulta

    Σⱼ ℓⱼ^s = Oₛ(X)     para 1<s≤1/α.

Basta ordenar y usar la misma [suma de potencias](LIMITE_CADENAS.md) que para las cadenas. También se puede tomar sólo lo activo bajo X, en cuyo caso los tamaños cuentan circuitos completos. En particular, cualquier conjunto de o(X) circuitos ocupa o(X) nodos hasta X. Esto no depende de la ley de los mínimos ni de la convergencia de las órbitas de T.

## Contraste

[CorteCircuito](CorteCircuito.lean) verifica la reducción a la primera marca y la clasificación bajo techos variables. Las sumas son escritas. El [control](control_corte_circuito.py) reconstruye las flechas y busca directamente la primera marca de cada nodo tras retirar el máximo. Con techo 4194304 hay 126452 circuitos activos y 153875 nodos, con tamaño máximo 14. Las demoras hasta la entrada correspondiente llegan a 64 pasos. Son mediciones finitas.

La [ley de tamaños](LEY_LONGITUD.md) usa este control de masa para pasar de frecuencias a medias.
