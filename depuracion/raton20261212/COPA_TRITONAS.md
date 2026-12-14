# Tritonas · La fórmula y la copa del árbol

[Palabras de Omar](MENSAJES_DE_OMAR.md#un-árbol-que-no-tiene-copa) · [Tritonas](TRITONAS.md) · [Las 404 filas](NUCLEO_POSITIVO.md#cómo-leer-las-404-clases) · [Prueba local](CopaTritonas.lean) · [Control](control_copa_tritonas.py) · [Evidencia](evidencia_copa_tritonas.txt)

El 13 de diciembre Omar precisó que **la altura del muro y la copa del árbol son la misma incógnita**. Su analogía con el principio de incertidumbre de Heisenberg se refiere al rumbo de la investigación. No se supone que haya una ley de incompatibilidad matemática. En lo que sigue X puede ser una base de familias. Un plazo en pasos y el valor máximo de una trayectoria son magnitudes distintas de esa base.

## Qué se intentaba conseguir

En [julio](../../PREMISA_DE_INVESTIGACION.md#el-cuarto-camino-propuesto-por-omar-el-30-de-julio-de-2026) la idea era explicar las secuencias por reglas sin tener que generarlas completas. En agosto [Leonas](../../cadenakc.lean) dio seis transiciones para los pares y [Conejas](../../conejas.lean) una regla que junta 2^j−2 con 2^j−1 en el paso j+2 para todo j par positivo. Aquí ya caben las dos ideas. Una sola demostración sirve al aumentar j y los encuentros pueden tardar cada vez más. En [septiembre](../frente20260910/Erizas.md) se identificó el límite de una contracción uniforme. En [octubre](../coherencia20260913/RUTA_339_20261012.md#2-el-obstáculo-que-reaparece) quedó explícita la diferencia entre una identidad y el progreso que necesita la inducción.

Con el atajo T(x)=x/2 para pares y (3x+1)/2 para impares, sobre positivos, las paridades de entradas 0,…,k−1 dan el número S de impares y el aditivo B de la fórmula 2^k T^k(n)=3^S n+B. Para descender se necesita (2^k−3^S)n>B. [Casa](../casa20261004/LEEME.md) separó la existencia de un cruce y lo que ocurre al cruzar. [Jinetas](../jinetas20261010/PREFIJOS.md) mostró por qué conservar prefijos compatibles deja abierta la terminación. En [noviembre](../exploracionriemann20261122/RETORNOS_CON_TRES_DIVISORES.md) ya se combinaron el pasado y el futuro para forzar divisibilidad en los retornos.

En diciembre [Vicuñas](../revision20261210/COBERTURA_DE_VISITAS.md#una-partición-que-cubre-todos-los-positivos) y [Ratón](../../FASE_2_RATON_CON_COLLATZ.md#la-copa-y-las-uves) cambiaron qué se exige que disminuya. Basta encontrar m<n positivo con n∼m, donde ∼ significa que Tⁱ(n)=Tʲ(m) con relojes independientes. Se sigue iterando tras 1. Una regla que detecta todos los vértices todavía tiene que garantizar que enlazan con la base. Por ejemplo, los [96 grupos](MAPA_FAMILIAS.md) cubren los positivos y cada uno toca todas las componentes. Queda por conectar sus representantes.

**Cómo examinar los dos frentes juntos.** Para cada regla guardar la familia que cubre, el menor al que conecta y toda reunión que todavía haya que suponer. Si se usa inducción, especificar qué ha disminuido en cada petición pendiente. El ejemplo siguiente muestra por qué mirar sólo el tamaño del resultado de una fila puede ocultar el problema.

## Las peticiones de la tabla de 729

La [tabla](pasos_nucleo.txt) certifica un descenso bajo una hipótesis. Trabaja con la parte de cada número libre de factores tres, u(x)=x/3^ν₃(x), y compara u(x)∼u(y). Los pasos 6 y 7 usan, en sentidos opuestos, la pregunta P(z) dada por z∼729z con z impar y 3∤z. En efecto T(729z)=T(2187z+1). La afirmación universal se conserva como hipótesis.

Cada fila parte de n=Av+B, v≥0. La comparación de z=Cv+D con n se hace con ambos coeficientes para todo v. Los siguientes son conteos exactos de filas y de usos de esta tabla, sin ponderación por densidad.

| Qué se compara | z<n | z=n | z>n | Sin petición |
|---|---:|---:|---:|---:|
| Primera petición de cada fila | 11 | 24 | 233 | 136 |
| Todas las peticiones | 67 | 24 | 861 | — |

En las 268 filas con petición, ningún valor escrito antes de la primera es menor que n. Siempre 96z≥n+1 en la primera y 384z≥n+1 en cada una de las 952. Por tanto **729z>n en todas**. Este control descarta justificar cada petición simplemente diciendo que los dos extremos ya están cubiertos por inducción ordinaria hasta n−1. No descarta otros caminos o medidas de progreso.

## Las once filas que parecen bajar

En las once, la primera petición es el último paso de la fila. Sea w=729z y r=ν₂(w+1). La tabla indica también si se encontró otro visitante m<n con Tʲ(m)=n para toda la fila.

| n | z | r | j del visitante |
|---|---|---:|---:|
| 1152v+239 | 24v+5 | 1 | 1 |
| 2304v+1951 | 72v+61 | 1 | — |
| 2304v+415 | 72v+13 | 1 | — |
| 2304v+1183 | 72v+37 | 1 | 3 |
| 4608v+4127 | 48v+43 | 2 | 1 |
| 9216v+6847 | 144v+107 | 2 | — |
| 9216v+703 | 144v+11 | 2 | — |
| 9216v+7583 | 96v+79 | 3 | 1 |
| 9216v+3775 | 144v+59 | 2 | 3 |
| 18432v+15295 | 288v+239 | 3 | 3 |
| 36864v+22975 | 576v+359 | 4 | — |

**En las once se demuestra sin P que z<n<729z y n∼729z, con i≤12 desde n y j≤6 desde 729z.** En consecuencia

    n∼z   ⇔   z∼729z.

Por ejemplo v=0 en la primera fila da z=5, n=239 y 729z=3645. El 239 y el 3645 coinciden en 1367 en siete y tres pasos. El 159 llega al propio 239 en uno. Si se elige cualquier positivo menor, ya hay una V útil. Si se exige el 5, la tabla todavía pide la reunión original. Sustituir 159 por su parte libre de tres, 53, requiere una justificación adicional.

**La fórmula antigua dentro de las once.** En general, si w=3^k z, w+1=2^r q con r≥1 y 3^(r−1)q≡3 módulo 4, entonces

    T^(k+r+2)(2^k z−1) = T^(r+2)(w).

En los primeros k pasos se llega a w−1. Al paso r desde w−1 y w se tienen 3^(r−1)q−1 y 3^r q−1. Las [parejas de cimas](../revision20261210/PAREJAS_DE_CIMAS.md) se juntan dos pasos después. Es el cálculo de Conejas con cofactor variable. Ponemos k=6. Cuando n=96z−1 se llega a n desde 64z−1 en un paso. Cuando n es 32z−1 o 48z−1 se tiene z≡5 módulo 8, y por [reunion1](Salidas.lean) las subidas de 64z−1 y 32z−1 se juntan en ocho y siete pasos, respectivamente. T(32z−1)=48z−1. [Lean](CopaTritonas.lean) verifica la fórmula, las once filas y la equivalencia.

## Qué se puede pedir a una sola pareja de palabras

En tres filas se usa m=(2n−1)/3 por n≡2 módulo 3. En otras tres se usa m=(8n−5)/9 por n≡4 módulo 9. Las palabras de m son 1 y 110. Lean prueba las seis visitas. Son fórmulas para los orígenes físicos, sin reivindicar cobertura adicional sobre las cribas anteriores.

En las otras cinco filas **no hay una sola pareja de palabras fijas que sirva en toda la fila**, incluso permitiendo cualquier m(v) entero con 0<m(v)<n. Para probarlo, fijar las palabras de longitud i desde n y j desde m. Aquí A=9·2^h, por lo que i≤h. En efecto, las primeras i paridades fijan el origen módulo 2^i. Si la primera palabra tiene p impares, la salida común tiene pendiente L=A·3^p/2^i. Si la segunda tiene s impares, la igualdad fuerza m(v)=cv+d, con c=2^j L/3^s. Una palabra fija exige 2^j∣c, luego 3^s∣L. Como c≤A,

    2^j · 2^(h−i) ≤ c ≤ 9·2^h,      j≤i+3.

Esto hace finita la búsqueda. Para cada 1≤d<B se recorren hasta h+3 pasos desde d y se comparan con los primeros h desde B, incluidos ambos pasos cero. En una coincidencia con 3^s∣L y c≤A, trasladar los orígenes en Av y cv conserva las dos palabras y el encuentro para todo v. El [control](control_copa_tritonas.py) agota esas posibilidades. La deducción del límite es escrita. El recuento es computacional. Los cinco guiones vacíos permiten todavía subdividir o variar las palabras y los relojes según v.

## Qué aporta el contraste con Erdős

[Tao](https://terrytao.wordpress.com/2011/08/25/the-collatz-conjecture-littlewood-offord-theory-and-powers-of-2-and-3/) propuso el problema ternario como modelo para Collatz débil. [Han Yu](https://arxiv.org/abs/2611.35742) estudia el número de exponentes cuya potencia completa de dos carece del dígito ternario 2. La nota de Claude del 13 de diciembre pregunta si se podría ahorrar una potencia al contar los orígenes n≤N sin descenso durante ⌈log₂ N⌉ pasos. **A ese plazo preciso, el ahorro en el exponente es imposible.**

Basta N=2^h. Poner α=log₃ 2 y k=⌈αh⌉. Entre las palabras binarias de longitud h con k unos, cada órbita de rotaciones contiene una palabra con 3^p≥2^i en cada prefijo de i símbolos con p unos. Basta rotar tras un mínimo de las sumas parciales de los incrementos bit·log₂3−1. El total es positivo. Es el [argumento de rotación de Vicuñas](../revision20261210/SITIOS_DE_UNION.md#el-conjunto-sin-descenso-admite-dos-quintos-de-los-dígitos-binarios). Cada palabra tiene a lo sumo h rotaciones y determina un único n entre 1 y 2^h por la biyección de paridades. La fórmula afín y B≥0 garantizan Tⁱ(n)≥n. Por Stirling hay por lo menos

    binomial(h,k)/h ≫ N^H(α) / h^(3/2)

orígenes sin descenso, con H la entropía binaria y H(α)=0,9499555… . Esto contradice cualquier cota superior O(N^(H(α)−δ)) con δ>0 fijo. El argumento es escrito. El control contrasta los prefijos y las órbitas para 1≤h≤18. No dice qué ocurre con plazos mucho más largos ni prueba que un positivo resista para siempre.

La misma nota contiene un detalle que conviene corregir. Si la clausura de las potencias de dos en los enteros 3-ádicos son todas las unidades, sus racionales incluyen por ejemplo 5. La lista ±2^k es una familia elegida para el ensayo. La coincidencia con −1/2 en cifras finales para exponentes pares se deduce de ν₃(2^(n+1)+1)=1+ν₃(n+1), y sólo controla ese sufijo.

## Reproducción

Desde esta carpeta con Lean 4.32.2 y Python 3 se ejecuta

    python3 -B control_copa_tritonas.py pasos_nucleo.txt --hasta 18 | diff -u evidencia_copa_tritonas.txt -
    directorio=$(mktemp -d)
    export LEAN_PATH="$directorio"
    for archivo in Salidas PuenteFases Copa CopaTritonas
    do
        lean -o "$directorio/$archivo.olean" "$archivo.lean" || break
    done

Las nueve consultas de axiomas de CopaTritonas usan sólo propext, Classical.choice y Quot.sound. La verificación del resto de las filas originales pertenece al [control del núcleo](control_nucleo.py). Queda abierta la regla común que permita pasar de cualquier candidato a una identidad ya cubierta.
