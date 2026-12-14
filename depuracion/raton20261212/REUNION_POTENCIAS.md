# Una altura antes de la mayoría

[Prueba por bloques](BLOQUES_POTENCIA.md) · [Cigarras](../revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md) · [Suma en Lean](PresupuestoPotencia.lean)

## Qué se obtiene

Use T(x)=x/2 en los pares y (3x+1)/2 en los impares, siempre en enteros positivos. En un bloque de longitud b≥1 suponga que los centros xᵢ=i, o bien xᵢ=3^i−1, alcanzan 1 para 1≤i≤b. Sea R la última de esas primeras llegadas, en pasos de T. El segundo reloj parte de la cima del Mersenne.

**Hay una altura de éxito con k=⌊log₂ h⌋=O((R+1)^(4/3)).** Más precisamente, para todo k≥C(R+1)^(4/3) hay éxito en cada una de las cuatro clases de h módulo cuatro en [2^k,2^(k+1)). La constante es absoluta. El [certificado de llegada](LongitudPotencia.lean) obliga a k≥(R−11)/13 para cualquier éxito. Para conseguir al menos la mitad de las alturas el [orden es R²](BLOQUES_POTENCIA.md#cuántas-alturas-funcionan) en los casos no triviales.

La prueba de la cota superior es escrita. Lean certifica la suma determinista de los costes. Sigue pendiente construir esas alturas sin asumir las llegadas.

## Un problema finito de residuos

Dados D≥0 y r entre 0 y 7, considere simultáneamente

    a + 3^p v,    a=1,2,    0≤p≤D,    v≥0,    v≡r (mod 8).

El peso inicial es p y en cada paso se suma uno al peso si el sitio es impar. Llamaremos reunión a la igualdad tanto de sitios como de pesos. Con N=D+2, **existe una clase de v módulo 2^l, con 3≤l≤C N^(4/3), que respeta r y reúne toda la familia al paso l**.

En efecto, al fijar t bits bajos, cada sitio se escribe

    3^q v / 2^t + Z,

con q el peso actual. La parte Z parte de a y evoluciona por Z/2 o (3Z+1)/2 según la paridad del sitio real. Es racional no negativa. Al aumentar v en 2^t cambia el sitio en 3^q. Por tanto el bit siguiente invierte todas las paridades. Cuáles son iguales entre sí ya está determinado antes de elegirlo. La reunión a fecha t vale para toda la clase y persiste. Basta conservar una etiqueta por cada pareja distinta (q,Z).

Usaremos bits justos y también elecciones condicionadas al pasado en que ambos valores del bit tienen probabilidad entre 9/20 y 11/20. Para cada etiqueta en cualquiera de esas leyes

    E(√Z' | pasado) ≤ ρ √Z + 1,    ρ=(9+11√3)/(20√2)<1.

Se obtiene por subaditividad de la raíz. En t pasos la esperanza es a lo sumo ρ^t veces la raíz inicial más 1/(1−ρ). Los tres bits prescritos se tratan aparte, dejan Z acotado por una constante absoluta.

## Primer tramo con bits justos

Tras los tres bits tome t=⌈N^(4/3)⌉ bits justos. Compare las dos etiquetas de cada p y las de a=1 entre p y p+1. Estas aristas conectan toda la familia. La [cota de Cigarras](../revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md) para diferencias de peso 0 y 1 y términos aditivos 1 y −2 da probabilidad O(1/√t) de que una arista siga separada. Se aplica primero con todos los bits justos y después se condiciona al prefijo prescrito, con coste a lo sumo ocho. El número de etiquetas diferentes es a lo sumo uno más el de aristas separadas. Su esperanza es O(N^(1/3)).

Cada etiqueta suma en el tramo justo un número binomial de impares con parámetros t y 1/2. Para acotar la amplitud de todos los pesos a la vez basta el cuarto momento del desvío, (3t²−2t)/16, por expansión de la suma de signos independientes. La probabilidad de que algún desvío exceda C N es O(N t²/(C N)^4). No se supone independencia entre etiquetas.

Por Markov y unión se puede fijar una palabra que deje a la vez

    m ≤ C₀ N^(1/3) etiquetas,    amplitud A ≤ C₀ N,    √Z ≤ K N en todas.

Basta hacer menor que 1/4 cada probabilidad de incumplimiento, eligiendo constantes absolutas C₀ y K grandes. La última condición se mantendrá al final de cada tramo.

## Unir dos etiquetas sin perder el control de las otras

Con m≥2 elija dos pesos consecutivos a distancia mínima g. Se tiene (m−1)g≤A. Sea L=⌈log₂ N⌉. En B=C₁(g+L) pasos, para C₁ entero absoluto suficientemente grande, se puede unir ese par, conservar √Z≤K N en todos y dejar amplitud

    A' ≤ A + g + E,    con m E ≤ g + m F,    F=O(N^(2/3)).         (1)

El entero F puede elegirse común a todas las etapas. La construcción es la siguiente.

### Reloj del par

Hasta la primera igualdad de pesos se elige el bit justo cuando las dos paridades son iguales. Si son opuestas, se favorece con probabilidad 11/20 el bit que hace impar el sitio de peso menor. Después de la igualdad se eligen siempre bits justos. Si g=0 se empieza directamente en esta última fase.

El tiempo medio hasta igualar pesos es O(g) para g positivo. En cada nivel i>0, hasta la próxima disparidad se sigue exactamente la preparación justa de [Cigarras](../revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md#el-reloj-hasta-el-próximo-nivel-cero), con coste medio a lo sumo 2+ν₂(3^i−1). En los cambios de nivel el paseo baja con probabilidad 11/20 y sube con 9/20. Partiendo de g, la probabilidad de visitar i>g es a lo sumo (9/11)^(i−g), deteniendo (11/9) elevado al nivel en 0 o i. Tras cada visita hay probabilidad al menos (11/20)(1−9/11)=1/10 de bajar y no volver. La esperanza de visitas es por tanto a lo sumo diez veces la probabilidad de llegar. Las esperas hasta el nivel g suman O(g), pues la valoración es 1 para i impar y 2+ν₂(i) para i par. La cola ponderada por (9/11)^(i−g) también es O(g).

Por Markov se alcanza la igualdad en a lo sumo C₂ g pasos salvo probabilidad inferior a 1/16. En ese instante la diferencia de sitios es la diferencia entera de los Z, porque los pesos son iguales. Como Z'+1≤(3/2)(Z+1), en el suceso anterior el logaritmo de dos más esa distancia es O(g+L). Condicionado a cada prefijo de llegada se aplica Cigarras desde diferencia de pesos cero. Con C₁ suficientemente grande, los pasos justos restantes dan reunión salvo probabilidad condicional inferior a 1/16. Se evalúa todo a la fecha fija B.

### Control simultáneo

Para cada etiqueta j, reste de cada indicador de imparidad su media condicional antes de elegir el bit. La suma Mⱼ de esos B errores tiene segundo momento ≤B/4 por ortogonalidad. Con probabilidad al menos 7/8 se tiene |Mⱼ|≤u=√(2mB) para todas las etiquetas, por unión. Si durante el tramo hubo J decisiones sesgadas, la suma de las medias condicionales de cada etiqueta está entre B/2−J/20 y B/2+J/20. Las dos elegidas alcanzan ambos extremos, en orden inverso al de sus pesos iniciales. Al reunirse se cumple

    J/10 ≤ g + 2u,     A' ≤ A + J/10 + 2u ≤ A + g + 4u.

Esta estimación usa que el sesgo se apaga en la primera igualdad, aunque el encuentro físico requiera más tiempo. Al final de B pasos, la contracción de √Z deja probabilidad de superar K N en alguna etiqueta a lo sumo

    m ρ^B + m / ((1−ρ)K N).

Como m≤2N, basta elegir primero K grande y luego C₁ grande para hacerla inferior a 1/4. Todas las condiciones son compatibles por unión. Con E=⌈4u⌉, la desigualdad 2xy≤x²+y² da E≤g/m+C₃m²+C₃L, usando B=C₁(g+L). Dado m≤C₀ N^(1/3), se obtiene (1). Se elimina una etiqueta del par. Se pueden conservar otras duplicadas para reducir m de una en una.

## Suma de los costes

Ponga f(m)=máx(0,2m−3). Para m≥3,

    f(m) A − f(m−1)(A+g) = 2A − (2m−5)g ≥ 3g.

Como f(m−1)E≤2g+2mF, queda g+f(m−1)A'≤f(m)A+2mF. Para m=2 basta g≤A. Por inducción desde los valores iniciales m₀,A₀ del segundo tramo,

    Σ g ≤ f(m₀) A₀ + 2m₀² F = O(N^(4/3)).

[PresupuestoPotencia](PresupuestoPotencia.lean) comprueba esta desigualdad para todo plan que cumpla (1) y la elección de g. Al sumar también los m₀−1 términos L, el coste total sigue siendo O(N^(4/3)). La existencia de palabras en cada etapa da una sola clase binaria que fuerza la reunión.

## Volver a las alturas

En cada [clase de alturas](BLOQUES_POTENCIA.md#períodos-y-separación-de-los-pesos) tome H=2^k+d con d=0,1,2,3. Para k≥C(R+1)^(4/3) se tiene H≥R y también H≥b en enteros porque b≤2^R. Los sitios después de h=H+4j pasos tienen forma aᵢ+3^(qᵢ−q₋) v con v=3^q₋ 9^j w(h). Las aᵢ están en 1,2 y la amplitud D es ≤2R+2. El residuo r de v módulo ocho es fijo dentro de cada clase. Al recorrer j, v cubre todos los residuos de esa clase a precisión k. La cota para la familia completa permite fijar l≤k bits de v que reúnen los sitios, aumentando C si hace falta. La reunión persiste hasta el paso h+k. Esto demuestra la afirmación para ambas filas.

La prueba no necesita simular el muestreo sesgado para decidir si una altura concreta sirve. El sesgo permite demostrar existencia entre residuos, y la frecuencia de alturas se sigue midiendo bajo la ley uniforme.

La [extensión a listas con centros grandes](NUEVAS_MARCAS.md#extensión-de-la-prueba-por-bits) aplica esta suma a descensos de Mersenne sin hipótesis de llegada.

## Comprobación independiente

El [control finito](control_reunion_potencias.py) usa una semilla fija y 24(g+L) pasos por intento. Son parámetros de ensayo. Para D=0,1,2,4,8,16,32 y los ocho residuos r reconstruye la palabra, comprueba el presupuesto y vuelve a iterar directamente todos los sitios con dos representantes de la misma clase. Los 56 casos pasan. La [evidencia](evidencia_reunion_potencias.txt) recoge las longitudes obtenidas, sin pretensión de minimalidad. [Reproducción](comprobar_ocho.sh).
