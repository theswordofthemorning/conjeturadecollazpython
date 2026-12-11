# Cigarras. Tasa exacta del primer menor equilibrado y de los momentos inversos

Sean Nₕ el tamaño de la clase de fusión a plazo h y J⁻ la primera fecha en que el candidato se sincroniza con cualquier entero menor al mismo paso y peso. Sea H(b)=−b ln b−(1−b)ln(1−b) y b₀ la solución interior de H(b₀)=b₀ ln3. En bits justos se obtiene, usando la dimensión de entropía de las leyes de Syracuse inclinadas,

    lim P(J⁻>h)^(1/h) = 3^b₀/2 = 0,9762918832… ,       b₀=0,6090897679… .

Condicionando a J⁻>h, Sₕ/h converge en probabilidad a b₀, con error exponencial para toda desviación fija. En particular el candidato típico de esta población ya ha descendido, pues b₀<ln2/ln3. Bajo el teorema de Weaver para todos los visitantes y la cota de palabras sin descenso, la fracción de los supervivientes equilibrados que aún no descendió es (ρ/θ)^(h+o(h)), donde ρ=exp H(ln2/ln3)/2 y θ=3^b₀/2. [Weaver, teorema 1 y §2](https://rstation.ai/problems/collatz/papers/178/v1).

## El insumo de entropía y las clases finitas

A cada longitud h y peso s corresponden clases de llegada módulo 3ˢ, de multiplicidades nₕ,ₛ,ᵣ. El [cotejo por palabras y enteros](CLASE_COMPLETA_DE_FUSION.md) muestra que Nₕ es la multiplicidad de la clase de la palabra elegida. Considérese una probabilidad auxiliar b de bit impar, 0<b<1, y léanse los h bits en orden inverso (desde la llegada). El orden invertido conserva la ley producto de una palabra finita. Si tᵢ es la fecha del i-ésimo impar inverso, el residuo normalizado hasta s impares es la reducción módulo 3ˢ de Y=Σᵢ 3^(i−1)2^(−tᵢ). Las separaciones tᵢ−tᵢ₋₁ son geométricas de parámetro b. Para la ley de Y usamos la fórmula de dimensión de entropía

    lim H(Y mod 3ʳ)/r = min(ln3, H(b)/b).

Se trata de entropía de Shannon en logaritmos naturales. [Leen, *Tilted 3-adic Syracuse laws*](https://doi.org/10.5281/zenodo.23268832). [Weaver, ecuaciones (1)–(2) y tratamiento del parámetro crítico](https://rstation.ai/problems/collatz/papers/135/v1).

Sea Cₕ=(Sₕ,Y mod 3^Sₕ) la etiqueta de la clase. Condicionando a Cₕ cada palabra de esa clase es equiprobable. Por la regla de cadena,

    E_b ln Nₕ = h H(b)−H(Cₕ).

Para r=⌊(b−ε)h⌋ con 0<ε<b, Cₕ determina Y mod 3ʳ en Sₕ≥r. En las demás palabras quedan a lo sumo r ln3 unidades de entropía condicional y su probabilidad es exponencialmente pequeña. De ahí H(Cₕ)≥H(Y mod 3ʳ)−o(h). Por arriba H(Cₕ)≤min(hH(b), ln(h+1)+hb ln3). Al dividir por h y luego hacer ε↓0 resulta el límite exacto

    lim E_b[ln Nₕ]/h = (H(b)−b ln3)₊.

Esto usa la dimensión para una sucesión de impares, trasladada aquí al plazo físico fijo h.

## Todos los momentos entre menos uno y cero

Para −1≤p≤0 defina Λ(p)=lim h⁻¹ ln E[Nₕᵖ] en la ley justa. La [concatenación](TASAS_DE_LAS_CLASES.md) daba existencia sin identificar este valor. Se obtiene ahora

    Λ(p) = max_{0≤b≤1} [H(b)−ln2 + p(H(b)−b ln3)₊].

En efecto para q=1+p, las sumas Σᵣ nᵠ a peso s están acotadas por binom(h,s) y por 3^[s(1−q)] binom(h,s)^q por concavidad; en q=0 se cuentan sólo las clases ocupadas. La estimación binom(h,s)≤exp(hH(s/h)), la suma en s y el factor 2^(−h) dan el máximo superior. En sentido inverso, cambie de la ley justa a la de b. El logaritmo del promedio de exp[p ln Nₕ−h ln2−Sₕ ln b−(h−Sₕ)ln(1−b)] bajo b está acotado inferiormente por la media del exponente. Aplicando la sección anterior y tomando el supremo se obtiene la igualdad. Los extremos b=0,1 se recuperan por continuidad.

Ponga a₀=ln(b₀/(1−b₀))/ln3 y p₀=−a₀/(1+a₀). Para −1≤p≤p₀ la tasa Λ(p) es constante e igual a H(b₀)−ln2. Para p₀<p≤0 es

    Λ(p) = (1+p) ln[1+3^(−p/(1+p))]−ln2.

A la derecha de b₀ el máximo es H(b₀)−ln2 porque b₀>1/2. A la izquierda se maximiza (1+p)H(b)−p b ln3; su máximo interior tiene b/(1−b)=3^(−p/(1+p)). El extremo p=−1 da la tasa anunciada por P(J⁻>h)=E[1/Nₕ]. A peso s esta probabilidad aporta Kₕ,ₛ/2ʰ con Kₕ,ₛ≤min(3ˢ,binom(h,s)). Fuera de cualquier entorno de b₀ la tasa superior es estrictamente menor, lo que prueba la concentración condicionada. El cálculo deja pendiente el factor subexponencial de P(J⁻>h) y el valor exacto del momento de orden positivo uno.

## Mismo peso con reloj libre

A plazo h, permita que el vecino alcance Tʰ(m) con los mismos s impares en **cualquier** número de pasos. Esto incluye toda visita a un sitio anterior con igualdad de pesos, por propagación hasta h. Para h fijo y m grande, i<h implica menor origen siempre que la palabra sea legal, pues su pendiente 3ˢ/2ⁱ es estrictamente mayor. En i=h manda el rango entre los aditivos. En i>h no hay origen menor para m>2^(h+1): el aditivo dividido por 2ⁱ es ≤(3/2)ˢ−1 (para un mismo s se maximiza colocando los impares al final). Así el origen es al menos 2^(i−h)(m−2^(h−s)). Los relojes se han tratado sin tope.

En los residuos normalizados 2^(−h)B módulo 3ˢ, los soportes de todas las palabras de longitud h−1 están dentro de los de longitud h al anteponer un par. Así el número de palabras sin ningún menor a peso igual y reloj libre es exactamente Kₕ−Kₕ₋₁: para cada clase nueva sobrevive sólo su mayor aditivo. Dividiendo por 2ʰ, su probabilidad qₕ cumple pₕ=qₕ+pₕ₋₁/2 donde pₕ=P(J⁻>h). También qₕ decrece porque una llegada con pesos iguales persiste. Como θ>1/2, resulta qₕ^(1/h)→θ. Para verlo, si qₕ≤(θ−ε)ʰ en una subsucesión, itere la identidad hasta h+k, k=⌊ηh⌋, obteniendo pₕ₊ₖ≤2qₕ+2^(−k)pₕ. Para η>0 suficientemente pequeño, ambos términos tienen tasa en h+k menor que θ, una contradicción. La [minimización a profundidad acelerada prescrita de Mahler](https://rstation.ai/problems/collatz/papers/148/v1) es un antecedente sobre esa restricción de peso.

[Censo de soportes nuevos y cotejo de la fórmula variacional](cotejar_exponente_menor.py) · [Evidencia](evidencia_exponente_menor.txt).

## La misma tasa en los dos conteos de imágenes

Sea Fₕ(a) el número de pares distintos (Tʰ(x),Sₕ(x)) para los 2ʰ enteros consecutivos desde a≥0. Los preprints de las sucesiones definen A(h)=Fₕ(0) y M(h)=maxₐ Fₕ(a). Para cada h≥0 y cada a,

    A(h) = 2ʰ P(J⁻>h),       A(h) ≤ Fₕ(a) ≤ 2A(h).

En la probabilidad se elige una clase binaria uniforme y se permiten desplazamientos enteros hacia abajo, a igual reloj e igual peso. A h fijo se obtiene la misma ley en densidad natural de semillas positivas.

En efecto, para la palabra w de peso s que empieza en el representante 0≤x<2ʰ se cumple 2ʰy=3ˢx+B_w. En ese bloque 0≤y<3ˢ. Por tanto y es exactamente el representante reducido de 2⁻ʰB_w módulo 3ˢ, incluso en s=0, donde y=0. A peso fijo hay tantas llegadas distintas como residuos de aditivos ocupados. Sumando en s se obtiene A(h)=Kₕ, y cada una de esas clases tiene exactamente una palabra sin desplazamiento negativo a igual peso y reloj. [Cota del representante](../../papers/cosecha_20261210/oeis/bloque-inicial.tex) · [Identidad de supervivencia](TASAS_DE_LAS_CLASES.md#la-supervivencia-es-la-fracción-de-clases).

Un traslado de la semilla en u2ʰ añade u3ˢ al destino y conserva s. Un intervalo de longitud 2ʰ contiene todos los residuos binarios una vez, así que sus etiquetas reducidas módulo 3ˢ realizan las A(h) clases. Además toca a lo sumo dos bloques alineados y cada bloque aporta a lo sumo A(h) etiquetas. La fórmula de cortes del segundo preprint cuenta exactamente cuáles se desdoblan. [Prueba de los cortes](../../papers/cosecha_20261210/oeis/maximo-traslaciones.tex).

Tomando raíces h-ésimas y usando la tasa de esta ficha, **A(h) y M(h) tienen la misma base de crecimiento 3^b₀ = 1,9525837664…**. Más aún, Fₕ(a)^(1/h) tiende a esa base uniformemente en a≥0. Esto determina la tasa exponencial y deja abierto el tamaño relativo del exceso M(h)−A(h). El paso analítico usa el teorema C de Leen sobre dimensión de entropía. La correspondencia y el límite tienen prueba escrita. Los lemas Lean de Cigarras verifican la igualdad afín de fusión y la concatenación. [Leen](https://doi.org/10.5281/zenodo.23268832) · [Weaver, ley crítica](https://rstation.ai/problems/collatz/papers/135/v1) · [Weaver, compresión a otro reloj](https://rstation.ai/problems/collatz/papers/28/v3).

Como control finito se recorrieron las palabras binarias de cada longitud h=0,…,20 desde B=0. Al añadir el bit e en posición i se actualiza B a 3ᵉB+e2ⁱ. El número de pares distintos (s,B mod 3ˢ) coincidió en los 21 índices con A(h) del [archivo de términos](../../papers/cosecha_20261210/oeis/terminos.txt). Hasta h=8 se recorrieron también físicamente todos los restos del comienzo del intervalo. En cada nivel los extremos fueron A(h) y M(h). En h=3 valen 7 y 8, y en h=20 la tabla da 246912 y 246924.
