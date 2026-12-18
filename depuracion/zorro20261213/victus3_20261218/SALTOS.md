# Cigarras y Vicuñas · Por qué el perfil del plazo oscila

18 de diciembre de 2026 · [Perfil de los padres](PERFIL.md) · [Renovación](RENOVACION.md)

Se mantienen el mapa T, las densidades y los símbolos de [Perfil](PERFIL.md). En particular la ley inclinada de las letras da probabilidad α=log₃ 2 al paso impar y p=1−α al par. S y R miden el logaritmo en base tres de la ganancia, en orden hacia delante y desde el final respectivamente.

**Conclusión.** Para e=1,3 la función Bₑ de [Perfil](PERFIL.md#2-dos-factores-con-definiciones-independientes) es la distribución acumulada de una medida localmente finita y puramente atómica en [0,∞). Todas las posiciones de sus átomos tienen la forma

    l−αd,    l entero, d entero ≥0.

En consecuencia el perfil Φₑ tiene saltos. El cociente dₑ(a,t)/F(t) **no converge** para ninguno de los 6800 padres, aunque al comparar dos padres a la misma fecha sí hay un cociente límite de sus densidades. Damos una prueba escrita.

## 1. Una medida para leer la palabra hacia atrás

En [Renovación](RENOVACION.md) se definieron V⁺ y V⁻. La medida que da V⁺ es también la suma de las leyes de alturas de los máximos estrictos sucesivos del paseo S, incluida la masa inicial en cero. En efecto, al invertir el orden de los n pasos, el suceso de máximo estricto en n se convierte en positividad estricta de todos los prefijos. Por independencia después de la primera altura de récord que excede u≥0,

    V⁺(u+b)−V⁺(u) ≤ V⁺(b),     b≥0.                                (1)

Análogamente para V⁻. Más precisamente, si μ₊,μ₋ son las medias de las alturas estrictamente positivas de los primeros récords del paseo y de su opuesto, entonces

    u < μ₊V⁺(u) ≤ u+1−α,       u < μ₋V⁻(u) ≤ u+α.                 (2)

El primer récord ocurre casi seguramente por la cota de supervivencia O((n+1)^(−1/2)) de [Puentes](PUENTES.md#2-cuántas-palabras-de-partida-hay) en el paseo opuesto. Las alturas adicionales son independientes de la misma ley por la propiedad de Markov y están acotadas por el máximo salto positivo. El número esperado de récords anteriores al primer exceso de u, contando el inicial, es V⁺(u), que es finito. Al sumar la esperanza de cada incremento hasta ese exceso se obtiene la primera mitad de (2), y lo mismo en el paseo opuesto.

En sucesiones infinitas de letras leídas hacia atrás definir para M≥0 la medida finita ν_M por sus masas en cilindros de longitud L,

    Pα(palabra) 1_{máx_{0≤i≤L} Rᵢ≤M} V⁺(M−R_L).

Son compatibles por la propiedad armónica de V⁺. La masa total es V⁺(M). Si 0≤x≤M, la restricción de ν_M a sup Rᵢ≤x es ν_x. Para comprobarlo, en cualquier cilindro inicial imponer la restricción hasta L y comparar las dos fórmulas. Por (1) el error es a lo sumo V⁺(M−x) por la probabilidad inclinada de mantenerse bajo x hasta L. Ésta tiende a cero al crecer L.

Se tiene

    ∫ 3^Rᵢ dν_M ≪_M (i+1)^(−3/2).

En efecto, para la altura final u=M−Rᵢ usar (1) de Renovación con la marcha opuesta, multiplicar por V⁺(u)3^(M−u) y sumar sobre la malla de paso uno. Así ∑ᵢ3^Rᵢ es finita casi seguramente bajo ν_M. También hay infinitas letras impares, porque cada continuación desde un punto fijo por L letras pares tiene masa O_M((1+L)²pᴸ), con constante que puede depender del prefijo fijo.

## 2. El sitio que determinan las letras finales

Para las primeras K letras en orden inverso, dadas la vuelta para aplicarlas hacia delante, escribir W_K(n)=(3ˡn+e_K)/2ᴷ. Hay l impares en esas K letras. Los números

    Z_K = e_K/2ᴷ = (1/2) ∑_{i=1}^K 1_{letra i impar} 3^R_{i−1}

tienen dos lecturas. Como números reales son no decrecientes y su límite Z_∞ es finito casi seguramente. Como restos ternarios dan un sitio z compatible a todas las precisiones, pues la siguiente corrección después de l impares es divisible por 3ˡ. En particular z es unidad. Basta manejar ese sistema de congruencias, sin suponer que z sea un entero positivo.

Formar también los sitios y_δ con c=z mod 3 como en [Separación](SEPARACION.md#1-el-ensayo). Llamar G_δ al supremo de las ganancias de las inversiones finitas legales en y_δ, incluida la vacía. Las K letras originales se pueden invertir en z con ganancia 3^R_K. Por tanto G₀≥sup_K 3^R_K.

## 3. Casi seguramente los tres supremos son máximos finitos

Fijar Q y trabajar en Z_∞≤Q. Dada una inversión de l≥1 impares y d pasos en uno de los tres sitios, la legalidad exige uno de a lo sumo seis restos de z módulo 3ˡ. Es el argumento de [Puentes, §3](PUENTES.md#3-veto-simultáneo-en-el-centro-y-en-la-derecha). En las letras originales leídas hacia atrás, detenerse justo en el impar l. Si esto sucede en la posición K, entonces R_K=l−αK≤M y e_K≤Q2ᴷ. El resto de z fija e_K módulo 3ˡ y el término determina la palabra a longitud y peso fijos. Por lo tanto, para cada K hay a lo sumo

    6(1+Q 2ᴷ/3ˡ) ≪_{Q,M} 3^(−R_K)

palabras posibles. Cada una recibe masa ν_M a lo sumo C(1+M−R_K)²αˡp^(K−l). Si la inversión propuesta tiene altura h=l−αd, al dividir por su probabilidad inclinada αˡp^(d−l) y sumar en K se obtiene el mayorante

    C_{Q,M} ∑_{R_K≤M} (1+M−R_K)² 3^(−R_K) p^((h−R_K)/α)
        ≤ C′_{Q,M} p^(h/α).                                      (3)

La suma se toma con R_K=l−αK. Es una serie geométrica con factor polinómico, pues 3^α p=2p<1. En el lado izquierdo se han olvidado posibles condiciones de una cifra adicional, lo que sólo aumenta la cota.

Para cualquier H>0, considerar palabras que cruzan H por primera vez en su último paso. Su probabilidad inclinada total es ≤1 porque se trata de prefijos disjuntos, con lectura desde el sitio. Por (3), la masa en Z_∞≤Q donde alguna inversión excede la altura H es ≪_{Q,M}p^(H/α). Hacer H→∞ y después aumentar Q. Esto prueba que los tres supremos son finitos casi seguramente.

Fijar ahora H entero y considerar todas las inversiones cuyas alturas parciales son ≤H y cuya altura final es ≥0. A largo d, su probabilidad inclinada conjunta es ≪_H(d+1)^(−3/2) por la cota de puente del paseo reflejado, pues el extremo está en un intervalo acotado. En (3) se puede usar el factor 1 para h≥0. La suma en d converge. En Z_∞≤Q sólo hay un número finito de esas inversiones para casi todo camino bajo ν_M. Tomar la unión sobre Q,H enteros y usar la finitud de los supremos. La palabra vacía basta si ninguna otra tiene ganancia ≥1. Esto prueba la afirmación.

## 4. La parte por saltos y la fase

Definir los dos umbrales aleatorios

    W₁ = log₃ G₀,
    W₃ = max(W₁, min(1+log₃ G₋, −1+log₃ G₊)).

Se usan los máximos del apartado 3. Para 0≤x≤M se cumple

    Bₑ(x)=ν_M(Wₑ≤x).

En efecto, los ensayos sucesivos al prolongar el sufijo en Bₑ(L,x) convergen al ensayo de todas las inversiones porque la cantidad de impares crece a infinito. El límite es primero la masa bajo ν_x. Como Wₑ domina el máximo de las alturas Rᵢ, la identidad de restricción del apartado 1 permite usar ν_M. Estas distribuciones son compatibles sobre todos los intervalos acotados. La elección de máximos finitos y la forma de cada ganancia demuestran que son puramente atómicas con el soporte indicado.

Por [Perfil, §4](PERFIL.md#4-positividad-y-fechas-individuales), Bₑ no es idénticamente nula para e=1,3. En una fase interior θ el salto de Φₑ es

    ∑_{j≥0} β^(θ+j) [Bₑ(θ+j)−Bₑ((θ+j)−)],

donde el signo menos tras el paréntesis indica límite por la izquierda. En θ=0 vale la misma expresión con Bₑ(0−)=0 y límite desde 1 por periodicidad. Se puede pasar al límite por la cola uniforme en j. Como los sumandos son no negativos y existe algún átomo, hay al menos una fase con salto positivo. La sucesión θₜ=⌈αt⌉−αt se aproxima a cualquier fase desde ambos lados. El resultado se sigue de (1) de Perfil y A(a)>0.

## 5. El factor del padre como pérdida media de altura

Hay una fórmula simétrica útil para interpretar el primer factor de Perfil. Condicionar los bits inclinados al prefijo del padre y mantener independiente el parámetro ternario. Poner τ igual a la primera fecha ≥16 de visita al centro. Si ya había reunión se da τ=16. Es un tiempo de parada con los residuos ternarios revelados al principio. Es finito casi seguramente por la cota de supervivencia de la marcha. Con sₐ=w₁₆(a)−16α y qₐ=2¹⁶ α^w₁₆(a) p^(16−w₁₆(a)),

    μ₋ A(a) = qₐ [sₐ − E(S_τ | prefijo de a)].

En efecto, S_τ≥−α, pues hasta la fecha anterior a una parada tardía el precio es al menos uno. La parada de la martingala S en mín(τ,L) da

    E[S_L 1_{τ>L}] = sₐ − E[S_τ 1_{τ≤L}].

La esperanza se toma con el prefijo fijado. El miembro izquierdo es no negativo. Así S_τ tiene parte positiva integrable y se puede pasar al límite a la derecha. Por (2) el izquierdo difiere de μ₋ A_L(a)/qₐ en a lo sumo α P(τ>L), que tiende a cero. La identidad mide el aporte de las decisiones tempranas en el **modelo de restos con sesgo**. No expresa una esperanza sobre orígenes naturales uniformes.
