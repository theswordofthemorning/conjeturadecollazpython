# Vicuñas. Calcular el máximo inverso de cualquier residuo con un número polinómico de pruebas

Dados s≥0 y x módulo 3ˢ, Mₛ(x) es la mayor ganancia 3ʳ/2ʰ de una palabra inversa legal con r≤s impares. Incluimos la palabra vacía, de ganancia uno. El algoritmo devuelve Mₛ y **todas las palabras que lo alcanzan** con O((s+1)³) pruebas de un aditivo entero. Para una fracción fija 0<α≤1, también enumera todas las palabras con ganancia ≥αMₛ dentro del mismo orden. Se cuentan palabras con sus relojes, incluso si dos de ellas llevan al mismo entero. El coste corresponde a un solo residuo de s trits. La cota sobre r admite cualquier cantidad de pasos pares.

## Qué se prueba para cada reloj y cada peso

Una palabra directa de h pasos con salidas impares en 0≤p₀<…<pᵣ₋₁<h tiene

    2ʰ Tʰ(n) = 3ʳ n + B,       B = Σᵢ 3^(r−1−i) 2^pᵢ.

Su reverso es legal en x exactamente si B≡2ʰx mod 3ʳ. En efecto, los pasos inversos dobles siempre son legales y en un paso impar se requiere que el numerador se divida por tres. La congruencia final implica las intermedias por reducción sucesiva módulo tres, o bien se verifica que el entero (2ʰx−B)/3ʳ tiene las paridades prescritas. Para un B dado, la primera posición es v₂(B). Se resta su monomio y se recuperan sucesivamente las demás posiciones de la misma manera. Se exige que queden en orden estricto, sean menores que h y que el resto final sea cero. Para r=0 sólo se admite B=0.

Al leer la palabra desde el blanco hacia atrás, sea Gᵢ la ganancia acumulada tras i pasos, y G la final. Entonces

    3B/2ʰ = Σ Gᵢ,

sumando sólo cuando el nuevo paso inverso toma el padre impar. Al añadir un paso inverso par el nuevo aditivo es 2B y el denominador se duplica. En uno impar el nuevo aditivo es 2B+3ʳ y se añade exactamente la nueva ganancia a 3B/2ʰ. De ahí la identidad, incluida la palabra vacía.

Todos esos prefijos son legales con peso ≤s, por lo que Gᵢ≤Mₛ. Si G≥αMₛ, resulta **3αB≤r·3ʳ**. Para cada par (h,r) los únicos aditivos que se deben probar son, por tanto,

    B = (2ʰx mod 3ʳ) + k·3ʳ,       0 ≤ B ≤ r·3ʳ/(3α).

Hay a lo sumo ⌊r/(3α)⌋+1. Esta separación evita expandir el árbol inverso. Ningún supuesto sobre el comportamiento de las órbitas enteras entra en el argumento.

## Las dos pasadas

Para la primera se fija α=1 y se consideran las ganancias ≥1, pues la palabra vacía asegura Mₛ≥1. El máximo existe. Una palabra con tal ganancia tiene r≤h≤r log₂3, y son finitas. Todas las maximizadoras satisfacen la cota del aditivo con α=1. Cada palabra que supera la prueba es legal, así que el mayor valor recuperado es exactamente Mₛ, aunque también se hayan aceptado algunas palabras de menor ganancia. Dado Mₛ, en la segunda pasada se comprueban las ganancias ≥αMₛ con la cota de B correspondiente. Esto incluye los empates, los bordes del intervalo y, a umbrales bajos, los relojes puramente pares.

Los pares (h,r) en la primera pasada son O((s+1)²). Cada prueba de B requiere a lo sumo s recuperaciones de monomios sobre enteros de O(s+log(s+2)) bits. Por ejemplo, O((s+1)⁵) operaciones de bit bastan con aritmética elemental, dadas las potencias y los residuos sucesivos por duplicación. Para α fijo se mantiene el orden. Si α varía, h puede crecer además en log₂(1/α) y el número de candidatos por par aumenta como 1/α. A ganancia máxima la factorización fija h y r; así, un máximo de peso r tiene **a lo sumo ⌊r/3⌋+1 palabras empatadas** para cualquier residuo.

## Qué dice el cálculo sobre el árbol completo

Para un blanco con dígitos ternarios uniformes, la probabilidad de que se omita un máximo o una palabra maximizadora del árbol sin tope es ≤θ^(s+1)/(1−θ), con θ=√3/(2^(3/2)−1)<1. Una nueva maximizadora no termina en una duplicación inversa, que reduciría la ganancia de su prefijo. Descomponga la palabra en r tramos de e≥1 pasos que terminan en un padre impar. Cada palabra tiene medida de legalidad 3⁻ʳ. La esperanza de la suma de G^(3/2) a grado r es

    [3^(1/2) Σₑ≥₁ 2^(−3e/2)]ʳ = θʳ.

El máximo siempre es ≥1. Una palabra omitida que pudiera decidirlo contribuye al menos uno, y se suma sobre r>s. Para s=0 la cota se puede truncar en uno. El mismo argumento de unión y la sumabilidad dan existencia del máximo completo casi seguramente. La garantía probabilística promedia sobre x; la recuperación de Mₛ es exacta para cada residuo. [Cota de cruce y ley del máximo completo](COLA_EXACTA_GANANCIA.md).

## Cotejos

Se compararon todas las palabras devueltas con árboles independientes en todos los residuos de grados 0 a 7, para α=1 y 1/2. En x≡−2⁻⁹⁰ mod 3¹⁵¹ el máximo es 27/8 y existen 63 palabras con ganancia ≥27/128. De ellas, doce alcanzan o superan la pendiente 3¹⁵¹/2²⁴⁰. Esto reproduce por otra vía el cálculo para el [primer descenso de la rampa de 150](SALTO_DE_UNO_A_ONCE.md).

[Verificador paramétrico](cotejar_maximo_inverso.py) y [salida](evidencia_maximo_inverso.txt). [Lean](VicunasAditivoMaximo.lean) prueba para toda palabra la identidad del aditivo, la suma acotada de ganancias y la desigualdad 3αB≤r·3ʳ, bajo las hipótesis de ganancia indicadas. La enumeración de residuos, la complejidad y la afirmación en medida tienen prueba escrita.

La [actualización por grados](MAXIMO_INVERSO_POR_GRADOS.md) reduce el cálculo a un solo reloj posible por cada nuevo trit.

La [ley del presupuesto de impares](PRESUPUESTO_DE_LAS_ANTEPASADAS.md) da el orden a ambos lados del error Haar π(M∞>Mₛ) y su interpretación para antepasadas enteras.
