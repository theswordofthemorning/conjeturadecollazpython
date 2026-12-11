# Vicuñas. La antepasada mínima de un entero en una octava

Elija y uniforme entre los enteros de [X,2X), X entero. Use el atajo T y permita cualquier número de pasos j≥0. Sea a(y) el menor entero positivo cuya órbita visita y, F(y)=y/a(y), J la primera fecha de tal visita desde a(y), y C_K(y) el número de **orígenes distintos** u<y/K que llegan a y. La identidad permite definir a(y) para todo y. Sean K=K(X)→∞ con K≤X^(1/250). Entonces

    #{y∈[X,2X): a(y)<y/K} ∼ c X/K².

La constante c es la misma de la [cola del máximo de ganancia](COLA_EXACTA_GANANCIA.md). Dado a(y)<y/K, el cociente F/K, el reloj J y el conteo C_K tienen los [límites conjuntos](LEY_DEL_NUMERO_DE_RAMAS.md) de las raíces ternarias: exceso Pareto de índice dos, reloj gaussiano centrado en ln K/μ con desviación σ√(ln K)/μ^(3/2), y un número finito de antepasadas cuyo límite tiene media 1/(2μc) y segundo momento infinito. La normal es independiente de las otras dos marcas. Se traslada asimismo el [perfil de precisión](PRECISION_DE_LAS_RAICES_ALTAS.md) en variación total para los residuos de y. Las afirmaciones de momentos describen la distribución límite; esta comparación de leyes no hace pasar las medias de los conteos físicos sin truncarlos.

Los antecedentes para ordenar las antepasadas físicas por ganancia y aditivo, y para eliminar relojes largos mediante la imagen de un intervalo, incluyen [Weaver, 179, §7](https://rstation.ai/problems/collatz/papers/179/v1) y [Lean Assurance Lab, 229, §5](https://rstation.ai/problems/collatz/papers/229/v1).

## Acoplar los dos árboles hasta un plazo suficiente

Tome h=⌊(log₂X)/3⌋ y descarte los blancos que reciben a tiempo ≥h una visita desde [1,2X]. Por la [cota de imagen pequeña](../revision20261209/VISITAS_SIN_TOPE.md#cuántos-puntos-pueden-recibir-visitas-tardías), su fracción en la octava es

    O((h+1)[qʰ+((3/2)ʰ+1)/X]),           q=981/1000.

Aquí se descartan todos los relojes largos a la vez, sin hipótesis de convergencia. La legalidad y las ganancias de todas las palabras de longitud ≤h en y dependen únicamente de y módulo 3ʰ. Esas mismas ramas inversas son preimágenes enteras positivas: desde y≥1 se duplica o se toma (2y−1)/3 en la clase 2 módulo 3. El residuo del entero elegido en la octava dista O(3ʰ/X) de Haar en variación total. Ello acopla simultáneamente todas las palabras cortas y cualquier precisión ternaria r≤h del blanco.

En la raíz Haar, la proporción que admite alguna palabra de longitud ≥h y ganancia >K/2 es O(K^(−3/2)βʰ), con β=(1+√3)/(2√2), por la suma de los momentos de ganancia de orden 3/2. Los tres errores son o(K^(−2)) en el rango fijado. Por ejemplo, 3ʰ≤X^(2/3), (3/2)ʰ≤X^(1/3) y qʰ=O(X^(−1/110)), pues q^110<1/8. Para el otro término β<49/50 y (49/50)^110<1/8 bastan; h se ha elegido con logaritmo de base dos. También r=x/d+O(√x)≤h en este rango para X grande: 1/(250d)<1/(3 ln2). En estas cotas importa que el error se compare con la fracción excepcional K^(−2).

## Pasar de ganancia a orígenes enteros y atender los empates

Para un camino corto desde u hasta y escriba y=g u+Z con 0≤Z≤(3/2)ʰ. Sea ε_X=(3/2)ʰ/X. El cociente físico y/u está entre g y g/(1−ε_X). En una raíz buena, cualquier visita con y/u>K parte de u≤2X y se cuenta entre las palabras cortas. Dos visitas desde el mismo origen implicarían que y es periódica y tendría visitas desde sí misma a tiempos arbitrarios; esos blancos ya fueron descartados.

Cada ganancia corta es un múltiplo entero de 2^(−h). El error absoluto al usar y/u en su lugar es ≤(3/2)ʰ ε_X/(1−ε_X)=o(2^(−h)), pues (9/2)ʰ/X→0 por 9/2<8. Por tanto el orden entre ganancias distintas es el físico. Los empates en ganancia implican igual reloj e igual peso, por factorización. El menor origen escoge un camino del máximo, con fecha determinada aun en caso de empate. Los posibles rivales con origen mayor que 2X tienen y/u≤1 y no pueden decidir esta selección en la cola alta.

Un conteo físico distinto del de ganancias exige una palabra con K(1−ε_X)<g≤K. El total Haar esperado de tales palabras es E M_(K(1−ε_X))−E M_K=o(K^(−2)), incluso si K coincide exactamente con una ganancia. Esto usa el [equivalente de la media en ambos umbrales](CUANTAS_RAMAS_SUPERAN_EL_UMBRAL.md#las-dos-medias-de-renovación), con el mismo coeficiente. Por Markov y el acoplamiento del árbol corto, salvo masa o(K⁻²) los dos conteos son iguales y ambos sucesos condicionantes coinciden. En su intersección, J coincide con el reloj del máximo y F/G→1 uniformemente. La transferencia en distribución y la de la ley del residuo en variación total se deducen normalizando por π(G>K)∼c/K². En cualquier precisión más alta que la ventana gaussiana, la cota inferior de distancia uno sigue por proyección a una precisión que esté dentro de h.

[Cotejo directo por orígenes, por ramas inversas y por márgenes racionales](cotejar_minima_octavas.py) · [Evidencia](evidencia_minima_octavas.txt).
