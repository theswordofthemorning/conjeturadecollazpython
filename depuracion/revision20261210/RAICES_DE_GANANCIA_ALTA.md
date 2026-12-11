# Vicuñas. Dónde están las raíces de ganancia alta y cuánto comparten sus ramas

Elija una raíz y uniforme en ℤ₃ condicionada a G(y)>K, donde G es el máximo de 3ˢ/2ʲ en su árbol inverso. Al crecer K, las raíces convergen en ley a la variable de Syracuse ternaria con separaciones geométricas de parámetro 3/4. En el árbol, todas las palabras de ganancia >K comparten un prefijo largo: el número de pasos entre el final de ese prefijo común y la más larga de las palabras es acotado en probabilidad, uniformemente para K grande. Los relojes del primer cruce y del máximo tienen el mismo límite gaussiano.

## Las ramas que superan el umbral

Use μ=(3/4)ln3−ln2 y la notación de la [cola exacta](COLA_EXACTA_GANANCIA.md). Sea b(x)=exp(2x)π(A>exp x,B>exp x), con A,B los dos máximos de las ramas. Su suma de supremos en celdas enteras es finita. Si dos palabras de ganancia >K divergen tras un prefijo w de longitud n y ganancia g, ambas ramas del nuevo nodo admiten un factor >K/g. El prefijo ocupa una sola clase de medida 3^(−s) y deja raíz Haar fresca. Multiplicando por K² la cota por unión sobre los nodos con ln(K/g)>M resulta

    Σₙ E_{3/4}[b(ln K−Sₙ) 1_{ln K−Sₙ>M}],

donde Sₙ es la suma de los logaritmos de los factores en la ley sesgada. La [cota uniforme de ocupación de una celda](COLA_EXACTA_GANANCIA.md#longitud-del-máximo-y-exceso-sobre-el-umbral) la acota por C veces la suma de supremos de b desde M−1. Tiende a cero al hacer M grande, uniformemente en K. Para el borde de igualdad se puede empezar la suma en M−1. Como K²π(G>K)→c>0, lo mismo vale en probabilidad condicional. Así, salvo ese error, todos los caminos que superan K han de seguir la misma rama hasta el primer cruce de K exp(−M) inclusive.

Para M fijo, controle cuánto se prolongan después. Las palabras de primer cruce del umbral menor en lectura inversa son prefijos disjuntos en el espacio de bits. En su raíz nueva, una continuación que supere K debe ganar al menos (2/3)exp M. La suma de medidas de las palabras legales de longitud j que ganan al menos u>0 es ≤u^(−3/2)βʲ, con β=(1+√3)/(2√2)<1, porque la suma de 3^(−s)g^(3/2) en todas las palabras es βʲ. Las clases de los prefijos del primer cruce tienen suma con multiplicidad ≤exp(2M)/K². Así, al condicionar a G>K, la probabilidad de alguna continuación de más de r pasos es O_M(βʳ). Primero escoja M y después r. Esto demuestra el control del exceso de longitud sobre el prefijo común, también cuando hay más de una palabra maximizadora.

Para x=ln K, t=x/μ, v=σ√x/μ^(3/2), σ=√3 ln3/4, sea Gₕ el máximo permitido hasta h. Que Gₕ>K significa que la palabra más corta que supera K tiene longitud ≤h. Su diferencia con la longitud del máximo es acotada en probabilidad por lo demostrado. De la ley marcada de la cola,

    K² π(G_⌊t+zv⌋>K) → c Φ(z)          para todo z real.

El número total de palabras que superan K es asimismo acotado en media condicional: a cada prefijo del primer cruce de K se suma el número esperado de continuaciones que ganan al menos 2/3, acotado por (3/2)^(3/2)/(1−β). La masa total de los prefijos es ≤K^(−2).

## La posición ternaria y su información local

En la [ley de prefijos del máximo](COLA_EXACTA_GANANCIA.md#qué-rama-sigue-una-raíz-de-ganancia-alta), los primeros m bits inversos tienden a independientes con probabilidad impar p=3/4. Tras r impares en fechas t₁,…,tᵣ, el residuo de la raíz módulo 3ʳ queda fijado como Σᵢ₌₁ʳ 3^(i−1)2^(−tᵢ). Para r fijo escoja m grande: la probabilidad límite de no haber visto r impares es la de una binomial y puede hacerse arbitrariamente pequeña. Se obtiene convergencia débil de las raíces condicionadas a la ley νₚ de esa serie infinita. La raíz límite es independiente del reloj normalizado y del cociente G/K en la ley conjunta límite. La singularidad y dimensión de entropía de esta ley para p=3/4 se conocían. [Leen, teorema C](https://doi.org/10.5281/zenodo.23268832). [Weaver, fórmula (2)](https://rstation.ai/problems/collatz/papers/135/v1).

Hay una aproximación casi segura más precisa en todo p>ln2/ln3 con p<1. Si Y se obtiene de los bits inversos de probabilidad p y Cᵣ(Y) es su clase módulo 3ʳ, entonces

    −ln νₚ(Cᵣ(Y)) = −r ln p − (tᵣ−r)ln(1−p) + O(ln(2+r)).

En efecto, a plazo determinista n y bajo bits sesgados, la multiplicidad Nₙ de la clase de peso y sitio tiene un momento positivo uniformemente acotado. Elija 0<η≤1 pequeño con 2^η(1−p+p/3^η)<1. Para los caminos en orden directo, por la [suma U de pasos pares](DESCENSO_Y_PRIMER_MENOR.md#cambiar-la-probabilidad-de-los-bits) y subaditividad, Eₚ U∞^η≤(1−p)/[1−2^η(1−p+p/3^η)]. Los vecinos mayores sincronizados están acotados por U∞. Por el rango uniforme en la clase, Eₚ Nₙ^η≤C(1+Eₚ U∞^η), pues en una clase de tamaño ≥2 al menos la mitad de sus rangos son ≥un cuarto de su tamaño. Revertir los n bits de la muestra para leer la palabra inversa conserva su ley; se evalúa Nₙ de la palabra directa correspondiente.

En el instante tᵣ del r-ésimo impar inverso, para tᵣ≤Cr la probabilidad de N_{tᵣ}>r^D es ≤Cr·C₁r^(−Dη), al sumar las cotas a cada fecha determinista sin condicionar a la parada. La cola tᵣ>Cr es exponencial para C>1/p. Eligiendo D grande, casi seguramente N_{tᵣ}≤r^D a partir de algún r. Dado el residuo Y mod 3ʳ y la fecha tᵣ, las palabras que terminan allí en su r-ésimo impar son equiprobables. Su número n* es ≤N_{tᵣ}. Además, para tᵣ≤Cr la probabilidad de que la probabilidad condicional de su propia fecha dado el residuo sea <r^(−4) es ≤Cr·r^(−4), sumando en las fechas dentro de cada residuo. Otra aplicación de Borel–Cantelli controla ese factor. Finalmente

    pʳ(1−p)^(tᵣ−r) = νₚ(Cᵣ(Y)) P(tᵣ | Cᵣ(Y))/n*.

Tomando logaritmos se obtiene la aproximación. En particular la dimensión puntual casi segura es H(p)/(p ln3), con H la entropía binaria natural. La información local, centrada por rH(p)/p y dividida por √r·|ln(1−p)|√(1−p)/p, tiende a la normal estándar. También satisface la ley del logaritmo iterado con esa desviación por √(2r ln ln r), pues tᵣ suma r geométricas independientes. Estas últimas afirmaciones conciernen a la ley límite de raíces; sólo se ha pasado K al infinito a precisiones ternarias fijas.

[Cotejo de residuos y probabilidades condicionadas](cotejar_raices_ganancia.py) · [Evidencia](evidencia_raices_ganancia.txt).
