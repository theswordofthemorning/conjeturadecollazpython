# Ratón, Leonas, Cigarras y Vicuñas · Una cota explícita por parada en la clase ganadora

17 de diciembre de 2026 · C173, B164 y A163 · [Espaciado](SEPARACION_TERNARIA.md) · [Evidencia](evidencia_compensa_ternaria.txt)

Sea π la ley de Haar en ℤ₃ y G(y) el supremo de las ganancias A=3ʳ/2ʲ de todas las palabras inversas legales desde y, incluida la vacía. Se usa T(x)=x/2 en pares y (3x+1)/2 en impares. Sea G_H lo mismo hasta j≤H y ρ=(1+√3)/(2√2). Para todo K real ≥1 y H entero ≥0,

    K² π(G_H>K) ≥ (28/135) (1+1/(3K)−2√K ρᴴ),
    K² π(G>K)   ≥ (28/135) (1+1/(3K)).

[Weaver 207, §3, ecuación (4)](https://rstation.ai/problems/collatz/papers/207/v1) da el orden inferior K^(−2) mediante [estimaciones de la densidad de Syracuse](https://rstation.ai/problems/collatz/papers/146/v1). Aquí se emplean los cilindros de primer cruce y la separación a profundidad fija. La prueba siguiente obtiene el factor racional directamente, sin invocar las cotas de momentos de esa densidad.

## Dos espacios de probabilidad

El primero es el de las raíces y. En él elegir las clases ternarias máximas por inclusión entre las clases de legalidad de palabras de longitud ≤H con ganancia >K. Son disjuntas, pues dos clases módulo potencias de tres son disjuntas o una contiene a la otra. Su unión es {G_H>K}.

En una clase elegida C de módulo 3ʳ, sea j₀ la longitud mínima de una palabra ganadora que define C. El último bit es uno, pues un cero podría quitarse sin cambiar la clase y aumentaría la ganancia. Todos los prefijos propios tienen ganancia ≤K por maximalidad de la clase y minimalidad de j₀. Así

    A₀=3ʳ/2^j₀,    1 < x_C=A₀/K ≤ 3/2.

El segundo espacio es el de los bits inversos independientes con probabilidad 3/4 de uno, ley P*. No se fija ninguna raíz al generar estos bits. En cada prefijo se calcula su clase de legalidad. **Detenerse al entrar en una de las clases elegidas**, es decir, la primera fecha en que la clase del prefijo es igual a una C elegida. Si esto no ocurre antes o en H, terminar en H sin éxito. Se puede tener éxito aunque la ganancia de la palabra recorrida sea ≤K, pues otra palabra puede haber ganado en la misma clase.

Cada prefijo exitoso termina en uno. Si llega a C, tiene r unos y j≥j₀, pues una longitud menor a igual r produciría mayor ganancia. Si el camino de bits superó K alguna vez, su clase en el primer cruce está incluida en una de las elegidas y, al pasar una a una las profundidades ternarias, se habrá visitado esa clase. La probabilidad p de falta de éxito es por tanto a lo sumo

    P*(A_H≤K) ≤ √K E*[A_H^(−1/2)] = √K ρᴴ.

## Identidad de esperanza

Con Q el numerador del [espaciado](SEPARACION_TERNARIA.md), poner B=Q/2ʲ y U=B+1. Al leer e=0 se cambia (A,U) por (A/2,U). Al leer e=1 se cambia por (3A/2,U+A/2). Así el promedio condicional de 3A−2U es 3A−2U, de valor inicial uno. En la parada acotada, incluyendo los fallos, se obtiene

    E*[1 + A/K − 2U/(3K)] = 1+1/(3K).

En los fallos A≤K y el integrando es ≤2. La contribución de los éxitos es por tanto al menos 1+1/(3K)−2p. [CompensaTernaria](CompensaTernaria.lean) verifica la conservación de la masa y la identidad entera para cualquier regla de parada sobre (3ʳ,Q,2ʲ), con denominador común 8ᴴ.

## Suma en cada clase

En C y j=j₀+d hay N prefijos exitosos, con igual peso por palabra

    3ʳ/4ʲ = π(C) K² x_C² /4ᵈ.

Poner x=x_C. La suma de U sobre ellos es ≥A N². Su contribución a la esperanza, dividida por π(C)K², es a lo sumo

    x² 4^(−d) [(1+x/2ᵈ)N − (2x/(3·2ᵈ)) N²].

Maximizar la cuadrática sobre los reales, incluso si no hay ninguna palabra, y extender la suma de esos máximos no negativos a d≥0. Queda

    F(x) = (3x/8) Σ_{d≥0} 2^(−d) (1+x/2ᵈ)²
         = 3x/4 + x² + 3x³/7.

Esto da la desigualdad más precisa

    1 + 1/(3K) − 2p ≤ K² Σ_C π(C) F(x_C).

Como F es creciente y F(3/2)=135/28, se obtiene la primera cota. Hacer H→∞ a K fijo prueba la segunda por continuidad creciente de las probabilidades. La [fórmula de renovación](../revision20261210/COLA_EXACTA_GANANCIA.md) ya da la existencia de c=lim K²π(G>K) sin usar su positividad para el paso de renovación. Así se obtiene c≥28/135 por este solo argumento.

## Alcance y control

La selección de clases, el cambio entre las dos medidas, la maximización y la suma son una prueba escrita. El [control](control_compensa_ternaria.py) genera primero las clases ganadoras a partir de los cruces, conserva las máximas y recorre de nuevo el árbol bajo la parada por clase. Comprueba en enteros ambas identidades de esperanza y con racionales todas las desigualdades hasta la cota con p exacto. Se ensayan siete profundidades entre 0 y 16 y cinco umbrales, incluyendo 3/2 para la desigualdad estricta. A H=16, K=2, hay 344 clases con masa 27440/177147 y 628 prefijos exitosos más largos que el ganador mínimo de su clase.
