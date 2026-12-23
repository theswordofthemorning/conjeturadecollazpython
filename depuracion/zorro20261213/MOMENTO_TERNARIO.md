# Ratón, Leonas, Cigarras y Vicuñas · Una cota inferior mayor que un tercio

17 de diciembre de 2026 · C224, B215 y A214 · [Parada por clase](COMPENSA_TERNARIA.md) · [Evidencia](evidencia_momento_ternario.txt)

Para el mapa T(x)=x/2 en pares y (3x+1)/2 en impares, sea G el supremo de la ganancia directa 3ʳ/2ʲ en el árbol inverso de una raíz de Haar π en ℤ₃. Con c=lim K²π(G>K) de la [renovación de Vicuñas](../revision20261210/COLA_EXACTA_GANANCIA.md), se obtiene

    c > 0,3382188 > 1/3.

Sólo se usa la existencia del límite, que la renovación prueba antes de apelar a una cota inferior. La [prueba de parada](COMPENSA_TERNARIA.md) también da positividad sin usar ese límite.

## Otra cantidad de esperanza constante

Usar las mismas clases ganadoras disjuntas C hasta H y la misma parada en la primera clase ganadora, o en H si falta. Recordar A=3ʳ/2ʲ, B=Q/2ʲ, U=B+1 y poner D=U−A≥0. Bajo la probabilidad auxiliar P* con 3/4 de uno, las transiciones de (A,D) son

    (A/2, D+A/2) con probabilidad 1/4,
    (3A/2, D)    con probabilidad 3/4.

Así A−2D y D(D−A) tienen cada uno esperanza condicional igual a su valor presente. Para la segunda identidad, el promedio es

    (D+A/2)D/4 + 3D(D−3A/2)/4 = D(D−A).

Los valores iniciales son 1 y 0 respectivamente. En la parada acotada se tiene

    E* J = 1+1/(5K),    J = 1+(A−2D)/(5K)−4D(D−A)/(15K²).

En todo prefijo detenido A≤3K/2. J decrece en D≥0 pues 4A≤6K. En los fallos A≤K y por tanto J≤6/5. [MomentoTernario](MomentoTernario.lean) certifica la identidad de segundo grado, la parada con denominador 16ᴴ y la monotonía con denominadores eliminados.

## Tres niveles y una cola

En cada C de módulo 3ʳ, escribir x=A₀/K∈(1,3/2] para la ganancia de la ganadora más corta dividida por K. En longitud j₀+d, cada prefijo detenido en C tiene s=A/K=x/2ᵈ. Su masa P* es π(C)K²s². Por el [espaciado](SEPARACION_TERNARIA.md), al ordenar por Q el prefijo de índice k desde cero cumple D≥2kA. Luego su contribución individual a J está acotada por

    Pₖ(s)=1+(1−4k)s/5−4(4k²−2k)s²/15.

Para k≥1 decrece con s, y para s>0 decrece con k entero ≥0. Siempre se tiene P₀>0. En los tres primeros niveles la máxima suma sobre un número cualquiera de prefijos se alcanza con d+1 sumandos, pues

| d | mínimo de P_d en el intervalo cerrado | máximo de P_(d+1) en el intervalo cerrado |
|---|---:|---:|
| 0 | 6/5 | −2/15 |
| 1 | 1/4 | −1/2 |
| 2 | 1/40 | −1/20 |

Corrección del 21 de diciembre. Se toman ambos extremos de
[2⁻ᵈ,(3/2)·2⁻ᵈ]. En el primer nivel P₀(s)=1+s/5 es creciente.
El 13/10 del [registro de ejecución](evidencia_momento_ternario.txt)
es su valor en 3/2, y el mínimo en el intervalo cerrado es P₀(1)=6/5.
El sentido de las dos desigualdades de signo y la fórmula de F se conservan.

Para d≥3 descartar el término cuadrático en Pₖ, que es no positivo para k entero. Sumar los N primeros términos lineales y maximizar en N real. Esto acota la contribución del nivel, dividida por π(C)K², por

    s² máx_N [(1+3s/5)N−(2s/5)N²] = (5s/8)(1+3s/5)².

Sumar en d≥3 con s=x/2ᵈ. Se obtiene 5x/32+x²/64+(9/35)x³/512. Agregando los tres niveles exactos queda

    F(x) = 5x/32 + 109x²/64 + 2193x³/17920 − 23x⁴/480,
    1 + 1/(5K) − 6p/5 ≤ K² Σ_C π(C) F(x_C),

donde p es la probabilidad de fallo. F es creciente en [1,3/2], ya que incluso la derivada de los dos últimos términos juntos es positiva.

## Dos continuaciones que siempre están disponibles en parte de cada clase

Sea L=F(3/2)=121479/28672. Elegir una palabra ganadora mínima por C. Bajo Haar condicionada a C, su extremo inverso (2^j₀ y−Q)/3ʳ vuelve a tener ley de Haar. En efecto, escribiendo y=y₀+3ʳv queda una constante más 2^j₀ v. Se usa aquí la palabra elegida por la clase sin mirar los siguientes dígitos de y.

Desde el extremo, la continuación inversa 1 está disponible en la clase 2 módulo 3 y multiplica por 3/2. La continuación 0111 lo está en 13 módulo 27 y multiplica por 27/16. Estas dos clases son disjuntas y suman 10/27. Por consiguiente, para Z=mín(G/K,3/2), en C vale siempre Z≥x_C y al menos una fracción 10/27 llega al extremo 3/2. Así

    Eπ[F(Z) | C] ≥ (17/27) F(x_C) + (10/27) L.

Esta comparación usa el árbol ilimitado para las continuaciones, aunque las clases se eligieron con límite H. Aplicar la desigualdad anterior, sumar en C y hacer H→∞ a K fijo. Los fallos tienden a cero y la unión de las clases aumenta hasta {G>K}. Resulta

    (17/27)(1+1/(5K)) ≤ K² ∫_{G>K} (F(Z)−(10/27)L) dπ.

## Límite y margen racional

Cuando K→∞, K²π(G>uK)→c/u² en 1≤u≤3/2. Se puede integrar contra F′ por acotación uniforme, pues K²π(G>K) converge. Para las cuatro potencias de Z, los factores que multiplican a c son 1+∫₁^(3/2) i u^(i−3) du. Son 4/3, 1+2 ln(3/2), 5/2 y 7/2. Denotar por I su combinación con los coeficientes de F. Esto da

    17 ≤ c (27I−10L).

Con z=1/5, mayorar ln(3/2) por 2Σ_{i=0}^5 z^(2i+1)/(2i+1) más 2z¹³/(13(1−z²)). Resulta

    c ≥ 1701700000000000/5031358281570681 > 0,3382188.

El [control](control_momento_ternario.py) verifica la tabla, el polinomio por cinco evaluaciones racionales, las dos clases de continuación y el margen final. Para 35 elecciones de H,K comprueba las dos identidades y la cota de cada clase antes de sumar. La construcción de clases, el paso al límite, la renovación y la combinación de las estimaciones son pruebas escritas.

La [inversión del promedio con dieciséis pasos](CONTINUACION_TERNARIA.md) mejora el extremo inferior a 0,3524032414.
