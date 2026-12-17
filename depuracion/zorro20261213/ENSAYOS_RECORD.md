# Ratón, Leonas, Cigarras y Vicuñas · Mínimos y longitud de las cadenas abiertas

17 de diciembre de 2026 · C158, B149 y A148 · [Récords útiles](RECORD_GANANCIA.md) · [Evidencia](evidencia_ensayos_record.txt)

Sea T(x)=x/2 en pares y (3x+1)/2 en impares positivos, prolongado tras 1. Sean N(X,M) los mínimos de componente mayores que 1 hasta X en la red bajo M y A(X,M) los terminales mayores que 1 hasta X sin circuito activo del emparejamiento, contando en ambos casos el número de elementos. Se tiene N≤A, pues cada mínimo es terminal y carece de flecha entrante.

## Una desigualdad finita

Sean 1≤Y≤S≤M enteros, Y<2ʰ≤2Y, y r,k naturales tales que

    6·2ʰ·(3/2)^r ≤ S.

Entre los mínimos 1<m≤Y contar aquéllos con menos de k terminales adicionales de su misma cadena activa estrictamente por debajo de S. Estos terminales deben ser mayores que m. Entonces el número contado es a lo sumo

    Dₕ + (2·4ʰ/M) Pr(Bin(r,3/16)<k),

donde Dₕ cuenta los 1≤x≤Y sin caída estricta en las primeras h fechas de T. Por [demora diádica](DEMORA_DIADICA.md) es O(B(Y)) para B(Y)=Y^β/(log Y)^(3/2), β=H₂(log₃ 2).

En efecto, quitados los que no caen, la minimalidad obliga a superar M antes de la caída. Por tanto gᵢ=3^rᵢ/2ⁱ alcanza M/(2·2ʰ) en i≤h, con rᵢ el número de impares entre las primeras i entradas. Detener la palabra al alcanzar esa razón por primera vez.

Ensayar en los primeros r récords estrictos de g con valor ≥3. El primero vale menos de 3·(3/2), pues viene del primer cruce de 3. Cada récord posterior multiplica el anterior por un factor a lo sumo 3/2. Por ello el ensayo j, contado desde uno, tiene g<3·(3/2)^j≤S/(2·2ʰ). Los r ensayos preceden a la parada.

Leer el bit de la fecha del récord. Si es 1 se falla en un paso. Si es 0 se lee un segundo bit y sólo 01 da éxito. Después de un cero no hay nuevo récord en el punto intermedio, de modo que las lecturas quedan resueltas a tiempo. Cada acierto aporta un [terminal adicional diferente](RECORD_GANANCIA.md).

Bajo la ley auxiliar de bits independientes con probabilidad 3/4 de uno, las tres lecturas 1, 00 y 01 tienen probabilidades 12/16, 1/16 y 3/16. En la palabra infinita hay infinitos récords casi seguramente por la deriva positiva de log g. El inicio de cada ensayo depende del pasado ya leído. Los resultados son por tanto independientes con probabilidad 3/16 de éxito. Se acota el suceso de parar a tiempo con menos de k éxitos por la cola binomial sin condicionar por la parada.

En cada prefijo de parada el peso auxiliar es gᵢ veces el peso uniforme, y gᵢ≥M/(2·2ʰ). Sumar los prefijos disjuntos y contar las 2ʰ palabras del período de enteros [0,2ʰ). Esto da la desigualdad.

[EnsayosRecord](EnsayosRecord.lean) verifica la versión entera para un árbol abstracto con pasos ordinarios, ensayos, rechazos y aceptaciones tras cruzar la barrera. Si C cuenta las hojas aceptadas de anchura h, se obtiene M·C·16ʳ≤2·4ʰ·L(r,k), donde L(0,k) vale uno para k>0 y cero para k=0, y

    L(r+1,k) = 13L(r,k) + 3L(r,máx(0,k−1)).

Así L(r,k)/16ʳ es la cola usada. Se agregan dos bits libres y se rechazan los caminos que no llegaron a tiempo para que cada ensayo pueda ocupar hasta dos bits. La interpretación del árbol por los récords y el paso asintótico son escritos. El [control](control_ensayos_record.py) contrasta los pesos detenidos con los orígenes hasta h=14 en los cortes elegidos. En h=18, r=5 y umbral 3·(3/2)^5, entre 4160 cruces hubo 2060 sin éxito y 40 con tres.

## Hay más terminales abiertos que mínimos a la escala principal

Suponer X→∞, K=M/X→∞ y K·B(X)=o(X). Por la [ley de mínimos](MINIMOS_ESCALA.md), N(X,M)∼C₀X²/M con C₀=cκ>0. La positividad usa la [cota de Weaver, §3, ecuación (4)](https://rstation.ai/problems/collatz/papers/207/v1), como en aquella ley.

**Para cada k fijo positivo una fracción positiva de los mínimos hasta X tiene al menos k terminales adicionales de su cadena hasta X.** Elegir r fijo tan grande que 8 Pr(Bin(r,3/16)<k)<C₀/2. Tomar θ=1/(12·(3/2)^r), Y=⌊θX⌋ y S=X. Se cumple la hipótesis de la desigualdad finita. La ley de mínimos vale también con Y al ser θ fijo. Por tanto el número de mínimos con esos k adicionales es al menos (C₀/2−o(1))Y²/M. Las componentes son disjuntas y los adicionales carecen de la condición de mínimo. En particular,

    liminf A(X,M)/N(X,M) > 1.

Con la [cota superior de circuitos](DENSIDAD_CIRCUITOS.md), si además K=O(X^((1−β)/2)(log X)^(1/4)), resulta A(X,M)=Θ(X²/M). En este régimen un mínimo uniforme hasta X tiene un número medio acotado de nodos de su cadena hasta X. La cuenta de esos nodos sumada sobre los mínimos da exactamente A(X,M), por la [clasificación bajo M](CADENA_TECHO.md).

## Al mirar hasta M

Tomar Y=X y S=M. Ahora se puede usar r=⌊ln(K/12)/ln(3/2)⌋ para K grande. La desigualdad y la concentración binomial implican que para cada ε>0, salvo una fracción que tiende a cero entre los mínimos hasta X, la cadena contiene al menos

    (3/(16 ln(3/2))−ε) ln K

nodos adicionales hasta M. El coeficiente es aproximadamente 0,46243. El [conteo de todos los récords](RITMO_RECORD.md) lo mejora. La longitud considerada en este último apartado incluye nodos mayores que X.
