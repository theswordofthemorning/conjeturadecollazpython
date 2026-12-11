# Cigarras. Cuántas semillas se sincronizan con una semilla dada

Sea h el número de pasos del atajo T. Para una semilla x, denote por Nₕ el número de desplazamientos enteros d (incluido cero) tales que x y x+d tienen el mismo valor y el mismo número de impares a fecha h. Sean Nₕ⁺ y Nₕ⁻ los números de esos desplazamientos positivos y negativos, y Rₕ⁺ el mayor desplazamiento positivo, con cero si falta. Use primero la ley uniforme de x en residuos binarios. Se cuentan desplazamientos enteros, no elementos arbitrarios de ℤ₂. Para h fijo el registro es periódico en x módulo 2ʰ. En enteros positivos se obtiene la misma ley en densidad natural, pues basta que x sea mayor que todos los desplazamientos admisibles del plazo.

Con Sₕ la cuenta impar del candidato y para **cada** Xₕ de la lista Nₕ, 1+Nₕ⁺, 1+Nₕ⁻, 1+Rₕ⁺ se cumple casi seguramente en la ley de bits infinitos

    ln Xₕ = h ln 2 − Sₕ ln 3 + O(ln(2+h)).

En particular su tasa logarítmica por paso tiende a δ=ln(2/√3). Los cuatro logaritmos, centrados por δh y divididos por (ln 3)√h/2, convergen en distribución a una misma normal estándar en las cuatro coordenadas. En las ventanas de enteros [Y,CY), C>1 fijo, se conservan la convergencia en probabilidad de la tasa y el límite gaussiano cuando h→∞ y 2ʰ=o(Y). La afirmación casi segura usa el modelo 2-ádico: una semilla positiva fija sólo tiene un número finito de enteros positivos menores.

## Clasificar una clase completa a plazo h

Una palabra w de h bits de paridad tiene s salidas impares y un entero B_w definido por 2ʰTʰ(x)=3ˢx+B_w en su clase. La recursión es B_vb=3ᵇ B_v+2^j b al añadir el bit b a una palabra de longitud j. Para un mismo s las palabras tienen B_w distintos: −B_w·3^(−s) módulo 2ʰ recupera el residuo inicial y hay una palabra por residuo. Dos palabras w,v forman una pareja equilibrada para un desplazamiento entero si y sólo si tienen igual s y B_v≡B_w módulo 3ˢ. Entonces el desplazamiento desde x es exactamente

    d=(B_w−B_v)/3ˢ.

En efecto, la igualdad de numeradores fuerza la fórmula y, recíprocamente, su reducción módulo 2ʰ muestra que x+d sigue v. En particular, para cada (s,r) llame nₛᵣ al número de palabras de peso s y aditivo congruente con r módulo 3ˢ. El candidato está en una clase de tamaño Nₕ=nₛᵣ. En esa clase es uniforme el rango al ordenar los B de menor a mayor. Si el rango empieza en cero, coincide exactamente con Nₕ⁺, y el rango en orden inverso con Nₕ⁻. En cualquier palabra,

    Nₕ⁺ ≤ Rₕ⁺ ≤ B_w/3ˢ = (2ʰ/3ˢ) Z_w,    Z_w=B_w/2ʰ.

La última desigualdad usa que el aditivo del mayor vecino es no negativo. Para el radio de los vecinos inferiores sólo se deduce del recuento una cota inferior; su máximo puede depender de una palabra extrema de la clase.

## Dos estimaciones para el tamaño típico

Ponga Q=2ʰ/3ˢ y K≥4. Las clases de peso s y tamaño menor que Q/K reúnen a lo sumo 3ˢQ/K=2ʰ/K palabras. Al sumar en s y dividir por 2ʰ resulta P(Nₕ<Q/K)≤(h+1)/K. Para el otro extremo, cuando Q≥1 y Nₕ>KQ, al menos la mitad de los rangos de esa clase satisfacen Nₕ⁺≥Nₕ/4. Allí Z_w≥K/4. En la ley uniforme de palabras se tiene supₕ E√Z_w<∞: a cada paso se multiplica por 1/2 o 3/2, se añade cero o 1/2 respectivamente, y el multiplicador medio de la raíz es (1+√3)/(2√2)<1. Por Markov,

    P(Nₕ>KQ, Q≥1) ≤ 2 P(Z_w≥K/4) ≤ C/√K.

El suceso Q<1 cuesta O(exp(−ch)) por la binomial de s. Condicionando a cada clase, la probabilidad de 1+Nₕ⁺<Nₕ/K es ≤1/K, y lo mismo vale para Nₕ⁻. El radio superior usa su cota por Q Z_w y su cota inferior Nₕ⁺. Tomando K=(h+2)⁶, todos los errores son sumables. Borel–Cantelli da el error logarítmico simultáneo. La ley fuerte y el límite central para los bits independientes dan las conclusiones. También se transfiere la ley del logaritmo iterado: los límites superior e inferior de (ln Xₕ−δh)/√(2h ln ln h) son +(ln 3)/2 y −(ln 3)/2. En la ventana de enteros la ley del residuo tiene error de variación total O_C(2ʰ/Y), y toda distancia admisible es <2ʰ por la [cota extrema](CIGARRAS_DISTANCIAS_CRECENTES.md). Así todas las semillas contabilizadas son positivas para Y grande.

## La media crece más deprisa que la clase típica

Por la ley uniforme en palabras y Cauchy–Schwarz,

    E Nₕ = 2^(−h) Σₛ,ᵣ nₛᵣ²
          ≥ 2^(−h) Σₛ binom(h,s)²/3ˢ
          ≥ [(1+1/√3)²/2]ʰ/(h+1).

La base del último término es estrictamente mayor que 2/√3. Hay además una cota superior exacta para todo h, E Nₕ≤(4/3)ʰ. En efecto E Nₕ=1+2E Nₕ⁺ por el rango uniforme. En B_w/3ˢ, un paso impar en la posición j, comenzando en j=0, aporta 2ʲ/3^(Sⱼ+1). Su contribución media es (1/6)(4/3)ʲ por independencia del bit siguiente. Sumando en j y usando Nₕ⁺≤B_w/3ˢ se obtiene el extremo superior. La [concatenación de clases](TASAS_DE_LAS_CLASES.md) demuestra la existencia de la tasa de la media y mejora su extremo superior a 1,315. El valor exacto queda abierto. Ésta pondera cada clase proporcionalmente a su número de semillas.

A plazo 16 se contaron exactamente 19275 clases en las 65536 palabras. Por semilla, la mediana inferior del tamaño fue seis, la media 346149/32768 y el máximo 48. Hasta ocho pasos se reconstruyó cada clase recorriendo físicamente todos los desplazamientos admisibles.

La [igualdad entre fusión y diferencia de aditivos](CigarrasClaseCompleta.lean) está certificada en Lean.

[Censo de clases, rangos y recorridos físicos](cotejar_clase_completa.py) · [Evidencia](evidencia_clase_completa.txt).
