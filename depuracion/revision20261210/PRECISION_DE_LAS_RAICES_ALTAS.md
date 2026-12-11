# Vicuñas. A cuántos dígitos se distingue la raíz de ganancia alta

Sean P_K la ley de una raíz Haar ternaria condicionada a que alguna palabra inversa tenga ganancia >K, y ν la ley de Syracuse con separaciones geométricas de parámetro p=3/4. Para cada K la primera ley tiene densidad y la segunda es singular. Coinciden en el límite a cualquier precisión fija. La distancia en variación total a precisión creciente tiene el siguiente perfil, con Φ la distribución normal estándar:

    x=ln K,      d=ln3−(4/3)ln2,      s=(2/3)ln2,
    r=⌊x/d + z s√x/d^(3/2)⌋,
    || P_K mod 3ʳ − ν mod 3ʳ ||_TV → Φ(z)        (z real).

La distancia es sup_A |P(A)−ν(A)| sobre los residuos. En particular, al separar el orden r del centro por un número de desviaciones que tiende a infinito, la distancia tiende a cero por debajo y a uno por encima, admitiendo r≥0. El centro es el número típico de **impares** en la palabra de máxima ganancia. En r=floor(x/d) la distancia tiende a un medio. La estimación describe qué precisión se puede trasladar de una ley a la otra; la parada del candidato entero positivo es otra variable. Un antecedente de aproximación en clases ternarias crecientes para árboles con cota de posición y raíces de baja altura es [Wren, 308, teorema 2](https://rstation.ai/problems/collatz/papers/308/v1).

## La parte común de las dos leyes

Escriba tᵣ=g₁+…+gᵣ para la fecha del r-ésimo impar en una palabra inversa sesgada y S=r ln3−tᵣ ln2 para su logaritmo de ganancia. Tiene media rd y desviación s√r. Sea a(v)=exp(2v)π(G>exp v). La [cola exacta](COLA_EXACTA_GANANCIA.md) da a(v)→c>0 a la derecha; a(v)→0 a la izquierda y es acotada. Para cada prefijo w que termina en su r-ésimo impar, la masa Haar de las raíces en que w admite alguna extensión completa de ganancia >K, multiplicada por K², es exactamente

    P_*(w) a(x−S),               P_*(w)=3ʳ/4^(tᵣ).

Se permite extensión vacía. La masa sólo ocupa el residuo Yᵣ(w) que dicta w. Sumando sin suprimir repeticiones y proyectando al residuo, sea H_{K,r} la medida así obtenida **sin** el factor K². Por el límite central para tᵣ se tiene, a la escala del enunciado,

    E_* |a(x−S) − c 1_{S<x}| → 0,
    P_*(S<x) → Φ(−z).

En efecto la probabilidad de que x−S quede en cualquier intervalo fijo tiende a cero, y fuera se usan los límites de a. En consecuencia K²H_{K,r} difiere en variación absoluta o(1) de c veces la proyección de la ley sesgada restringida a S<x. Esta última proyección es una submedida de ν módulo 3ʳ.

Para controlar los prefijos repetidos, sea L la longitud de una palabra con ganancia máxima y R su número de impares. Tanto L como R son únicos por factorización aunque haya empate entre palabras. Se tiene exactamente R ln3=ln G+L ln2. Bajo P_K, ln G−x es acotado en probabilidad y L satisface el [límite normal](COLA_EXACTA_GANANCIA.md#longitud-del-máximo-y-exceso-sobre-el-umbral), con centro x/μ y desviación σ√x/μ^(3/2), μ=p ln3−ln2, σ=√(p(1−p))ln3. Por la identidad, R tiene centro x/d y desviación s√x/d^(3/2). Así P_K(R≥r)→Φ(−z).

La medida H_{K,r} domina la proyección de π restringida a G>K y R≥r, porque en tal raíz al menos un prefijo extiende al máximo. Las dos masas multiplicadas por K² tienden a c Φ(−z). La diferencia positiva tiene por tanto masa o(K⁻²). Dividiendo por π(G>K), la submedida de P_K debida a R≥r difiere en variación absoluta o(1) de una submedida de ν de masa Φ(−z)+o(1). Al completar ambas a probabilidades queda

    limsup ||P_K mod 3ʳ−ν mod 3ʳ||_TV ≤ Φ(z).

## Un conjunto de residuos que detecta toda la diferencia

Para Yᵣ muestreado de ν, la [sorpresa posterior](DECODIFICACION_TERNARIA.md#cuántos-dígitos-hacen-falta-para-decidir) Dᵣ=−ln P_*(Wᵣ|Yᵣ) tiene momento exponencial uniforme. La masa individual de la palabra observada es 3ʳ/4^(tᵣ), de modo que hay una identidad exacta

    ln(3ʳ ν(Yᵣ)) = 2S + Dᵣ.

En esta fórmula ν(Yᵣ) designa la masa del residuo observado. Considere los residuos con 3ʳν(Yᵣ)>K² exp(x^(1/4)). Su masa bajo ν tiende a Φ(z) por el límite central para S y porque Dᵣ/√r→0 en probabilidad. Su masa Haar es ≤K^(−2)exp(−x^(1/4)), ya que la densidad media de ν módulo 3ʳ es uno. Bajo P_K queda o(1) al dividir por π(G>K). Se alcanza así la cota inferior Φ(z). Para las secuencias separadas por más de cualquier número fijo de desviaciones basta monotonicidad de la distancia al refinar la partición y luego z→±∞.

## La palabra completa hasta una barrera anterior

Hay además una aproximación de las paridades sin proyectar al residuo. Sean B=B(K)≥1 con K/B→∞ y B<K. Detenga cada camino en la primera ganancia estrictamente mayor que B. Bajo P_K elija cualquier palabra que alcance G; su prefijo detenido está definido. La ley de este prefijo completo difiere en variación total o(1) de la de bits inversos independientes de sesgo 3/4 detenidos al superar B. Vale incluso si ln(K/B) tiende a infinito arbitrariamente despacio.

En la ley inclinada el cruce ocurre casi seguramente por deriva positiva. Para cada prefijo detenido de ganancia g∈(B,3B/2], su masa legal con extensión >K es K^(−2) P_*(w)a(x−ln g). El factor a tiende a c uniformemente en esa banda. Cada raíz con G>K admite al menos uno de estos prefijos y la suma de las masas, con repeticiones, es (c+o(1))/K². Por comparación con π(G>K) la masa sobrante por multiplicidad es o(K⁻²). Cualquier selección de prefijo del máximo difiere de la suma en esa masa; al normalizar se obtiene la afirmación sobre toda la palabra detenida.

[Núcleo algebraico en Lean](VicunasPrecisionTernaria.lean) · [Cotejo exacto de la submedida, la multiplicidad y el detector de densidad](cotejar_precision_raices.py) · [Evidencia](evidencia_precision_raices.txt).
