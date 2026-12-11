# Cigarras. La primera semilla menor sincronizada tiene una tasa exponencial

En la ley diádica del atajo, sea J⁻ el primer plazo en que alguna semilla menor comparte sitio y peso con el candidato, dando ambos el mismo número de pasos. Se admiten todos los desplazamientos enteros negativos. A cada plazo fijo son finitos y en densidad natural se pueden exigir ambas semillas positivas. Sea Nₕ el tamaño de la [clase completa](CLASE_COMPLETA_DE_FUSION.md). Existen los límites

    θ = lim P(J⁻>h)^(1/h),                 0,856 < θ ≤ exp(−1/50) < 0,981,
    γ = lim (E Nₕ)^(1/h),                  (1+1/√3)²/2 ≤ γ < 1,315.

La misma θ rige para la primera semilla mayor sincronizada. Son relojes de encuentro equilibrado hasta h, sin truncar al primer descenso del candidato. La tasa para una sola distancia fija tiene otra escala. El [cambio de medida](DESCENSO_Y_PRIMER_MENOR.md) mejora el intervalo de θ a B(ln2/ln3)≤θ<0,977. La [fórmula por entropía](EXPONENTE_DEL_PRIMER_MENOR.md) identifica θ=0,9762918832…; el valor exacto de γ sigue abierto. Las construcciones de bloques dan cotas convergentes y también prueban la existencia de la tasa de E[Nₕᵖ] para **todo p≥−1**.

## La supervivencia es la fracción de clases

Con nₕ,ₛ,ᵣ el número de palabras de peso s y aditivo B congruente con r módulo 3ˢ, sea Kₕ,ₛ el número de residuos ocupados y Kₕ=Σₛ Kₕ,ₛ. De cada clase sólo su palabra con B máximo carece de vecino menor sincronizado; el mínimo da la conclusión para los mayores. La persistencia de un encuentro muestra que a todo h

    P(J⁻>h) = E[1/Nₕ] = Kₕ/2ʰ.

Se puede usar también el residuo de llegada 2^(−h)B módulo 3ˢ. La imagen de un camino w en los enteros 3-ádicos es entonces el cilindro 2^(−h)B+3ˢℤ₃. Concatenar una palabra u de longitud h y peso s con otra v de longitud k y peso t compone las aplicaciones afines. Dentro de cada cilindro de v, la continuación de las imágenes de u inyecta sus Kₕ,ₛ residuos en subcilindros distintos módulo 3^(s+t). Dos residuos distintos de v módulo 3ᵗ dan cilindros disjuntos. Escogiendo una palabra representante de cada uno se deduce

    K_(h+k,s+t) ≥ Kₕ,ₛ Kₖ,ₜ.

Consecuentemente Mₕ=maxₛ Kₕ,ₛ es supermultiplicativo y Mₕ≤Kₕ≤(h+1)Mₕ. Por el lema de Fekete, θ=sup_{h≥1} Mₕ^(1/h)/2. A h=18, s=11, se encuentran 16132 residuos distintos y la cota supera 0,856. Para la superior use Kₕ,ₛ≤min(3ˢ,binom(h,s)). Hasta s≤3h/5, tras dividir por 2ʰ, el total es ≤(h+1)(3^(3/5)/2)ʰ. Por encima queda la cola binomial ≤exp(−h/50) por Hoeffding. La primera base es menor que exp(−1/50), por ejemplo 3³/2⁵=27/32<9/10≤exp(−1/10). A h=16 la probabilidad exacta de seguir sin semilla menor equilibrada es 19275/65536.

## Concatenar las multiplicidades

Para q>0 use la expresión de potencia ||a||_q=(Σ aᵣ^q)^(1/q) en vectores no negativos finitos y defina Vₕ(q)=Σₛ ||nₕ,ₛ||_q. Para q≥1 es una norma. Para 0<q<1, en vectores no negativos la desigualdad triangular se invierte: normalice a y b por sus respectivas expresiones de potencia y aplique concavidad de u↦u^q a su combinación convexa, con coeficientes proporcionales a esas dos expresiones. Los vectores nulos se tratan directamente.

Fije el reparto s,t de pesos en la concatenación. En cada residuo de v módulo 3ᵗ hay nₖ,ₜ,ᵣ palabras de final. Para un v fijo, el vector de subcilindros al insertar todos los u es el vector nₕ,ₛ a menos de permutación. En efecto la aplicación de v tiene coeficiente 3ᵗ/2ᵏ: tras quitar el residuo inferior y dividir por 3ᵗ, el coeficiente sobre los dígitos restantes es la unidad 2^(−k) módulo 3ˢ. Al cambiar la palabra v dentro del mismo cilindro, los vectores se trasladan y se suman. La desigualdad triangular acota la expresión de potencia en ese cilindro por nₖ,ₜ,ᵣ ||nₕ,ₛ||_q cuando q≥1 y en sentido contrario cuando q<1. Los diferentes residuos de v tienen soportes disjuntos. Al sumar las potencias q y extraer raíz, la cota es ||nₖ,ₜ||_q ||nₕ,ₛ||_q para el reparto s,t. Por último se suman los vectores de los distintos repartos del mismo peso total y se aplica la misma desigualdad. Se obtiene

    V_(h+k)(q) ≤ Vₕ(q)Vₖ(q) para q≥1,      V_(h+k)(q) ≥ Vₕ(q)Vₖ(q) para 0<q≤1.

Para q=1 hay igualdad. La expresión de potencia de todos los nₕ,ₛ,ᵣ juntos difiere de Vₕ(q) por un factor entre (h+1)^(−|1−1/q|) y (h+1)^|1−1/q|. Como E Nₕ^(q−1)=2^(−h) Σₛ,ᵣ nₕ,ₛ,ᵣ^q, existe la tasa exponencial para todo q>0. Es

    lim (E Nₕ^(q−1))^(1/h) = [infₖ Vₖ(q)^(1/k)]^q/2  si q≥1,

con supremo en lugar de ínfimo para 0<q≤1. El caso p=−1 corresponde al recuento de soportes ya demostrado. Para la media, q=2. El bloque de 18 pasos, redondeando hacia arriba cada raíz por enteros de escala 2²⁰, certifica γ<263/200. La [cota inferior por las sumas de cuadrados](CLASE_COMPLETA_DE_FUSION.md#la-media-crece-más-deprisa-que-la-clase-típica) da el otro lado. La tasa de la media excede estrictamente el crecimiento típico 2/√3.

La [identidad de concatenación en Lean](CigarrasClaseCompleta.lean) comprueba cómo se insertan los dígitos del prefijo.

[Cotejo de concatenación, soportes y extremos racionales](cotejar_tasas_clases.py) · [Evidencia](evidencia_tasas_clases.txt).
