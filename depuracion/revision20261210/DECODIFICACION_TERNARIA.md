# Vicuñas. Qué paridades determina la raíz ternaria

Sean g₁,g₂,… las separaciones independientes de ley geométrica P(g=j)=p(1−p)^(j−1), j≥1, 0<p<1. Escriba tᵢ=g₁+…+gᵢ y Y=Σᵢ 3^(i−1)2^(−tᵢ) en ℤ₃. Esta serie determina la raíz inversa de la ley inclinada. Sea Yᵣ su clase módulo 3ʳ, Wᵣ=(g₁,…,gᵣ), H(p)=−p ln p−(1−p)ln(1−p) y h=H(p)/p la entropía de una separación en nats. Ponga p₀=0,6090897679…, la solución interior de h=ln3.

- Para p≥p₀, incluida la igualdad, la raíz completa determina casi seguramente **todas las separaciones**. Existe una decodificación medible sobre un conjunto de probabilidad plena.
- Para p<p₀, la información residual de la historia verdadera, dada la raíz completa, es casi seguramente r(h−ln3)+o(r) hasta el r-ésimo impar. Casi toda raíz tiene una distribución condicional sin átomos sobre sus historias.
- Para p>ln2/ln3 hay un control uniforme con sólo r dígitos. La sorpresa de la historia verdadera dada Yᵣ tiene cola exponencial en nats, con constantes independientes de r. La probabilidad óptima de reconstruir la palabra entera está acotada inferiormente por una constante positiva. Descartando las últimas m separaciones, la probabilidad de reconstruir todas las anteriores tiende a uno cuando m→∞, uniformemente en r≥m.

La [ley de las raíces con ganancia alta](RAICES_DE_GANANCIA_ALTA.md) corresponde a p=3/4. Las afirmaciones sobre toda la sucesión se evalúan en la ley ternaria límite.

## La identidad de entropía condicional

Para v una separación, defina Fᵥ(z)=2^(−v)(1+3z). Es una biyección a su imagen y determina z módulo 3^(k−1) a partir de v y Fᵥ(z) módulo 3ᵏ. Por independencia del resto, H(Yᵣ | g₁)=H(Yᵣ₋₁). Como Yᵣ se calcula con Wᵣ, la regla de cadena da exactamente

    H(g₁ | Yᵣ) = h − H(Yᵣ)+H(Yᵣ₋₁),
    H(Wᵣ | Yᵣ) = rh−H(Yᵣ) = Σₖ₌₁ʳ H(g₁ | Yₖ).

El primer miembro de la primera identidad decrece a H(g₁|Y). Para el alfabeto numerable se trunca g₁ y se usa su entropía finita para quitar la truncación. La media de Cesàro y la dimensión de entropía de Leen dan

    H(g₁ | Y) = (h−ln3)₊,     H(Wᵣ | Y) = r(h−ln3)₊.

En la segunda igualdad se condiciona sucesivamente a los g ya conocidos y se invierte la transformación afín en la raíz completa. La fórmula de dimensión usada aquí es el teorema C de Leen. La singularidad en el parámetro crítico y el crecimiento de su déficit de entropía son resultados anteriores de Weaver. [Leen](https://doi.org/10.5281/zenodo.23268832). [Weaver, 135](https://rstation.ai/problems/collatz/papers/135/v1).

En el régimen de entropía condicional nula la distribución de la primera separación dada Y es una masa puntual casi seguramente. Invirtiendo F y repitiendo en las raíces siguientes, con la intersección numerable de sucesos de probabilidad uno, se reconstruye toda la historia. Esto identifica la historia en un conjunto de medida plena; una misma raíz podría admitir otras codificaciones excepcionales.

En el otro régimen, tome una versión medible Q(v|y) de la probabilidad de la primera separación. Para la historia observada la probabilidad condicional de Wᵣ dada Y es el producto de Q(gᵢ|Y⁽ⁱ⁻¹⁾), donde Y⁽ʲ⁾ es la raíz de la cola que empieza en gⱼ₊₁. Esto se comprueba condicionando primero a la historia conocida y usando la inversión anterior. Los logaritmos negativos son traslaciones de la misma función integrable de una sucesión independiente. El teorema ergódico da −ln P(Wᵣ|Y)/r→(h−ln3)₊ casi seguramente y en media absoluta, esta última por aproximación mediante funciones acotadas. Para p<p₀ las masas de los cilindros que contienen la historia tienden a cero. Por desintegración, casi toda ley condicional carece de átomos. En la métrica de historias que asigna tamaño exp(−r) al prefijo de r separaciones, su dimensión puntual es h−ln3 en la historia típica.

## Cuántos dígitos hacen falta para decidir

Suponga p>ln2/ln3. Para z de masa positiva módulo 3ʳ sea l(z) la fecha mínima del r-ésimo impar entre las historias que dan ese residuo. Sea

    Vᵣ = 2^(tᵣ) Σᵢ₌₁ʳ 3^(i−1−r) 2^(−tᵢ).

Se cumple Vᵣ=1/3+(2^gᵣ/3)Vᵣ₋₁, con V₀=0. Hay 0<η≤1 tal que E[(2^g/3)^η]<1, pues la derivada en cero es ln2/p−ln3<0 y el momento existe cerca de cero. Así supᵣ E[Vᵣ^η]<∞. Fijados z,t,r, los valores posibles de Vᵣ distan al menos uno entre sí. Sus numeradores enteros 3ʳVᵣ son congruentes módulo 3ʳ, y a fecha fija son distintos. Para reconstruirlos, reste 3^(r−1) del numerador. Para r≥2 la valuación binaria del resto es gᵣ, ya que el numerador anterior es impar. Iterando se recuperan gᵣ,…,g₂ y t recupera g₁. Para r=1 basta t. El espaciado a total fijo aparece asimismo en [Tao, lema 6.2](https://doi.org/10.1017/fmp.2022.8) y [Weaver, §2](https://rstation.ai/problems/collatz/papers/146/v1).

Todas las palabras a fecha t tienen probabilidad pʳ(1−p)^(t−r). Elija un representante mínimo por z. Sus probabilidades suman a lo sumo uno. A fecha l(z)+j, como máximo 1+u palabras con ese residuo tienen Vᵣ≤u. Comparando sus pesos con el del representante se deduce

    P(tᵣ−l(Yᵣ)≥k) ≤ C u^(−η) + (1+u)(1−p)^k/p.

Escogiendo u=exp(εk) con ε>0 suficientemente pequeño se obtiene una cola exponencial uniforme para el retraso frente a la fecha mínima. Considere ahora Dᵣ=−ln P(Wᵣ|Yᵣ). Dentro de cada residuo hay a lo sumo (k+1)(1+u) palabras con retraso ≤k y Vᵣ≤u. Las de sorpresa >x tienen masa condicional individual <exp(−x). Por tanto

    P(Dᵣ>x) ≤ C exp(−ck)+C u^(−η)+(k+1)(1+u)exp(−x).

Tome k=⌈x⌉ y u=exp(x/2). Se obtiene supᵣ E exp(ε₁Dᵣ)<∞ para algún ε₁>0. La identidad anterior implica H(Yᵣ)=rh−D+o(1), donde D=Σₖ≥₁ H(g₁|Yₖ)<∞. La suma es positiva, pues un solo dígito ternario no fija la primera separación. En particular, mejora el error logarítmico casi seguro de la [información local](RAICES_DE_GANANCIA_ALTA.md) a un error acotado en media a cada r.

Para reconstruir Wᵣ escoja el candidato más probable. Su probabilidad de acierto es al menos exp(−E Dᵣ)≥exp(−D), por la cota de la entropía mediante la masa máxima en cada residuo y Jensen. Para reconstruir sólo el prefijo hasta r−m, elija a cada paso la separación más probable dados el residuo y las anteriores, y use F inversa. Con la historia anterior verdadera, la probabilidad media de error en ese paso está acotada por H(g₁|Yₖ), siendo k los dígitos vigentes. La unión sobre la fecha del primer error da una probabilidad de error total ≤Σₖ₌ₘ₊₁^∞ H(g₁|Yₖ), que tiende a cero.

Por último, Dᵣ converge en ley a una variable no negativa con momento exponencial. Construya una sucesión de separaciones independiente con índices enteros. Para la palabra de longitud r que termina en el índice cero, la regla de cadena expresa Dᵣ como suma de r sorpresas no negativas: el término k observa la primera separación del bloque terminal de longitud k, dada la raíz módulo 3ᵏ de ese mismo bloque. Añadir letras por la izquierda conserva los términos anteriores. Las sumas parciales crecientes tienen las leyes de Dᵣ y un momento exponencial uniforme, luego convergen casi seguramente en ese acoplamiento. Su límite tiene media D. Conjuntamente con la fecha tᵣ centrada y normalizada por su desviación estándar, el límite de Dᵣ es independiente de la normal: primero se fijan los últimos m términos, se aplica el límite central a las r−m separaciones anteriores y luego se hace crecer m, usando que el resto de las sorpresas tiene media ≤Σₖ₌ₘ₊₁^∞ H(g₁|Yₖ).

[Núcleo algebraico en Lean](VicunasPrecisionTernaria.lean) · [Cotejo por clases de separaciones y por inversión](cotejar_decodificacion.py) · [Evidencia](evidencia_decodificacion.txt).
