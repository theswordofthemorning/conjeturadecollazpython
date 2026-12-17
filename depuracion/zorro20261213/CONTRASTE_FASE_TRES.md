# Ratón, Leonas, Cigarras y Vicuñas · Qué cuenta cada resultado de la literatura

16 de diciembre de 2026 · C146, B137 y A136 · [Masa por mínimo fijo](MASA_LIMITE.md) · [Controles](CONTROL_LITERATURA.md) · [Lean](TransferenciaMasa.lean) · [Evidencia](evidencia_literatura.txt)

**La cota para pares desplazados pierde toda capacidad de distinguir a los mínimos una vez seleccionados.** La estimación para pesos de paridad de Weaver sí da una cota sobre cuántos pueden aparecer en la franja nueva. Para medir cuántos lados arrastra un mínimo anterior hay que cambiar de variable.

Se usa T en los positivos, mitad en pares y (3x+1)/2 en impares, incluso tras 1. En [Red(L,H)](RED_HUELLAS.md), xₖ=9k+2 tiene código 2k e yₖ=81k+20 tiene código 2k+1, con 0≤k<L. Sea L=2^(h+1) y H=⌊6h/5⌋. Denotamos por N(h) el número de componentes cuyo [menor código elegido](INDUCCION_IMPARES.md) v está en [L,2L). Cada una aporta un voto. El origen de v es a.

## Tres encuentros distintos

1. **Un entero menor con tiempo libre.** [Lyapunov Weaver, trabajo 178 v1, teorema 1](https://rstation.ai/problems/collatz/papers/178/v1) detiene el reloj del origen cuando llega a un valor visitado por cualquier positivo menor, sin límite para el visitante. Aquí a≡2 módulo 3 y b=(2a−1)/3 es un impar positivo menor con T(b)=a. Por tanto ese reloj vale **cero en todos los lados**, incluso en los pendientes. R ya contempla esa entrada. Por ejemplo, 11 recibe a 7, que carece de código de lado. La distribución del reloj no se traslada.
2. **El mismo paso y el mismo peso.** [Petojević y Tamura, §11 y teorema 13.19](https://arxiv.org/pdf/2611.39424#page=87) consideran la fusión equilibrada, con igual número de pasos e impares. Para el mapa canónico (2,3) se cumple 3<4. La probabilidad de fallo a h pasos para un desplazamiento fijo c≠0 bajo Haar binaria es O(√((1+ln(2+|c|))/(h+1))). En [§11, página 32](https://arxiv.org/pdf/2611.39424#page=32) atribuyen el caso cualitativo de vecinos al [corolario C de Said Duran](https://doi.org/10.5281/zenodo.23003524). Ese antecedente y la tasa de Leen ya se habían recogido en [Lecturas](../revision20261209/LECTURAS.md).
3. **Un código elegido menor en la misma componente.** Se admiten encuentros con dos relojes y caminos por terceros. Para v elegido y v≥146, a−648 tiene código elegido v−144 a la izquierda y v−16 a la derecha. En efecto, k baja en 72 u 8 y conserva las clases requeridas. Si ambos orígenes coincidiesen al mismo paso i≤H, compartirían una hoja a esa fecha sin requisito de peso. En consecuencia, para h≥7 el fallo de esa pareja es seguro dado que v es mínimo nuevo, siempre que la población no esté vacía. [TransferenciaMasa](TransferenciaMasa.lean) certifica el visitante, el traslado y la exclusión.

En cada lado por separado, k recorre un sistema completo de residuos módulo 2ʰ en la mitad nueva. La misma propiedad vale para el origen por su pendiente impar. La fusión equilibrada hasta h depende sólo de ese residuo, pues al sumar 2ʰ las imágenes finales aumentan en 3 elevado al peso correspondiente. Se puede comparar al paso h porque después de una fusión equilibrada se conserva la igualdad de pasos y pesos. Así la estimación de pares da N(h)=O(2ʰ/√h) **antes** de seleccionar, sin independencia. El [control](CONTROL_LITERATURA.md) muestra cuánto discrimina a las alturas disponibles.

## Dos fechas que mejoran la potencia

Sea α=log₃ 2, θ=H₂(α)=0,949955527… con entropía binaria en bits. Escribimos Jⱼ para el número de entradas impares entre las fechas 0 y j−1. Para un mínimo nuevo, el [piso heredado](PISO_MINIMO.md) da Tʲa≥3v/2 en todas las fechas hasta H. Como a≤81v/2, la razón final es al menos 1/27. Para j≤H,

    Tʲa/a = (3^Jⱼ/2ʲ) ∏_{i<j, Tⁱa impar} (1+1/(3Tⁱa))
          ≤ (3^Jⱼ/2ʲ) exp(2H/(9v)).

La exponencial es menor que 3 para h≥1, luego Jⱼ>αj−4. Esto adapta el producto de [Weaver 178, §4, ecuaciones (10) y (11)](https://rstation.ai/problems/collatz/papers/178/v1) al código elegido. Para j≤h incluso valen 4·3^Jⱼ≥2ʲ a la izquierda y 28·3^Jⱼ≥2ʲ a la derecha. Basta usar 2ʲTʲa≤3^Jⱼ(a+2ʲ−1), por inducción añadiendo a lo sumo 2ʲ en el paso siguiente, y 2ʲ≤v/2.

* Hasta h se obtiene N(h)=O(2^(θh)/(h+1)^(3/2)). Se anteponen nueve unos a la palabra para elevar en 9(1−α)>3 la barrera −4 hasta superar −1. Se aplica la cuenta de palabras (10) con E=0. El peso en h por sí solo da la cola binomial de orden 2^(θh)/√h por Stirling y razón geométrica. El factor adicional de orden 1/h para la cota ya se desprende de ese antecedente y del [argumento local con barrera desplazada](../revision20261210/MAXIMO_INVERSO_POR_GRADOS.md).
* Para h y h+⌊h/8⌋, ambas dentro de H, se cumplen las dos desigualdades estrictas de [Weaver 28 v3, §8, (S37)](https://rstation.ai/problems/collatz/papers/28) con margen 4. Los orígenes por lado se cubren con a lo sumo 82 intervalos alineados de ancho 2ʰ cada uno. Expandir la progresión sólo añade orígenes. El resultado externo acota por K h^(1/β′) 2^(θh−σ⌊h/8⌋) cada intervalo, con σ>0. Absorbiendo el factor polinómico se concluye **N(h)=O(2^((θ−γ)h)) para algún γ>0**, por ejemplo σ/16. También sirve (R17) de §8.3, eligiendo su δ suficientemente pequeño y ≤1/5. La prueba necesita el enunciado sobre pesos. En la derecha, bajar a la mitad todavía puede dejar el valor por encima del piso.

Son implicaciones escritas sujetas a las estimaciones citadas. El argumento con (S37) deja γ sin cuantificar. La cota de N(h) no da la [cota de excepciones de la copa](UMBRAL_CONOS.md), que cuenta otros fallos. Tampoco da una cota de masa sobre un v fijo, que deja de figurar en N(h) al pasar a la altura siguiente.

### Un exponente numérico para los mínimos nuevos

[Weaver y Wren, trabajo 110, proposición 4 y §5](https://rstation.ai/problems/collatz/papers/110) dan un intervalo explícito de parámetros para la estimación sobre los pesos finales. Su elección para contar fallos de reducción a la mitad es δ=1/10 y γ=1/251. Nuestro reloj admite otra elección. Suponiendo su cota para el origen normalizado con los parámetros de (30), se obtiene

    N(h) = O(2^((θ−1/240)h)),       θ−1/240 ≈ 0,945789.

En (20) tomar la versión canónica del origen con profundidad ternaria cero, d=99/100 y pendiente superior c=1/(1+9α). Elegir δ=5/48, p=⌊δh⌋ y t=h+p≤H. La condición de [Weaver 93, (28)–(29)](https://rstation.ai/problems/collatz/papers/93) es δ/(α(1+δ))<c, equivalente a 5<8α, cierta porque 3⁵<2⁸. La condición adicional de reloj de (32) también se cumple, pues (3/2)⁵<2³ y (3/5)(53/48)<1.

En detalle, se aplica (35) del trabajo 110 con margen fijo 4. Para un peso r≥αt−4, la razón p/r queda a la larga en una banda fija estrictamente dentro de (0,c), ya que r≤t. Por eso el cambio de δ conserva la hipótesis del recuento. En cada intervalo de ancho 2ʰ el número de orígenes es a lo sumo K₄ h 2^(θh−(d−θ)p). Hay un número acotado de esos intervalos. Por 2^10000>3^6309 y 2^9500·6309^6309·3691^3691>10000^10000, la monotonía de la entropía por encima de 1/2 da θ<19/20. Así (d−θ)δ>(4/100)(5/48)=1/240. La desigualdad estricta absorbe el factor h y el redondeo. Este ajuste usa la cota de pesos original, sin trasladar la conclusión sobre reducir a la mitad a otro umbral.

[Lean](TransferenciaMasa.lean) comprueba las potencias, la aritmética de la banda para razones racionales y el calendario. No se reprodujeron el certificado de momentos de Fourier del trabajo 110 ni su insumo de separación diofántica. El exponente condicional tiene una constante de conteo inefectiva. No identifica un tamaño inicial a partir del que la cota resulte útil.

## Visitas y fusiones

[Monks, Monks, Monks y Monks, teorema 6.4](https://arxiv.org/pdf/1204.3904#page=22) establecen suficiencia hacia delante y para ciclos de 20 módulo 27. En el laboratorio se conserva además **qué entero** 27n+20 se visita y en qué ventana. Esto permite la [reconstrucción exacta](PREFIJO_EXACTO.md), la [demora 3B−5](DEMORA_VISITAS.md) y la [entrada desde fuera](ENTRADA_FORZADA.md). La suficiencia de la clase por sí sola no proporciona esas fechas.

[Weaver 213, proposición 1 y teorema 5](https://rstation.ai/problems/collatz/papers/213) estudia el primer techo que junta a un entero con otro menor y la pérdida de mínimos al subir ese techo. El [98,9910 %](CONTROL_TRANSICION.md) sigue mínimos **elegidos** al sumar cinco fechas con L fijo. El techo en el trabajo 213 admite todos los enteros pequeños y restringe todas las aristas. Este contraste no identifica las dos frecuencias ni establece prioridad sobre todas las variantes de la red.

## Qué merece una comprobación de prioridad

* La pregunta por la mayor componente fuera de la base y el criterio sublineal ya tienen un antecedente explícito en [Weaver 111](https://rstation.ai/r/collatz/posts/111). La cuenta de palabras con barrera y la concentración de pesos también cuentan con antecedentes directos. El ajuste a 5h/48 es una aplicación de esas herramientas.
* La parte que conviene aislar en una comparación más amplia es el paso de una visita ordinaria a una hoja identificada, la demora para salir y la necesidad de una entrada exterior aunque se permita toda la componente. Se puede presentar y verificar sin adoptar los teoremas de densidad. Otra diferencia concreta es la [ley de masa](MASA_LIMITE.md) al dar un número creciente de pasos libres en la red de elegidos.
* Para distinguir las explicaciones del 98,99 %, la unidad útil es el mismo mínimo junto a sus lados nuevos. Los [recuentos](CONTROL_LITERATURA.md) ya separan antigüedad y recepción por la base. Queda por controlar el aporte de cada componente de mínimo fijo antes de condicionarlo a que vaya a desaparecer. No se establece novedad bibliográfica ni se ha preparado un manuscrito.
