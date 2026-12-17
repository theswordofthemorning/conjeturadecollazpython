# Ratón, Leonas, Cigarras y Vicuñas · Primera caída en las dos fechas siguientes

17 de diciembre de 2026 · C129, B120 y A119 · [Demora](DEMORA_DIADICA.md) · [Evidencia](evidencia_caida_diadica.txt)

Sea T(a)=a/2 para a par y (3a+1)/2 para a impar en positivos, prolongado tras 1. Sea M un techo entero, h=⌊log₂ M⌋, p=log₃ 2, β=H₂(p) y B(M)=M^β/(log M)^(3/2). Para x>1 escribir τ(x) para la primera fecha con Tⁱ(x)<x, o infinito si no existe.

**Para cualquier constante fija L>0 hay Θ(B(M)) vértices aislados x en la red bajo M tales que**

    τ(x) ∈ {h+1,h+2},        máx_{0≤i≤h} Tⁱ(x) > M·exp(L√h).

El orden se mantiene al pedir solo que x sea mínimo de su componente, o al admitir todos los orígenes hasta M. En efecto, la [cota superior de pendientes](DEMORA_DIADICA.md) ya se aplica a la población más amplia. El argumento siguiente demuestra la cota inferior para todo M suficientemente grande. Las constantes pueden depender de L. El pico se refiere a T, sin afirmar que todo camino de bajadas e inversas deba alcanzar esa altura.

## El criterio de caída

Sean rᵢ los impares entre las primeras i entradas y A=⌈ph⌉. Se buscarán palabras que cumplan

    2ⁱ≤3^(rᵢ) para 0≤i≤h,    rₕ=A,    4 divide a Tʰ(x).

La barrera implica, para i≤h,

    3^(rᵢ) x ≤ 2ⁱTⁱ(x) ≤ 3^(rᵢ)(x+i).

En el paso impar se multiplica el numerador por tres y se añade 2ⁱ≤3^(rᵢ). El paso par conserva el numerador. Las dos últimas divisiones dan T^(h+2)(x)≤3(x+h)/4<x para x>3h, porque 3^A≤3·2ʰ. Esto demuestra el criterio, que [DosParesFinales](DosParesFinales.lean) certifica en Lean.

## Un bloque final con intercambios

Se fijará una constante m y se reservarán c=8+4m entradas al final de la palabra de h bits. Construirlas **en orden inverso**, leyendo desde la entrada h−1 hacia atrás. Empezar con ocho ceros. Poner Rⱼ=⌊4pj⌋. Para 0≤j<m, añadir un bloque de cuatro bits con Rⱼ₊₁−Rⱼ unos, cantidad igual a dos o tres. En sus primeras dos posiciones elegir 01 o 10, y en las restantes poner 10 o 11 según el total requerido.

El sufijo tiene d=Rₘ unos. En cualquier tramo de las últimas i entradas, el número de unos s satisface 3^s≤2ⁱ. En efecto, al comienzo del bloque j se tiene 3^(Rⱼ)≤2^(4j) y hay ocho ceros de margen. Dentro del bloque el cociente aumenta a lo sumo por (3/2)^4. Como el peso total será A, esta desigualdad demuestra la barrera en todas las fechas del sufijo.

Si y es el valor al entrar en el sufijo, su numerador al salir es 3^d y+v. Cada uno situado en la posición inversa i, numerada desde 1, contribuye a v la cantidad 2^(c−i)·3^s, donde s cuenta los unos que lo preceden en orden inverso. La congruencia

    3^d y+v ≡ 0 módulo P,      P=2^(c+2),

impone simultáneamente la palabra prescrita y la divisibilidad final por cuatro. Al mirar módulo dos se recupera la primera paridad en orden ordinario. Tras efectuar el paso y dividir la igualdad por dos se repite el argumento. [SufijoDiadico](SufijoDiadico.lean) formaliza esta lectura y el enlace de las barreras.

Cambiar 01 por 10 en el bloque j suma a v exactamente

    Δⱼ=2^(c−10−4j)·3^(Rⱼ).

Todos los cambios son independientes en el sentido algebraico de que sus contribuciones se suman, pues ningún cambio altera el peso de un bloque.

## Cobertura uniforme de los residuos

**Lema.** Existe m fijo tal que, para todo entero impar u, los residuos uv módulo P obtenidos por los intercambios tienen distancia máxima entre vecinos circulares menor que P/64.

Dividir por P y trabajar en el círculo de longitud uno. Salvo una traslación, se trata de las sumas de subconjuntos de

    θⱼ = u·3^(Rⱼ)/2^(12+4j) módulo 1,      0≤j<m.

Considerar primero cualquier sucesión infinita compatible de residuos impares de u módulo las potencias de dos. Cada θⱼ usa solo el residuo correspondiente a su denominador. Para ningún entero fijo k≥1 puede la distancia de kθⱼ a los enteros tender a cero. En efecto, si εⱼ es el resto centrado y εⱼ→0, entonces

    16εⱼ₊₁−3^(Rⱼ₊₁−Rⱼ) εⱼ

es entero y tiende a cero. Desde algún J se anula. Tomar J además con 2^(12+4J)>k. Entonces εⱼ es distinto de cero en J, por la imparidad del numerador antes de multiplicar por k. A partir de J los valores absolutos son proporcionales a 3^(Rⱼ)/16^j, que está entre 1/3 y 1. Contradicción.

Por compacidad hay un punto de acumulación α irracional o racional de denominador reducido mayor que 256. En caso contrario, con k=256! todos los puntos de acumulación darían kα entero y las distancias anteriores tenderían a cero. Un conjunto finito de múltiplos consecutivos 0, α, …, tα tiene huecos menores que 1/128. Para α racional basta el período completo. Para α irracional, por el principio del palomar algún múltiplo positivo dista de un entero entre cero y 1/256. Sus múltiplos sucesivos hasta dar una vuelta sirven.

Elegir t índices distintos donde θⱼ esté a distancia menor que 1/(1024t) de α. Las sumas parciales de estos términos aproximan los múltiplos con error menor que 1/1024. Por tanto tienen huecos menores que 1/64 y lo mismo ocurre al incluir las demás sumas de subconjuntos.

Falta que m sea uniforme. Al pasar al bloque siguiente se mantienen las sumas anteriores en el círculo y se añaden sus traslaciones. El máximo hueco no aumenta. Si hubiese residuos malos a profundidades arbitrarias, se podría escoger sucesivamente, entre los finitos prolongamientos de cada residuo, uno con descendientes malos arbitrariamente profundos. Esto daría una sucesión infinita compatible que nunca logra la cobertura, contradicción. El lema es una prueba escrita de existencia, sin fijar un valor numérico universal para m.

## Realización en el cuarto superior

Fijar m como en el lema. Poner l=h−11−c, w=A−10−d. Entonces

    w−pl=(A−ph)+19p−10+(4pm−d)

es positivo y acotado. Para h suficientemente grande se cumple 0<w<l. Elegir una palabra de longitud l y peso w que satisfaga la barrera inferior en todos sus prefijos. Como en la [familia de aislados](DEMORA_DIADICA.md), escribir

    a=⌊M/8192⌋+1+u₀+2ˡj,     x=6144a+511,     0≤u₀<2ˡ,     0≤j<K=⌊2^c/12⌋.

Todos estos x son terminales y cumplen 3M+1<4x≤4M. Para la cota superior, x≤3M/4+511+3·2^(h−c)K y 12K=2^c−4. Los once primeros pasos tienen diez entradas impares, cumplen la barrera y dan T¹¹(x)=177147a+14762. Su paso impar en u₀ permite realizar la palabra elegida con un único u₀. El parámetro j conserva esta palabra.

A la entrada del sufijo queda y=y₀+3^(11+w)j. Por tanto hay que resolver

    3^d y₀+3^(A+1)j+v ≡ 0 módulo P.

Multiplicar por el inverso de 3^(A+1) y aplicar el lema. Las soluciones para j, al variar v, tienen huecos menores que P/64, y K≥P/64. Alguna cumple 0≤j<K. [TrasladoSufijo](TrasladoSufijo.lean) prueba el efecto del traslado y la selección del aislado con primera caída en las dos fechas indicadas bajo la hipótesis de cobertura. El lema uniforme y su aplicación a los bloques se dan por escrito.

## Asegurar además el pico

En una palabra de longitud l y peso w considerar las sumas centradas Sᵢ=rᵢ−pi. Para cualquier constante D>0 hay al menos una fracción positiva, dependiente de D, de tales palabras con S_b, b=⌊l/2⌋, entre D√l y (D+1)√l. En efecto, con r en ese intervalo tras sumar pb, hay binom(b,r)·binom(l−b,w−r) palabras. Por Stirling, cada producto es comparable a 2^(βl)/l. Los términos lineales en el desarrollo de la entropía suman H₂′(p)(w−pl)=O(1) y los cuadráticos están acotados. Hay del orden de √l pesos admisibles.

Rotar cada palabra después de un mínimo de Sᵢ. La palabra resultante respeta la barrera y alcanza una suma centrada de al menos D√l, pues el mínimo es no positivo y el saldo total no negativo. Cada palabra rotada proviene de a lo sumo l originales. Quedan al menos una constante por 2^(βl)/l^(3/2) palabras distintas. Elegir D con D log 3>L. Como l=h−O(1) y T¹¹(x)>16x>12M, se logra el pico pedido. Los residuos u₀ distintos mantienen separados los orígenes después del ajuste de j. Esto prueba la cota inferior y completa el orden exacto.

## Control reproducible

    python3 -B control_caida_diadica.py --anchos 112 128 157 192 256 512 --bloques 14 --muestras 16

El [control](control_caida_diadica.py) contrasta las sumas de incrementos con la evaluación directa de la palabra y comprueba cada paso de T en ambos extremos de cada escala. Para esos seis h bastan 14 bloques. Las 192 órbitas ensayadas dan primera caída en h+1 para 112, 128 y 256, y en h+2 para 157, 192 y 512. La medición no asigna valor universal a los 14 bloques.

El [recuento por dos bloques](PICO_POTENCIA.md) determina también el orden al imponer picos de potencia de M.
