# Camaleonas · Del mínimo al máximo a peso fijo

[Frente de imitaciones](CAMALEONAS.md) · [Mínimo por peso](CUENTA_CAMALEONAS.md) · [Tamaño y primera bajada](TAMANO_CAMALEONAS.md) · [Prueba de conjunto](EspectroCamaleonas.lean)

Usamos T(x)=x/2 para los pares y (3x+1)/2 para los impares, también en los enteros negativos. Sea w la palabra de las paridades de las entradas de índices 0,…,j−1, contando incluso después de visitar 1. Tiene q unos y e ceros. Llamamos R(w) al **mínimo** número de tramos no vacíos que la cubren, cada uno desde una fase cualquiera de los ciclos de −1, −5 o −17. La palabra vacía cuesta cero. No hay ley de probabilidad.

**Para j=70 y q=41 se alcanzan todos los valores de R entre 3 y 31. El 27 da 17.** [Lean](EspectroCamaleonas.lean) certifica tanto el cálculo puntual como el intervalo de posibilidades. Variamos el origen entre positivos coprimos con tres. Para el cálculo puntual se admite también el 27, divisible por tres.

## Resultado general

Escribir F(q)=4⌊q/7⌋+⌊(q mod 7)/3⌋. Para j=q+e>0, el menor R entre los orígenes es uno si alguna de las quince fases tiene exactamente q unos en j pasos. En cualquier otro caso es máx(2,⌈(e−F(q))/3⌉). Esto se sigue de la [capacidad de los tramos](RealizarCamaleonas.lean). El mayor R es

| Condición | Máximo |
|---|---:|
| e=0 | 1 |
| q≤e y e>0 | ⌊(2q+e+2)/3⌋ |
| e>0 y e+1≤q≤e+3 | e |
| e>0 y q≥e+4 | mín(2e+1,⌊(q+7e+7)/8⌋) |

**Cada entero entre los dos extremos aparece.** La conclusión vale también sin la condición de coprimalidad. Todo testigo puede tomarse arbitrariamente grande, pues una palabra dada se realiza en una progresión de paso 2^j. No se impone x<2^j junto con la coprimalidad.

| (j,q) | Menor R | Mayor R |
|---|---:|---:|
| (70,41) | 3 | 31 |
| (654,412) | 3 | 264 |
| (569,378) | 2 | 215 |
| (449,330) | 2 | 146 |

## El lector de las quince fases

Se guardan las fases que podrían dar la próxima entrada del tramo abierto. Se empieza con el conjunto vacío. Para un bit b se eliminan las fases de paridad distinta y se avanza un paso desde cada candidata restante. Si se quedaron sin candidatas, se cobra un tramo y se procesa b desde el conjunto completo. Por ejemplo, tras un cero inicial quedan las magnitudes 5,17,34,41,68.

El [generador](control_maximo_camaleonas.py) encontró 29 conjuntos accesibles. [AutomataCamaleonas](AutomataCamaleonas.lean) comprueba dentro del núcleo de Lean las 58 transiciones contra la acción real sobre las fases. La comparación de dos estados en la misma palabra prueba que la diferencia de costes futuros es a lo sumo uno y que ampliar el conjunto inicial de candidatas nunca aumenta el coste. En particular, para cualesquiera palabras u,v,

    R(v) ≤ R(uv) ≤ R(u)+R(v).

[Lectura del recorrido](LecturaCamaleonas.lean) prueba que el algoritmo entrega un guion válido y que cualquier otro guion tiene al menos ese coste. Para la primera afirmación se reconstruye una fase compatible con cada tramo desde el final. Para la segunda se usa que un prefijo de cualquier fase cuesta a lo sumo uno y se suman los costes. Así se identifica el contador con el mínimo matemático.

## Certificados del máximo

Los tres primeros potenciales enteros de la [tabla](AutomataCamaleonas.lean) acotan, en el estado final, las cantidades

    3R−2q−e,     8R−q−7e,     R−2e.

Los potenciales empiezan en cero. En cada transición el incremento del potencial es al menos el incremento de la cantidad respectiva. Sus máximos son 2, 7 y 1. En particular

    8R + 6q ≤ 7j + 7.

Queda la franja corta e<q≤e+3. Un cuarto potencial acota 4R−q−3e. Si esta diferencia es positiva, el estado sólo puede ser 1, 2, 6 o 12. En los tres últimos casos la palabra sólo tiene unos. En el estado 1, la positividad exige q+1=e. Para comprobarlo se propaga también que en el estado 4 una diferencia no negativa exige q=e. [TechoCamaleonas](TechoCamaleonas.lean) verifica estas implicaciones transición por transición. Así, con e>0 y q>e se tiene 4R≤q+3e.

[AlcanzarCamaleonas](AlcanzarCamaleonas.lean) proporciona testigos para todas las regiones. En estas fórmulas la yuxtaposición concatena, el exponente repite y una potencia de exponente cero se omite.

- Para q<e sirve (01)^q seguido de e−q ceros. Cada grupo de hasta tres ceros cobra otro tramo.
- Para e≤q≤e+3 con e>0 sirve (01)^e seguido de q−e unos.
- Para e+4≤q≤e+8 con e>0 sirve 1^(q−e+1) 0 (10)^(e−1).
- Para q≥e+9 con e>0 tomar a=mín(e−1,⌊(q−e−9)/8⌋), b=e−1−a y r=q−e−9−8a. Sirve 1^(5+r) 0 (1⁹0)^a (10)^b 1⁵. Tras el cero inicial, cada 1⁹0 cobra dos tramos y cada 10 cobra uno. Los cinco unos finales cobran uno más.
- Con todos los bits iguales a uno basta −1.

## Por qué no quedan huecos

Mover la primera letra al final aumenta R a lo sumo en uno. En efecto, quitar la primera letra conserva una cobertura de la cola y la letra trasladada cuesta a lo sumo un tramo. Intercambiar las **dos primeras** letras también aumenta R a lo sumo en uno. Basta cubrir la cola común y usar que los cuatro pares aparecen en el diccionario.

Para intercambiar dos vecinas interiores se gira el prefijo hasta ponerlas delante, se intercambian y se deshace el giro con rotaciones hacia adelante. Así se puede ir de cualquier palabra a cualquier otra del mismo peso y longitud. En el camino del mínimo al máximo cada aumento es a lo sumo uno. Se visitan todos los enteros intermedios. [IntervaloCamaleonas](IntervaloCamaleonas.lean) formaliza este argumento. Un intercambio interior directo puede saltar de 1 a 3, como ocurre de 00111101 a 01011101.

## Comprobación

El [control](comprobar_clases.sh) compara la tabla regenerada con la de Lean. En el [cotejo](evidencia_maximo_camaleonas.txt) se ensayan todos los cortes de las 16383 palabras de longitud 0 a 13. Para cada una de las 266814 parejas con 1≤j≤729 y 0≤q≤j se propagan por el autómata conjuntos de costes alcanzables, conservando cada valor por separado. Coinciden exactamente con el intervalo predicho. El segundo control usa el mismo autómata y contrasta las fórmulas de los extremos. El primero también comprueba el autómata contra una optimización independiente.
