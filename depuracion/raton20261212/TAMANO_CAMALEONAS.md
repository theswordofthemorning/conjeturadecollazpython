# Camaleonas · Tamaño del origen con un número creciente de tramos

[Espectro de tramos](ESPECTRO_CAMALEONAS.md) · [Cota opuesta](CUENTA_CAMALEONAS.md) · [Tres proporciones pendientes](TRES_NIVELES.md) · [Orden a peso fijo](MITADES_CAMALEONAS.md) · [Control](control_maximo_camaleonas.py) · [Evidencia](evidencia_maximo_camaleonas.txt)

En los positivos, T(x)=x/2 cuando x es par y (3x+1)/2 cuando es impar. Sea y=T^j(x), sea q el número de impares en las entradas 0,…,j−1 y sea m el mínimo de tramos necesarios para cubrir esas paridades con las quince fases de −1, −5 y −17. Se puede seguir después de 1. Todos los enunciados son deterministas. Se cuentan tramos y hay m−1 cambios interiores si j>0.

**Si las j entradas son distintas y mayores que 1, el origen satisface**

    log₂ x ≥ log₂ y + (4/3)(log₂ 3)(m−βj) − (7/6)log₂ 3 − (1/6)log₂(q+1),
    β = (7−6 log₃2)/8 = 0,401802684821…

Por tanto, superar β en una cantidad fija en la proporción m/j exige un origen exponencialmente grande en j. Se permite que m crezca con j. La cota sale de las paridades y del producto a lo largo de la órbita. No requiere abc, Evertse ni hipótesis sobre la distribución de los bits.

## Prueba con enteros

Supongamos que las j entradas son distintas y valen al menos 2k, con k≥1. [TamanoCamaleonas.lean](TamanoCamaleonas.lean) demuestra

    k (2^j y)^6 3^(8m) ≤ (k+q) x^6 3^(7j+7).                        (1)

Para verlo, ordenar las entradas impares como u₀<…<u_{q−1}. Al ser distintas, uᵢ≥2(k+i)+1. Para r≥1 y u impar con u≥2r+1 se tiene

    r (3u+1)^6 ≤ (r+1) (3u)^6.

La razón (3u+1)/(3u) disminuye al crecer u. En u=2r+1, restar el lado izquierdo al derecho da

    729 + 5381r + 15624r² + 22140r³ + 15120r⁴ + 3888r⁵.

El [producto ordenado](ProductoImpares.lean) con r=k+i da una corrección telescópica de a lo sumo (k+q)/k. Multiplicando las identidades de T en el orden de visita se obtiene

    (2^j y)^6 / (3^q x)^6 = ∏ᵢ ((3uᵢ+1)/(3uᵢ))^6 ≤ (k+q)/k.

Al sustituir [6q+8m≤7j+7](TechoCamaleonas.lean) resulta (1). Tomar k=1 y logaritmos da la cota anunciada. Si y es menor que todos los sitios anteriores, no se puede repetir una entrada, porque el mismo final ya se habría visitado antes. Esto cubre tanto la primera llegada a 1 desde x>1 como la primera bajada estricta.

## Las primeras bajadas tienen dos límites distintos

Si j es el primer tiempo con y<x, la última operación divide entre dos y 2y≥x. La [forma entera](PrimeraCamaleonas.lean) de la cota superior es

    2^(6j) 3^(8m) ≤ 64 (q+1) 3^(7j+7).

Junto con la [cota inferior anterior](CUENTA_CAMALEONAS.md#la-constante-de-descenso) queda

    (7−11 log₃2)j/21 ≤ m ≤ βj + 7/8 + log₃(64(q+1))/8.

Los dos coeficientes lineales son óptimos cuando j crece. La cota superior **no** dice que m/j≤β para todo j finito. Por ejemplo, una primera bajada de 32 pasos puede necesitar 13 tramos, es decir, 40,625 %.

### Construcción del borde superior

Sea a≥1. Tomar n mínimo con n≥1 y 3^(9a+n)<2^(10a+2n). Equivale a

    n = ⌊a log_(4/3)(3⁹/2¹⁰)⌋ + 1.

Tomar la palabra (1⁹0)^a (10)^n. En el [lector de fases](BordeCamaleonas.lean) termina cada bloque en el mismo estado. Cada 1⁹0 cobra dos tramos y cada 10 uno. Así

    j=10a+2n,   q=9a+n,   m=2a+n,   8m+6q=7j.

En cada prefijo propio de longitud i con s unos se cumple 3^s≥2^i. Es inmediato en las subidas. En las parejas finales, el factor cae por 3/4 al completar cada una y la primera caída bajo uno sucede al completar la última, por minimalidad de n. Ningún sitio anterior ha descendido respecto a x.

Hay orígenes arbitrariamente grandes coprimos con 3 con esa palabra. Basta tomar uno mayor que 3^j. La desigualdad 2^j y≤3^q x+3^j da y<x. [PrimeraCamaleonas.lean](PrimeraCamaleonas.lean) certifica esta existencia bajo las dos comparaciones enteras que escogen n. Al crecer a, la razón 3^q/2^j queda entre 3/4 y 1, por lo que q/j tiende a log₃2 y m/j tiende a β. El paso a los límites reales y la interpretación logarítmica de (1) son escritos.

## Un criterio que no presupone entradas distintas

[CriterioCamaleonas.lean](CriterioCamaleonas.lean) da dos reglas. Se usa el [control hasta 205](FrecuenciaSesentaTres.lean) y el reloj sigue tras visitar 1.

1. Para cada x≥1, llegar a 1 equivale a que exista j con

       400m ≥ 161j + 350 + 189(⌊log₂ x⌋+1).

   En ese caso se llega antes o en j+80. En efecto, si esa llegada no ocurre, el producto de pasos acotado para sitios ≥206 implica 63j<100q+63(⌊log₂ x⌋+1). Al combinar con 8m+6q≤7j+7 se contradice el criterio. Si ya se llegó en t pasos, los siguientes 2r pasos alternan 10 y el lector necesita al menos r tramos en el recorrido completo. Sirve r=3(t+⌊log₂ x⌋+4) y j=t+2r.

2. **Collatz equivale a que para cada x≥1 haya algún j con 400m>161j+350.** Si se cruza este umbral, o ya se alcanza 1 hasta j+80 o T^j(x)<x. En efecto, en ausencia de ambas cosas, la desigualdad del producto daría 63j≤100q. Por inducción fuerte basta el umbral universal. El sentido inverso se deduce de la regla 1.

La segunda regla no presupone una cota de tamaño del origen. Un cruce aislado del umbral más bajo sólo da la alternativa descrita. No certifica por sí solo la llegada de ese origen.

## Qué queda sin resolver

La cuenta de tramos aporta una condición sobre el orden de las paridades. En (1) se ha sustituido q por una cota superior. Si ya se conoce q, el producto anterior a esa sustitución es al menos igual de fuerte. En particular la primera de las [tres proporciones](TRES_NIVELES.md) admite como máximo (2106k+7)/8 tramos, y las otras dos admiten proporciones aún menores. Para cerrar esos mínimos falta una desigualdad que distinga orígenes pequeños con el **mismo** peso. Tampoco se ha probado el cruce del umbral universal para todo x.

La [estimación anterior con R fijo](PRECIO_DE_LAS_IMITACIONES.md) da un exponente más alto en su régimen. Como antecedente para complejidad creciente, el [preprint de rStation, teorema 9](https://rstation.ai/problems/collatz/papers/15) trata diccionarios periódicos de exponentes en el reloj de impares y usa estimaciones de subespacios. Aquí se cuenta cada aplicación de T, incluidas las divisiones. Ninguna de las dos cotas de este capítulo invoca ese preprint.

## Cotejo

El [control](control_maximo_camaleonas.py) construyó testigos de primeras bajadas para a=1,2,8,100 mediante inversión de paridades y verificó cada sitio. Contrastó (1) en 205771 prefijos sin repeticiones de los orígenes 1,…,4096 hasta la primera llegada a 1, con k igual a la mitad entera del mínimo de las entradas. Entre esos orígenes, 150 cruzaron el umbral universal antes de su primera visita a 1. Los 150 habían bajado al cruzarlo. El 27 llega en 70, cruza el umbral universal en 194 y el individual en 218. El [cotejo finito](evidencia_maximo_camaleonas.txt) no atribuye rapidez al criterio.
