# Ratón y Vicuñas · Peso de las entradas por las ramas laterales

18 de diciembre de 2026 · [Fuente](FUENTE_GANADORA.md) · [Separación](RAMA_LATERAL.md) · [Densidades y conteos](CILINDROS.md)

## 1. Densidad a lo largo de una subida

Usamos T en positivos, mitad en pares y (3x+1)/2 en impares. Se trabaja en la ley P★ de la [fuente ganadora](FUENTE_GANADORA.md), con trits iniciales ξ de Haar π y bits independientes de probabilidad impar 3/4. Se escriben Gᵢ para el precio, ξᵢ para los trits de cada sitio, M para el mejor precio inverso y A={J=∞} para la ausencia de visitante afín menor a toda fecha. Sin condicionar esta ley defínase

    Wᵢ=ρ(ξᵢ)/Gᵢ,

donde ρ es la densidad de la [ley de Syracuse](CILINDROS.md#1-qué-se-importa-y-qué-hace-falta) con **bits justos** respecto de π. Por la descomposición de esa serie en su primera letra,

    ρ(y)=ρ(2y)/2 + 1_{y≡2 mod 3} (3/2)ρ((2y−1)/3)                       (1)

casi en todas partes. Todos los cambios en un número finito de letras son absolutamente continuos en sus dominios. Se pueden omitir simultáneamente los nulos en todas las fechas y palabras finitas. En la suma de (1) uno de los términos es el de la trayectoria recorrida. Por tanto Wᵢ es no decreciente.

**Resultado.** En A el límite W es positivo y finito casi seguramente. Tiene todos los momentos finitos sobre A, y para p≥1 finito,

    ∥1_A(W−Wⱼ)∥ₚ ≪ₚ exp(−cₚ j/log₂(j+2)).                             (2)

Si K→∞ y μ=(3/4)ln 3−ln 2,

    K² π(ρ>K) → E★[1_A W²]/(2μ).                                      (3)

La existencia y positividad de la constante de (3) son resultados de [Weaver 146, §8](https://rstation.ai/problems/collatz/papers/146/v1). La fórmula de aquí distribuye la constante según la fuente. En particular, si se exige además que la fuente de M pertenezca al padre a y tenga al menos 16 letras, el segundo miembro lleva el factor adicional 1_{Bₐ} dentro de la esperanza. Este sumando es positivo para **cada** uno de los 6800.

## 2. Una cota simultánea para densidades y poblaciones

Considerar una función Z igual a ρ o a s D_{s,∞} para cualquier s>0, donde D cuenta todas las inversiones con precio final ≥s, incluida la vacía si procede. Para p>2 y a≥1,

    ∫_{M≤a} Zᵖ dπ ≪ₚ a^(p−2),                                        (4)

uniformemente en s. En efecto, en M≤a todo prefijo legal está bajo a. El conteo coincide allí con el de máximo limitado. Para la densidad, cualquier prefijo de la secuencia de Syracuse es legal en el valor límite ternario. Así la restricción de ρ a ese conjunto coincide casi en todas partes con la restricción de σ_a. Aplicar (4) y (5) de [Cilindros](CILINDROS.md). Para a<1 el dominio es vacío.

En el paso i≥1, si se puede deshacer desde ξᵢ una primera letra distinta de la recién recorrida, escribir y′ para ese sitio alternativo y b para el multiplicador de la rama, 1/2 o 3/2. Se estudia

    Uᵢ = 1_{J>i} (b/Gᵢ) Z(y′),

tomándolo cero si falta la rama. Cuando Z depende de s se admite que s sea una función positiva determinista de i,Gᵢ y de la elección de letra en ese paso. Vale uniformemente

    ∥Uᵢ∥ₚ ≪ₚ exp(−cₚ i/log₂(i+2))      (1≤p<∞).                        (5)

**Prueba.** Basta p>2. Sobre J>i, Gᵢ es el máximo M(ξᵢ), en particular Gᵢ≥1. Fijar el número de impares de las primeras i letras y la última letra. Hay ≤2(i+1) opciones. Queda dado g=Gᵢ. Por la [identidad de la fuente (2)](FUENTE_GANADORA.md#2-la-identidad-sin-aproximar), la medida de ξᵢ sobre estos sucesos está dominada por g²π. Al pasar a y′ sigue dominada por g²π, pues la transformación en su dominio lleva Haar a Haar o a un tercio de Haar. Además M(y′)≤g/b por concatenación.

En una opción fija la integral sin renormalizar de Uᵢᵖ está por tanto acotada por

    g²(b/g)ᵖ ∫_{M≤g/b} Zᵖ dπ ≪ₚ 1.

Si M(y′)≤(g/b)2^(−γ i/log₂(i+2)), en la misma cuenta se gana 2^(−(p−2)γ i/log₂(i+2)). El caso complementario implica una inversión de la [rama lateral](RAMA_LATERAL.md) por encima de su umbral. Su probabilidad es O(exp(−c i/log₂(i+2))). Cauchy con el momento 2p recién acotado da (5) tras sumar las opciones. No se usa independencia entre los dos hijos de una raíz.

Para Z=ρ, en A vale Wᵢ−W_(i−1)=Uᵢ. Además M(ξ)=1 en A y W₀ tiene todos los momentos sobre A por (4). Sumar (5) por Minkowski da existencia y (2), absorbiendo la suma de la cola con un exponente menor. En A la primera letra es impar pues la par daría una caída. ξ₁ es unidad y ρ es positiva casi en toda unidad por [Cilindros, §5](CILINDROS.md#5-primer-cruce-descendente-en-una-unidad). De ahí W≥W₁>0 en A salvo un nulo.

Otro término que se usará al contar sitios es la contribución ≤c/Gᵢ del propio sitio. Sobre J>i sus normas Lᵖ se suman incluso con caída exponencial. Basta separar Gᵢ≥2^(νi/2), ν=(3/4)log₂3−1, y usar en el resto Gᵢ≥1 y la desviación binomial.

## 3. La constante ponderada

En la identidad de la fuente, con h=L(z), vale ρ(z)/M(z)=W_h. Para cada u>0, sobre M>uK normalizar la masa por K². Por [Fuente, §3](FUENTE_GANADORA.md#3-límite-de-las-marcas) la marca de cualquier suceso fijo de los bits completados y los trits tiene medida límite P★ restringida a A dividida por 2μu². En particular los rectángulos con M/K>v≥u y cualquier marca fija tienen límite con denominador 2μv².

Se puede reemplazar W_h por W en esta ley. En efecto, las fechas posibles satisfacen h≥ln(uK)/ln(3/2). La masa sobre A complementario tiende a cero por la afirmación para marcas fijas. En A la probabilidad de que algún W_h con h≥j difiera del límite en más de ε tiende a cero al crecer j, y se puede aplicar el mismo resultado para cada j fijo. Se entiende W=0 en el complemento de A cuando se necesita un valor en todo el espacio.

Así la ley límite de M/K y W_h sobre M>uK es el producto de v^(−3) dv/μ en v>u y de la ley de W con masa restringida a A. Se puede incluir una marca de fuente en cualquier Bₐ. La frontera vW=1 no tiene masa, por la densidad en v. Integrar sobre vW>1 y luego tomar u→0 da la constante de (3). La parte omitida M≤uK cuesta a lo sumo Cₚ u^(p−2) en la masa escalada, por (4) con ρ y Markov para cualquier p>2.

La división entre los padres se basa en el precio ganador con desempate por origen. No determina si alguno de esos orígenes físicos carece de un compañero menor en su órbita completa.
