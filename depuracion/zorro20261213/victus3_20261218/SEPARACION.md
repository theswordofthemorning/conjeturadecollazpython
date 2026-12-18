# Ratón y Vicuñas · Dónde se decide una reunión tardía

18 de diciembre de 2026 · [Perfil de los padres](PERFIL.md) · [Inversiones](PUENTES.md) · [Desfase de dos trayectorias](SESGO.md)

## 1. El ensayo

Trabajar con T en positivos, mitad en el par y (3x+1)/2 en el impar, prolongado tras 1. La ley de partida es la densidad natural dentro de un padre n=a+9·2¹⁶v, v≥0. Escribir λ=log₂3, α=1/λ, p=1−α. En la palabra U del origen usar Sᵢ=Kᵢ−αi con Kᵢ el número de letras impares hasta i. El precio después de i pasos es 3^Sᵢ. Fijar t y el peso w=Kₜ. Se pone x=w−αt. Para un visitante se pide un entero de [1,n) con cualquier tiempo de llegada al sitio considerado.

En el corte t≥16 el centro z=Tᵗn es una unidad ternaria. Con c=z mod 3 escribir

    y_δ = 3^δ z + η_δ,    δ=−1,0,1,    η_δ=−c/3,0,c, respectivamente.

En el ensayo central e=1 se falla si el centro recibe visita. El ensayo e=3 falla si hay visita al centro o a ambos lados. En términos de los [primeros relojes](PLAZO.md) quedar vivo es J>t o J₃>t, respectivamente. Usamos la conservación del segundo ensayo. Para n grande los tres sitios son positivos a t fijo.

Los sitios y_δ, la barrera y la legalidad se estudian bajo la siguiente ley. Se leen t bits independientes con probabilidad impar α, se exige el prefijo de 16 bits del padre y se toma v uniforme en los restos ternarios, con coherencia entre precisiones sucesivas. No se renormaliza la masa del prefijo. Escribir P* para esa ley antes de restringir. Con t y w fijos el paso a la densidad del padre se reduce a un factor constante sobre las palabras. En efecto, fijado el prefijo, los bits restantes son equitativos en densidad y los residuos ternarios de v son independientes de todos esos bits por el teorema chino del resto.

Una inversión en y_δ es la lectura desde el sitio de una palabra por los pasos z′↦2z′ y z′↦(2z′−1)/3. Es legal cuando se cumplen las divisibilidades. Su ganancia G es el precio de la palabra hacia delante, 3ˡ/2ᵈ si tiene l impares y longitud d. Fijadas la palabra U y una inversión legal, el posible visitante es una función afín de n y es entero positivo para los n suficientemente grandes de la progresión. Será menor que n si

    G > 3^(x+δ).                                                       (1)

Si G<3^(x+δ) no servirá. En igualdad se decide por las constantes aditivas. La igualdad exige d=t y l=w+δ. Para relojes acotados esto es un cálculo en progresiones. Para quitar la cota en los relojes de los visitantes, a t fijo, usamos [imagen pequeña](../../revision20261209/VISITAS_SIN_TOPE.md). Cada sitio es inyectivo en cada una de las finitísimas palabras U y está acotado por una constante por n. De este modo, también para las uniones infinitas, la densidad coincide con la probabilidad de los ensayos por inversiones en la ley de residuos, incluyendo los empates y los dos lados. En particular, fuera de un nulo se puede usar el test afín de cada palabra finita. Estas afirmaciones se refieren a la densidad, sin asegurar el mismo descarte en un conjunto finito de excepciones independiente de la palabra.

**Ensayo por extremos** a profundidad L≥16 y t>2L. Se pide todo lo siguiente.

1. Sᵢ≥0 para i≤t.
2. J>L. Sólo se examina el centro en L, también para e=3.
3. Desde el final, tomar las últimas L letras, con o impares. Ensayar (1) en el centro con l≤o. Si o≥1, ensayar también los lados con l≤o+δ. En e=1 excluir un éxito en el centro. En e=3 excluir un éxito en el centro o éxitos en ambos lados. Con o=0 se omite el ensayo lateral.

La segunda condición usa sólo el prefijo y los residuos ternarios. En la tercera z módulo 3ᵒ se lee sólo en el sufijo. Para los lados quedan exactamente las precisiones indicadas al dividir o multiplicar por tres. Ninguna igualdad puede entrar en la tercera condición para t grande con x acotado y L fijo. Es un ensayo finito, porque para (1) se debe tener d<λ(l−x−δ). En contraste, el reloj del visitante en la segunda condición sigue libre.

**Lema de separación.** Para M fijo, 0≤x≤M y cualquiera de los padres, la masa P* de los orígenes de peso w que pasan el ensayo por extremos sin estar vivos es

    o_L(1) (t+1)^(−3/2).                                             (2)

El sentido de (2) es tomar el límite superior en t, uniformemente en los pesos indicados, y luego L→∞. Los orígenes vivos de ese peso pasan el ensayo. Para esta última afirmación, la caída en cualquier fecha ≤t da visita al centro en t, y un precio <1 a fecha fija implica caída en densidad. También una visita al centro en L se conserva siempre.

## 2. Reducciones para un falso positivo

Basta contar palabras con Sᵢ≥0 y Sₜ=x. Llamar q=q_U al desplazamiento de entrada definido por U(n)=3ˣ(n+q). Por [Puentes, §2](PUENTES.md#2-cuántas-palabras-de-partida-hay), usando x≤M en lugar de λr−k acotado, se puede exigir q≤Q perdiendo una masa ≤C_M Q⁻¹(t+1)^(−3/2). La misma prueba sirve en unidades logarítmicas de base tres, pues sólo cambia la escala de las alturas. Cuando se acote una pérdida sobre todas las palabras, se puede olvidar el prefijo fijado del padre.

Si el ensayo por extremos acepta por error, hay al menos un sitio y_δ con visitante real cuyo test de sufijo no dio éxito. En efecto, una visita al centro obliga a revisar el centro, y si los dos lados tienen visitas y se omitió la pareja falta al menos uno de los dos éxitos individuales. Fijar tal sitio. En una de sus inversiones detenerse en el **primer** instante de ganancia ≥3^(x+δ), incluida la palabra vacía. Existe por el criterio afín. Si hay igualdad y el visitante de ese prefijo no sirve, se **conserva la inversión completa** para el apartado 5. Cada origen menor de la inversión completa pasa por el entero de cualquier prefijo leído hacia atrás.

Fijar un entero grande m. A L grande se puede exigir o≥m+1. En efecto, para cada sufijo de L letras el prefijo que completa el peso y la barrera cuesta a lo sumo C_M(1+L)(t−L+1)^(−3/2) por (1) de [Renovación](RENOVACION.md). La cola binomial o≤m es exponencialmente pequeña en L a m fijo. Con o≥m+1, toda parada con l≤m ya habría dado éxito. En esos pesos la igualdad es imposible para t suficientemente grande. Por eso basta tratar l>m y una primera parada en letra impar. En el lado izquierdo, si el umbral era inferior a 1, la palabra vacía ya daba éxito.

## 3. Inversiones que se detienen lejos de ambos extremos

Para m<l<w−m, la longitud de la primera parada es d=λl+O_M(1). Todos los logaritmos de ganancia anteriores están bajo x+δ y el último está a distancia acotada de ese umbral. La masa total de estas palabras inversas, ponderando cada una por αˡp^(d−l), es ≪_M(l+1)^(−3/2). Se aplica (1) de Renovación a la marcha opuesta desde el umbral, hasta justo antes de la última letra. Hay O_M(1) largos y el extremo es acotado.

Cada palabra inversa especifica un residuo del centro z módulo 3ˡ, con multiplicidad a lo sumo seis al incluir la elección de c y la posible pérdida de una cifra de la derecha. Para esa clase partir U justo antes de sus últimos l impares. Sea a la longitud del primer tramo, u=Sₐ≥0 su altura y T′=t−a el largo del sufijo. Entonces

    u=w−l−αa,       T′−λl=λ(u−x).

Al escribir la función afín del sufijo como (3ˡn′+e)/2^T′, el residuo fija e módulo 3ˡ. Su desplazamiento e/3ˡ es ≤Q·3ᵘ porque es la parte final de q multiplicada por el precio del prefijo. Por [unicidad de la palabra](PUENTES.md#1-palabras-y-objetivo) hay O_Q(3ᵘ) sufijos. Cada uno pesa p^(T′−d) veces lo que pesa la palabra inversa, a lo sumo C_M p^(λu). El primer tramo tiene masa ≪(1+u)(a+1)^(−3/2). Como 3p^λ=(2p)^λ<1, se obtiene

    ∑_{0≤a≤λ(w−l)} (1+u)(3p^λ)ᵘ (a+1)^(−3/2) ≪ (w−l+1)^(−3/2).

Basta separar a en dos mitades. Sumando en l, toda esta pérdida es

    ≪_{Q,M} (m+1)^(−1/2) (t+1)^(−3/2).                            (3)

En este paso no hay ningún factor por la longitud L reservada en cada extremo.

## 4. Inversiones que se acercan al peso de la palabra del origen

Para w−m≤l<w−1 conservar la primera parada. Para l≥w−1 cortar en el impar w−1, aunque todavía no se cumpla el umbral. Escribir l′ para el nuevo peso, y t+j para el largo de esta inversión recortada. Aquí 1≤w−l′≤m. Todos los precios parciales de la inversión recortada están bajo una constante B_M por la primera parada y el sobrepaso de un paso. Por ello j está acotado inferiormente en términos de m,M. Si l′<w−1 también está acotado superiormente, por ser entonces una primera parada.

Consideremos el caso l′=w−1 y j>J₀ grande. Para llegar al umbral queda por ganar un factor al menos 3^(1+δ)2ʲ≥2ʲ. Dada U, dentro de la clase binaria del padre el sitio y_δ tiene paso una unidad ternaria por 3^(2+w+δ) en el parámetro libre. Al cortar en l′ se han consumido l′ cifras. Si la inversión es legal, la masa ternaria de posibles prolongaciones queda acotada por

    3^(2+w+δ−l′) · 4^(−j) ≤ 81·4^(−j).

Usamos el [potencial de primer cruce](PLAZO.md#4-el-resto-de-las-inversiones-cuesta-poco), primero hasta largo finito y después por unión creciente. La inversión recortada es legal para toda la clase binaria o para ninguna, pues l′≤w−1.

Para sumar estos costes, cada palabra inversa hasta l′ fija a lo sumo seis restos de z módulo 3^l′. Por q≤Q, el término entero de U está en [0,Q3ʷ]. Hay O_{Q,m}(1) opciones para U por palabra inversa. El cociente entre los pesos inclinados de U y la inversión es

    (α/p)^(w−l′) p^(−j).

Aplicar (1) de Renovación a la trayectoria de log₃ B_M menos log₃ de la ganancia inversa. A longitud t+j el extremo es jα+O_{m,M}(1). La masa inclinada de estas inversiones es ≪_{m,M}(1+max(j,0))(t+1)^(−3/2). Así, el coste de j>J₀ está acotado por

    C_{Q,m,M} (t+1)^(−3/2) ∑_{j>J₀} (1+j)(4p)^(−j).               (4)

Para j≤J₀ se puede pedir que el desplazamiento de entrada q′ de la inversión recortada sea ≤Q′. Se pierde a lo sumo C_{Q,m,M,J₀}(Q′)⁻¹(t+1)^(−3/2). En efecto, si Gᵢ es la ganancia inversa al paso i, entonces q′=∑_{paso i impar}Gᵢ/(3G_final) y G_final está separado de cero. La integral de ∑ Gᵢ en las trayectorias inversas con la barrera y los extremos acotados es ≪_{m,M,J₀}(t+1)^(−3/2) por la doble aplicación de (1) en i de [Puentes, §5](PUENTES.md#5-dos-controles-adicionales-de-las-inversiones). Se usa el mismo conteo por residuos y el cociente de pesos anterior.

## 5. Una reunión de caminos largos se detecta cerca del principio

Queda una palabra inversa recortada de largo t+j, peso l′ y desplazamiento q′. Denotar por m′ el entero al que llegó la inversión, aunque todavía no sea menor. En consecuencia T^(t+j)m′=y_δ. La igualdad afín da

    m′ = 3^(w+δ−l′) 2ʲ n + d,
    d  = 3^(w+δ−l′) 2ʲ q + 2^(t+j)η_δ/3^l′ − q′.

Con las cotas fijadas, d es acotado independientemente de t. Además w+δ−l′≥0 y j está acotado. La integridad de n,m′ implica que d tiene denominador una potencia de dos acotada. Queda una lista finita de transformaciones. El razonamiento vale en la ley de residuos, pues cada inversión finita legal se realiza en enteros positivos arbitrariamente grandes.

Se aplica [el reloj con sesgo](SESGO.md#1-el-reloj-con-sesgo). Alinear avanzando j pasos en m′ si j≥0 y −j en n si j<0. En el primer caso los j bits de m′ están fijados por d porque el coeficiente contiene 2ʲ. En el segundo se separan los primeros −j bits de n. El estado alineado es de una lista finita y el resto de las letras de n, antes de imponer el puente, tiene ley Bernoulli α. En el final el estado es (δ,η_δ), por la diferencia de pesos y la igualdad de sitios.

* En los lados ese estado impide toda sincronización previa. La pérdida por el lema de regreso es menor que cualquier potencia negativa de t.
* En el centro, sincronizar con fecha de n a lo sumo L contradiría J>L. En efecto, el visitante de la **inversión completa** pasa por m′ y desde allí sigue la trayectoria ya sincronizada. Este argumento incluye la igualdad de precios.
* Para una primera sincronización en fecha i>L del origen, con i≤t/2, el lema de regreso cuesta ≪exp(−c i^(1/4)) para el primer tramo, pues hay a lo sumo un desfase inicial fijo. El resto del puente hacia x cuesta ≪_M(1+i)(t+1)^(−3/2) por (1) de Renovación. Para i>t/2 basta sumar las colas del lema de regreso sin cobrar el resto de la palabra. Si nunca se sincroniza antes del final, se usa también la cota en el final.

Tras multiplicar por (t+1)^(3/2) esta pérdida tiende a cero en el orden indicado en (2). No se condicionó la ley inclinada a la existencia de una inversión. Se tomó una unión sobre la lista fija de estados posibles.

Primero aumentar Q, después m en (3), después J₀ en (4) y Q′, y por último L. Todas las cotas se mantienen al fijar cualquiera de los 6800 prefijos. Esto prueba el lema de separación.
