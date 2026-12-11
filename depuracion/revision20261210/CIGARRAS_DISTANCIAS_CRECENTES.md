# Cigarras. Cuánto tiempo requiere una distancia inicial creciente

Considérese un sitio binariamente uniforme x y el sitio 3ᵍx+d, con g≥0 impares de ventaja en el segundo. Para g=0 son dos semillas a distancia |d|. El tiempo A de encuentro exige mismo sitio y misma cuenta total de impares en el atajo T. Para un cuantil fijo 0<q<1, sea Q_q el menor h≥0 con P(A≤h)≥q. Excluido el estado que ya está fusionado,

    Q_q(g,d) ≍_q 1+g²+ln(2+|d|).

También hay un umbral para la posibilidad de encontrar a tiempo h una pareja con distancia inicial creciente. Defina δ=ln 2−(ln 3)/2>0. Para todo ε>0, uniformemente en g,

    ln |d| ≥ (δ+ε)h    ⇒    P(A≤h) ≤ C_ε exp(−c_ε h).

En sentido inverso, dados 0<ε<δ y Λ finito, hay c(ε,Λ)>0 tal que, para todo h suficientemente grande,

    ln(2+|d|) ≤ (δ−ε)h  y  0≤g≤Λ√h    ⇒    P(A≤h) ≥ c(ε,Λ).

El parámetro d es el aditivo firmado del estado. Sólo al comenzar con igual peso es literalmente una distancia entre semillas. La frontera se refiere a que la probabilidad permanezca separada de cero. El valor de la probabilidad dentro de la banda y su límite en la frontera quedan abiertos.

## El tamaño de cada cuantil

Por la [cota uniforme de Cigarras](CIGARRAS_ORDEN_DE_LA_COLA.md), basta h≥C_q(1+g²+ln(2+|d|)) para lograr la proporción q. Para la dirección inversa, si g>0, se requiere que el paseo simple desde g llegue a cero en ≤h cambios. Por reflexión y la cota binomial de Hoeffding esa probabilidad es ≤2 exp(−g²/(2h)). De aquí h≥g²/[2 ln(2/q)] cuando P(A≤h)≥q.

Además, en un encuentro equilibrado en h, con s impares adicionales para el segundo camino, la cancelación de los coeficientes de x da 3ˢd=B₁−B₂. Los aditivos de una palabra de h pasos satisfacen 0≤B≤3ʰ−2ʰ: en el siguiente paso par B se conserva, en el impar pasa a 3B+2ʰ. Luego |d|≤3ʰ−2ʰ de manera determinista. Como toda fusión persiste y un estado sin fusionar necesita al menos un paso, ambos límites inferiores dan el orden del cuantil.

## Alcance exacto al elegir la semilla

Si empezamos con igual peso (g=0), entre todas las parejas de enteros positivos que se pueden fundir a más tardar en h≥1, la **mayor distancia inicial** es

    D_máx(h) = ⌊2^(h−1)/3⌋.

Se admite distancia cero. Para una palabra con s impares en las posiciones 0≤r₁<⋯<rₛ<h, su aditivo es B=Σ 2^rⱼ 3^(s−j). Con s fijo queda entre 3ˢ−2ˢ y 2^(h−s)(3ˢ−2ˢ), poniendo los s impares al principio o al final. Dos palabras de igual peso sólo pueden realizar la distancia |B₁−B₂|/3ˢ. Para s=1 esto es a lo sumo (2^(h−1)−1)/3. Para s=2 es ≤(5/9)(2^(h−2)−1)<2ʰ/6, y para s≥3 es <2ʰ/8. El caso s=0 sólo admite distancia cero.

Para h≥3 elija una palabra con un único impar en h−1 y otra con un único impar en i, donde i=0 si h es impar e i=1 si h es par. La diferencia dividida por tres es el entero ⌊2^(h−1)/3⌋. Tome un representante positivo x de la clase de la primera palabra y el segundo x+D. La igualdad entera de numeradores hace que el segundo origen cumpla la congruencia de la segunda palabra módulo 2ʰ y por tanto que la siga. Para h=1,2 el máximo es cero. Esta construcción prueba que el extremo se alcanza en toda una progresión.

La cota extrema sólo la consigue una población escasa de distancias. Sea N(h) el número de distancias positivas distintas que **alguna** pareja consigue en h pasos. Para 0<ρ<1/2, si s≥ρh, la fórmula anterior da D<2^((1−ρ)h). Para s<ρh el número de pares de palabras es ≤(Σ_{s≤ρh} binom(h,s))²≤2^(2 H₂(ρ)h), donde H₂ es la entropía binaria. Así

    N(h) ≤ 2^((1−ρ)h) + 2^(2 H₂(ρ)h).

Por ejemplo con ρ=3/32 se cumple 2H₂(3/32)<29/32 por 32⁶⁴<2²⁹·3⁶·29⁵⁸; por tanto N(h)≤2·2^(29h/32). Para casi toda distancia D de [Y,2Y] se necesitan más de (32/29−ε)log₂Y pasos, incluso **eligiendo libremente la semilla**. Basta tomar ε>0 fijo, h la parte entera de ese plazo y dividir N(h) por Y. Ésta es una cuenta de distancias realizables por alguna semilla, distinta del cuantil analizado con semilla aleatoria.

También hay una cota inferior exponencial para el número de distancias. Considere las palabras de 16 pasos con tres impares y el conjunto de sus aditivos. Entre sus diferencias firmadas elija los dígitos c con −32768<c≤32768. Para cada una de las 27 clases módulo 27 hay **al menos 1675 dígitos distintos** en ese intervalo, por el censo exacto de los 560 aditivos. Pueden cotejarse formando las tres posiciones a mano o recorriendo todos los residuos iniciales módulo 65536.

Sea d′ una distancia firmada realizable en un horizonte h. Para cada dígito c≡−65536d′ módulo 27, la distancia entera d=(65536d′+c)/27 se puede realizar en h+16. En efecto, sean B₁,B₂ los aditivos de palabras con c=B₁−B₂. Se elige x en la clase binaria de la primera palabra. La segunda congruencia se cumple para x+d, y al acabar las dos palabras los sitios difieren en d′ con pesos iguales. La imagen de x al variar en su clase recorre una progresión de paso 27, que realiza todas las clases binarias requeridas para los h pasos posteriores. Se toman representantes suficientemente grandes para tener ambos enteros positivos. Los hijos procedentes de distintos d′ no se solapan, porque la diferencia de dos dígitos del intervalo tiene módulo menor que 65536.

Empezando desde cero hay al menos 1675ⁿ distancias firmadas a tiempo 16n. Por simetría quedan ≥(1675ⁿ−1)/2 positivas. Para los pasos sobrantes se usa persistencia. Como 1675³>2³², se obtiene

    c₀ 2^(2h/3) ≤ N(h) ≤ 2·2^(29h/32)    para todo h suficientemente grande,

con un c₀>0 absoluto. A 14 pasos, por ejemplo, el rango llega hasta 2730 y contiene exactamente 757 distancias positivas. El argumento por bloques prueba el crecimiento inferior sin extrapolar ese dato.

Si g≥1, h≥g, el máximo absoluto admisible del aditivo firmado también tiene fórmula exacta,

    max |d| = 2^(h−g)(3ᵍ−2ᵍ).

Con s impares adicionales en el sitio de peso mayor, el otro necesita s+g. La contribución positiva de su aditivo dividida por 3ˢ es a lo sumo 2ʰ[(3/2)ᵍ/2ˢ−1/3ˢ]. El corchete decrece con s porque (3/2)ᵍ≥3/2>4/3. La contribución del otro aditivo es ≤2ʰ(2^(−s)−3^(−s)), menor o igual al mismo máximo. Se alcanza con s=0, escogiendo g impares al final en el primer sitio y sólo pares en el segundo. Elija x en la clase de la primera palabra y ponga d igual al máximo de la fórmula; entonces 3ᵍx+d es divisible por 2ʰ y los valores finales coinciden. Para h<g ni siquiera se igualan las cuentas.

## La frontera exponencial en |d|

Congele las dos palabras hasta h y aplíquelas a cero. Denote los resultados por Z₁,Z₂. Ambos son no negativos y tienen E√Zᵢ≤C independientemente de h por la contracción de Cigarras. Si A≤h, se conserva la fusión y necesariamente

    |d| 3ˢ/2ʰ = |Z₁−Z₂|.

En la segunda trayectoria s es binomial (h,1/2). Si ln |d|≥(δ+ε)h, salvo un suceso de probabilidad ≤exp(−ε²h/(2 ln²3)) se tiene s≥h/2−εh/(2 ln 3). El producto de la izquierda es ≥exp(εh/2). Por Markov el lado derecho alcanza ese tamaño con probabilidad ≤C exp(−εh/4). Se obtiene la primera afirmación sin ninguna hipótesis sobre la correlación entre los dos caminos.

Para la vuelta, fije n=⌊(1−ε/(2δ))h⌋. En la segunda trayectoria, excepto con probabilidad exponencialmente pequeña, s≤n/2+εh/(4 ln 3). Por tanto |d|3ˢ/2ⁿ≤exp(−εh/4+δ). En n se congelan los dos caminos partiendo esta vez de 0 y d. Sus valores formales son Z₁ y Z₂+d3ˢ/2ⁿ. Con probabilidad que tiende a uno, ambos tienen módulo ≤h²+1, por sus momentos desde cero. En el mismo instante la diferencia absoluta de las cuentas k es ≤(Λ+4)√h con probabilidad ≥3/4, pues el cambio firmado de esa diferencia tiene valor absoluto esperado ≤√n. Estas condiciones juntas tienen probabilidad ≥1/2 para h grande.

Escribiendo el estado ahora como y,3ᵏy+dₙ desde el sitio de menor peso, se obtiene |dₙ|≤(1+3ᵏ)(h²+1) por cancelación de los coeficientes de la semilla original. En particular ln(2+|dₙ|)=O_Λ(√h+ln h). Queda una proporción fija del plazo h. Desde cualquiera de esos estados hay una probabilidad uniforme positiva de completar la fusión en ese tiempo. Se dan los detalles del uso de la [estimación por intervalos de niveles](EXPONENTES_VISITANTES.md#la-franja-crítica-tiene-probabilidad-intermedia).

1. Se usan n′=⌈a[1+ln(2+|dₙ|)]⌉=o(h) pasos. Desde esa fecha, los dos interceptos formales reiniciados en 0 y dₙ tienen momentos de raíz uniformemente acotados. Con probabilidad 1−o(1) el nivel está por debajo de (Λ+5)√h, por la cota √n′ del cambio medio absoluto de las cuentas.
2. Escriba κ=ε/(2δ). Elija N con 160(Λ+5)²/N<κ/4 y m=⌈(Λ+5)√h/N⌉. Desde cualquier nivel k entre uno y (Λ+5)√h, en [k−s,k+s] con s=min(k,m) se sale por abajo en ≤160m² pasos con probabilidad ≥1/4 para h grande. A lo sumo N salidas por abajo llevan a cero. Condicionando en cada salida se consigue el regreso, antes de gastar otra κh/3 unidades de tiempo, con probabilidad ≥4^(−N)(1−o(1)).
3. En esas O(h) fechas tras n′, por momentos y unión, con probabilidad 1−O(1/h) los interceptos están siempre entre −h⁴ y h⁴. Al igualar las cuentas la distancia física es ≤2h⁴ en ese suceso. Desde el regreso quedan al menos κh/3 pasos con una probabilidad de fallo O((1+ln h)/√h), por el teorema de Cigarras y la ley fresca en cada clase de regreso. Así se puede tomar c(ε,Λ)=4^(−N)/4 para h suficientemente grande.

Para g=0 esto sitúa el umbral, en pasos por logaritmo natural de la distancia, en 1/δ. La ausencia exponencial por encima de la frontera y la cota positiva bajo ella son afirmaciones uniformes sobre clases binarias. La revisión bibliográfica del repositorio sitúa los resultados para desplazamientos fijos. [Antecedentes](../revision20261209/LECTURAS.md).

[Control de los aditivos por todas las palabras](cotejar_distancias_cigarras.py) · [Lemas Lean](CigarrasOrdenCola.lean) · [Evidencia](evidencia_distancias_cigarras.txt). El argumento de cuantiles y el paso por los intervalos tienen prueba escrita.
