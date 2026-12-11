# Cigarras. Tiempo hasta que coinciden el sitio y la cuenta de impares

Sea T(x)=x/2 en los pares y (3x+1)/2 en los impares. En una clase binaria se prolonga el prefijo con la ley uniforme. Si las cuentas acumuladas difieren en g≥0, llamamos x al sitio con la cuenta menor y escribimos el otro como 3ᵍx+d. El sitio x recorre residuos binarios uniformes. Sea A el primer paso adicional en el que coinciden sitios **y** cuentas. Hay una constante absoluta C tal que, para todo h≥1,

    P_{g,d}(A>h) ≤ C [1+g+√ln(2+|d|)]/√h.

Para dos enteros adyacentes sin condicionamiento, la proporción sin fusión equilibrada en h pasos es por tanto **Θ(1/√h)**. Para cada distancia entera fija distinta de cero vale el mismo orden. El tiempo se cuenta en pasos del atajo. La [revisión de antecedentes](../revision20261209/LECTURAS.md) recoge un equivalente más preciso de Leen y resultados de Petojević–Tamura para distancias fijas. La [nota de los dos relojes triangulares](../revision20261209/RELOJES_TRIANGULOS.md) ya acotaba explícitamente la cola en su conjunto de estados y empleaba el mismo paseo detenido. El avance aquí es la dependencia uniforme y logarítmica en el aditivo inicial, también fuera de ese conjunto. El coeficiente exacto del equivalente queda en el trabajo de Leen.

## El reloj hasta el próximo nivel cero

Con i>0, a nivel i una disparidad de paridades cambia el nivel en ±1 con igual probabilidad. Si d es par, hay un paso común, que lleva d a d/2 o (3d+1−3ⁱ)/2. Las dos prolongaciones de cada clase pasada dan una paridad de cada tipo para x, pues su coeficiente sobre el siguiente bit libre es impar. Esto vale también para el otro sitio. En consecuencia las paridades de cada trayectoria por separado son bits justos independientes, incluso después de parar en una clase finita. Los dos caminos usan los mismos bits de la semilla.

Póngase eᵢ=v₂(3ⁱ−1). Mientras 0<v₂(d)<eᵢ, cada paso común baja la valoración en uno. Para v₂(d)≥eᵢ, con v₂(0)=∞, una sola de las dos ramas la lleva a eᵢ−1: la diferencia de sus numeradores es 2d+1−3ⁱ y tiene valoración eᵢ. En la otra rama la valoración sigue ≥eᵢ. Desde esa región se espera dos pasos hasta salir, luego eᵢ−1 hasta d impar y uno para la disparidad. Al llegar a cualquier nivel i, condicionando a todo el pasado, se esperan **a lo sumo eᵢ+2 pasos** hasta cambiar de nivel. El signo de ese cambio es justo incluso condicionando a toda su preparación.

El proceso observado sólo en cambios de nivel es un paseo simple simétrico hasta cero. Si parte de g entre 0 y M, sale por M con probabilidad g/M. Antes de salir espera realizar

    G(g,i)=2 min(g,i)[M−max(g,i)]/M

visitas a i. Se obtiene resolviendo la ecuación de diferencias con valor cero en los bordes y fuente uno en i. Por la cota G≤2g y la esperanza condicional de cada estancia, el tiempo físico esperado hasta salir es ≤9gM. En efecto eᵢ=1 para i impar y eᵢ=2+v₂(i) para i par, por factorización de diferencias de cuadrados; la suma de eᵢ+2 para 1≤i<M es ≤9M/2. La probabilidad de tardar más de h en alcanzar cero es ≤g/M+9gM/h. Con M=⌈√h⌉+1, y usando la cota uno si g≥M, resulta

    P_{g,d}(primer nivel cero > h) ≤ C g/√h  (h≥1).

Esto cuenta la primera igualdad de pesos, aunque los sitios puedan ser distintos.

## Tamaño de los sitios al regresar con el mismo peso

Empecemos en (g,d). Escribimos L=ln(2+|d|), n=⌈a(1+L)⌉, con a absoluto grande. Observamos n pasos y luego esperamos la primera igualdad de cuentas, inclusive si ya la hay en n. Llamamos R a esa fecha y d′ a la diferencia de sitios allí. A tiempo n la diferencia absoluta de cuentas tiene esperanza ≤g+√n por las dos varianzas binomiales n/4 y la desigualdad triangular. Por la cota anterior,

    P(R>n+s) ≤ C(g+√n)/√s,      P(R>h) ≤ C(1+g+√L)/√h.

Para la segunda expresión se separan h≤2n y h>2n. En un camino congelamos las operaciones afines de cada rama y las aplicamos a los números formales 0 y d en vez de x y 3ᵍx+d. Cuando se igualan las cuentas totales se cancelan exactamente los coeficientes de x. La diferencia física en R es entonces la diferencia de estos dos valores formales. Para cualquiera de ellos, Z, aunque sea negativo o fraccionario, las dos ramas justas y la subaditividad de la raíz dan

    E√|Zⱼ₊₁| ≤ μ E√|Zⱼ| + 1,        μ=(1+√3)/(2√2)<1.

Elija a de modo que μⁿ√|d|≤1. Para todo j≥n, ambas esperanzas son ≤1+1/(1−μ), uniformemente en el estado inicial. Para v≥2 se trunca R en n+H con H=⌈exp(v/4)⌉. El primer término del error es P(R>n+H)≤C(g+√n)exp(−v/8). En las H+1 fechas consideradas, la probabilidad de que algún |Z| exceda exp(v)/4 es ≤C exp(−v/4) por Markov y unión. Fuera de ambos sucesos, ln(2+|d′|)≤v. Al integrar el mínimo de uno y esa cota exponencial obtenemos

    E[1+ln(2+|d′|)] ≤ C[1+ln(2+g+√L)].

La estimación usa esperanzas en fechas fijas. Evaluar directamente el momento marginal en R omitiría su dependencia de los dos caminos.

## De igualar las cuentas a la fusión

Ahora g=0. Cada etapa recorre los n pasos y espera hasta R según el procedimiento anterior. Las etapas se repiten desde la igualdad de cuentas hasta que también coinciden los sitios. Una fusión permanece en todos los pasos siguientes.

Desde distancia D=|d|>0 existe una palabra de longitud ≤a[1+ln(2+D)] que funde. Para D par se pueden elegir los dos sitios pares y dividir la distancia por dos. Para D impar ≥3 hay un bloque de dos pasos que devuelve la igualdad de pesos con distancia (3D+1)/4 si D≡1 módulo cuatro, o (3D−1)/4 si D≡3. En ambos casos D′−1≤3(D−1)/4. Con distancia uno basta elegir el sitio inferior 4 módulo 8. Se amplía a para que cada palabra quepa en n. [Construcción por residuos](VISITA_CONSTRUIDA.md).

Escriba V=1+ln(2+D). La cota al regreso da E[V′]≤C[1+ln(2+V)], así que hay M fijo con E[V′]≤V/2 para V≥M. Para V≤M tenemos E[V′]≤K y una probabilidad de fusión ≥δ=2^(−⌈aM⌉)>0 por la palabra dirigida. Elija B>2K/δ y W=B+V. Entonces para algún θ<1 independiente del estado,

    E[W′; la etapa termina sin fusión] ≤ θ W.

En la región pequeña el lado izquierdo es ≤B(1−δ)+K. En la grande es ≤B+V/2 y su cociente por B+V es ≤1−M/[2(B+M)]. Al comenzar la etapa j, contando desde cero, E[Wⱼ; viva]≤θʲW₀. Casi seguramente sólo hay finitas etapas. Su duración tiene cola ≤C Wⱼ/√h condicionada a su inicio, también para 0<h<1 aumentando C. Distribuya el presupuesto h entre ellas con hⱼ=h(1−η)ηʲ, θ²<η<1. Si la fusión tarda más de h, alguna etapa viva dura más que su presupuesto. Por unión la probabilidad es ≤C W₀/√h, al sumar la serie de razón θ/√η. Esto prueba primero la cota con peso 1+ln(2+D) en nivel cero.

Por fin, desde cualquier (g,d) se hace una primera etapa hasta R. Si R≤h/2, a partir de allí se dispone al menos de h/2 pasos. Se aplica la cota recién demostrada condicionando a R y se integra el peso de regreso. Junto con P(R>h/2), esto da la **cota uniforme del enunciado**, también cuando g=0. Todos los argumentos se aplican a prolongaciones uniformes y por ello a densidades naturales sobre clases binarias.

## Cota inferior y número de salidas

Para g=0 y d≠0 se dan exactamente v₂(d) pasos comunes antes de la primera discordancia, porque las actualizaciones son d/2 o 3d/2. Esa discordancia deja nivel uno. La probabilidad de que el paseo desde uno evite cero durante h cambios es binom(h,⌊h/2⌋)/2ʰ, por reflexión. En h pasos físicos hay a lo sumo h cambios, y la fusión no puede preceder al regreso. Así, para toda distancia inicial no nula la cola física es al menos ese cociente, de orden h^(−1/2).

Sea M el número de salidas del nivel cero por disparidad antes de fundir, incluida la inicial si la hay. Una etapa iniciada en nivel cero hace a lo sumo n salidas: desde n hasta el primer regreso no hay otra salida. Como n≤CW, la contracción geométrica anterior da E[M]≤C[1+ln(2+D)] desde distancia D. Desde un par adyacente se puede acotar además el error de truncar el recuento Mₕ en los instantes 0,…,h−1,

    0 ≤ E[M−Mₕ] ≤ C ln(2+h)/√h.

En efecto, sea S≥h la primera igualdad de pesos a partir de h y sea U=ln(2+|d_S|). Entre h y S no se cuenta salida alguna antes de S. El estado inicial adyacente tiene interceptos 0,1, así que sus momentos de raíz están uniformemente acotados en todas las fechas. El desfase esperado en h es ≤√h. Truncando S en h+⌈exp(v/4)⌉ como antes se obtiene P(U>v)≤C(1+√h)exp(−v/8) para v≥2. En el suceso A>h la probabilidad total es a lo sumo C/√h. Integrando el menor de ambas cotas (por ejemplo, partir en 16 ln(2+h)) se obtiene E[1+U; A>h]≤C ln(2+h)/√h. Después de S se aplica la cota de salidas desde nivel cero. El coeficiente C aquí es existencial; la desigualdad no proporciona todavía un intervalo numérico útil para la constante de Leen.

## Cota con constantes y sesgo del recuento de salidas

La prueba por etapas da el orden uniforme sin usar el gran censo de barreras. Hay un segundo argumento que permite fijar las constantes y mejorar el factor logarítmico anterior para el sesgo. Usamos el [certificado de capacidades](../revision20261209/COTAS_CAPACIDADES.md) y la [parada al alcanzar un nivel alto](../revision20261209/RELOJES_TRIANGULOS.md#cota-superior-efectiva-para-cada-estado-reservado). Escribimos z=d/3ᵍ y f(e)=Eₑ[M]. En toda la cadena viva rigen

    3 ≤ f(e) ≤ 28+[167+√(4+|z|)]/64,
    uⱼ₊₁ ≤ (97/100)uⱼ+pⱼ/2,     uⱼ=E[√|zⱼ|; A>j],   pⱼ=P(A>j).

Tome n el menor entero ≥0 tal que (97/100)ⁿ√|z|≤1. Entonces uₙ≤1+50/3 y E[√(4+|zₙ|); A>n]≤2+uₙ. En consecuencia la recompensa media pendiente en ese instante es <31. El nivel medio está acotado por g+√n, por las dos cuentas binomiales. Para cada plazo adicional H≥1 se tiene la desigualdad efectiva

    P_{g,d}(A>n+H) ≤ 3√2 (g+√n+31)/√H + 2200/H.

En efecto, desde un estado vivo de nivel k y recompensa f se alcanza el nivel entero L≥1 antes de absorber con probabilidad ≤(k+f)/L. Hasta esa parada los pasos físicos en niveles positivos tienen esperanza ≤(9/2)(k+f)(L−1), por Green con el factor (1−i/L). El coste esperado en nivel cero es ≤(25/9)[167+√(4+|z|)+19f]+f, sumando la deriva en los retornos brutos como en la nota de los relojes. Para k≥L basta ya la primera cota, incluso si se declara parada al inicio. Integrando en la fecha n, el coste en cero es ≤(25/9)[167+2+1+50/3+19·31]+31<2200. Se elige L=⌈√(2H)/3⌉ y se aplica Markov al coste hasta la parada. Esto da el enunciado. También se puede tomar n=0 si √|z|≤1+50/3, pues basta la cota de momento en la fecha elegida. En particular el inicio de todos los [grupos de Vicuñas](EXPONENTES_VISITANTES.md) admite n=0.

Para cualquier estado inicial fijo vivo la cola pₕ tiene orden h^(−1/2): en g≥1 la primera excursión contiene al menos el caso de nivel uno, y en g=0 se aplicó el argumento de la primera discordancia. Del certificado anterior, Rₕ=E[M−Mₕ] cumple 3pₕ≤Rₕ≤(28+169/64)pₕ+uₕ/64. Aplicando la recurrencia de u desde ⌊h/2⌋, donde u está acotado y p=O(h^(−1/2)), se obtiene **Rₕ=Θ(h^(−1/2)) sin suponer un equivalente de Leen**. Ésta es la mejora sobre O(ln h/√h) al usar el certificado previo. Sigue abierto el coeficiente del sesgo.

## Paso al reloj clásico de Gao y al plazo de Lagarias

En el mapa clásico C, un paso del atajo usa una división y, si salió de impar, una operación 3x+1 antes de ella. Escriba p(h)=P(A>h) para el par adyacente y d̄ₖ para la población diádica literal de [Hienas](../gao20260920/Hienas.md), incluida la prohibición de pasar por uno. Para k≥2 y j=⌊k/2⌋,

    p(k) ≤ 1−d̄ₖ ≤ p(j)+(2ʲ+2)/2ᵏ.

En efecto, tras una fusión en el atajo a fecha j se han usado j+Sⱼ≤2j pasos clásicos en cada camino con el mismo número de divisiones. Para n>2ʲ nadie visitó uno en ese prefijo porque cada paso del atajo retiene al menos la mitad del valor y los pasos clásicos intermedios suben. Se descuentan además los bordes de la población diádica. En sentido inverso, en una fusión clásica admisible ambos caminos han ejecutado el mismo número l de divisiones y el mismo número de operaciones impares. Si ambos están en una frontera entre pasos del atajo, ya hay fusión abreviada en l. Si alguno está a mitad de un paso impar, el valor común es par. Tras dividirlo ambos están en una frontera, en l+1 pasos abreviados, con cuentas iguales. En este último caso ya se ejecutó al menos una operación impar y por ello l+1≤k. La ley de los primeros k bits es exactamente uniforme en el bloque de 2ᵏ semillas. Se obtiene **1−d̄ₖ=Θ(k^(−1/2))**.

En la población de Lagarias el plazo clásico es ⌊log₂ n⌋ y sólo se exige encuentro. El [puente de Hienas](../gao20260920/Hienas.md) garantiza en ese plazo el equilibrio y la ausencia de uno. En cada bloque completo [2ᵏ,2^(k+1)) el mismo argumento da cotas p(k) y p(⌊k/2⌋) para la proporción de fallos, aquí sin los bordes de la tabla de Gao. Para un tope X cualquiera, se mayoran los fallos por los de todos los bloques hasta el que contiene X; para la cota inferior basta el último bloque completo anterior. La suma Σ_{j≤k}2ʲ/√(1+j) es O(2ᵏ/√k) por separación en j≤k/2 y j>k/2. Así, la proporción de enteros n≤X ausentes de Lagarias es **Θ(1/√log₂ X)**.

Incluso se recupera por qué un equivalente del atajo se multiplica por √(3/2) en ambos relojes clásicos. Ponga w=⌈k^(2/3)⌉ y h±=⌊2k/3±2w⌋. En una órbita T, el tiempo clásico de h pasos es h+Sₕ, con Sₕ binomial (h,1/2). Salvo una fracción O(exp(−c k^(1/3))), el plazo clásico k deja completar h− pasos y precede a la fecha clásica de h+ pasos por más de una unidad. La corrección de una unidad cubre un paso impar inconcluso como arriba. Por tanto el déficit de Gao queda entre p(h+) y p(h−) con error O(exp(−c k^(1/3))+2^(h−−k)) en cada extremo. Para Lagarias con X arbitrario use k=⌊log₂ X⌋, descarte n<2^(k−w) con coste O(2^(−w)) y permita todos los plazos clásicos entre k−w y k. Los mismos h± conservan holgura de orden w. La uniformidad de los residuos hasta h+ en un intervalo de longitud comparable a X tiene error O(2^(h+−k)). Si p(h)∼κ/√h, ambos déficits son por ello equivalentes a √(3/2)κ multiplicado por el inverso de la raíz de su respectivo plazo logarítmico o diádico. Ésta es una transferencia condicional del coeficiente publicado por Leen; las dos cotas de orden anteriores se obtuvieron aquí de forma directa.

[Cotejo exacto de estados y residuos](cotejar_cola_cigarras.py) · [Lemas algebraicos en Lean](CigarrasOrdenCola.lean) · [Evidencia](evidencia_cola_cigarras.txt). La parada, el control de momentos y la suma sobre etapas tienen prueba escrita. La afirmación se refiere a una población de semillas y a dos órbitas, con su reloj especificado.
