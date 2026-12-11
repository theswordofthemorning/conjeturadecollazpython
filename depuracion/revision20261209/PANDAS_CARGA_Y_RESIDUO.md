# Pandas. Aproximar el residuo de una semilla a una carga prescrita

Sea B la cuenca positiva de primera llegada a 1, ρ(n) su residuo y λ(n)=E−2O su carga. Fijemos q∈ℤ y z∈B coprimo con 3. **Bajo la transferencia desde enteros de Weaver**, existen infinitos n∈B coprimos con 3 cuya órbita visita z, con λ(n)=q y ρ(n)>ρ(z) tan próximo a ρ(z) como se quiera. En consecuencia, para cada carga q, el cierre real de los residuos alcanzados por las unidades de esa carga coincide con el cierre de todos los residuos de unidades terminantes. Aquí «unidad» significa coprimo con 3. Cada uno de esos cierres contiene una cantidad no numerable de puntos. El traslado de carga usa los teoremas 5–6 de [Weaver](https://rstation.ai/problems/collatz/papers/127/v1). El control de la cola que sigue es elemental. En el trabajo de Leen ya figuran la estrategia de elegir un predecesor por encima de las órbitas bajas y la identificación del soporte mediante residuos de unidades. Aquí se añade la carga prescrita. [Leen, Theorem B y lema «Predecessors that avoid a bounded range»](https://doi.org/10.5281/zenodo.23252397).

## Una cota uniforme para tramos enteramente altos

En el mapa abreviado, tome un tramo finito con entradas distintas ≥R=3·2ᴷ, K≥2. Sea pₘ la fracción de palabras de paridad de longitud m que, al aplicarse simbólicamente desde v=2, permanecen estrictamente por encima de 2 en todos los pasos posteriores. Bajo los pesos de conteo 2⁻ᵐ, la suma de (v/2)^(1/5) de las ramas supervivientes, ponderada por sus pesos, es ≤rᵐ, donde r=199/200. En efecto, desde v≥2 las dos imágenes crudas son v/2 y (3v+1)/2≤7v/4. La media relativa es a lo sumo [(1/2)^(1/5)+(7/4)^(1/5)]/2<r, pues 2·871⁵>1000⁵ y 4·1119⁵>7·1000⁵. Suprimir una imagen muerta sólo resta. Como cada superviviente pesa al menos 1 en esta función, pₘ≤rᵐ.

Sea Φ(x)=−log(1−2/x). Para una palabra de t pasos con o impares e imagen y=gx+c, g=3ᵒ/2ᵗ, el coste físico log(y/(gx)) es el trasladado log((y−2)/(g(x−2))) más Φ(y)−Φ(x). El trasladado es ≤0 si la palabra lleva 2 a un valor ≤2, porque y−2=g(x−2)+(2g+c−2). El coste trasladado de un paso impar es log(1+1/(x−2))≤1/(x−2); el de un par es negativo.

Desde x, ponga m=⌊log₂(x/3)⌋. Si cabe una palabra de m pasos y alguna de sus imágenes virtuales hasta m es ≤2, tome el primer bloque que cumple esto. En otro caso avance un paso y cobre como máximo 1/(x−2). Si caben m pasos, el cobro exige una palabra viva completa. Si faltan, hay como máximo m posiciones al final del tramo en esa franja. Para una palabra de longitud m, las posibles entradas pertenecen a una única clase módulo 2ᵐ por la identidad afín. En [3·2ᵐ,6·2ᵐ) hay tres candidatos y cada uno sólo se cobra una vez. La suma de sus recíprocos es ≤(1/3+1/4+1/5)2⁻ᵐ. Con el borde terminal ≥R/2 y sumando las franjas,

    log ρ_tramo ≤ h(K)
    h(K) = 2/(R/2−2) + R/(R−2) · [2(K+1)/R + (47/60)·rᴷ/(1−r)].

La cota tiende a cero. El resultado es uniforme en la longitud y en el extremo. El punto de partida v=2, el traslado y el conteo por palabras proceden de la línea de [Weaver sobre residuos](https://rstation.ai/problems/collatz/papers/196/v1) y de los [mínimos de Pandas](PANDAS_MINIMOS_SUFIJO.md). El coste de potencia permite prescindir aquí de toda rejilla y de todo censo orbital. Sirve, por ejemplo, K=2048 para obtener h(K)<1/100.

## Elección del ancestro y de la carga exacta

Dado R, las órbitas hasta su primera llegada a 1 del conjunto finito de inicios terminantes menores que R tienen una unión finita. Tome H como su máximo, incluyendo 1. Para cualquier unidad z∈B elija j grande tal que y=(2ʲz−1)/3 sea entero coprimo con 3 y y>max(H,R,z). Siempre se puede: las potencias de 2 recorren todas las unidades módulo 9 y los residuos 4 y 7 de 2ʲz producen el y deseado. Entonces y es impar >1. La trayectoria de y llega a z por un paso impar y j divisiones ordinarias. Todo estado anterior a y de cualquier ancestro terminante es ≥R, pues de otro modo y estaría en la unión que define H. El caso z=1 se rige por la primera llegada a 1.

Por la [prueba de la frontera con 18 celdas](FRONTERA_CARGA.md), existe un ancestro impar a de y, también unidad, con λ(a)≤q. Se pone n=2^(q−λ(a))a. El nuevo inicio tiene carga q, sigue pasando por y y z, y las divisiones iniciales no afectan al residuo. Por la cota alta y la fórmula exacta para el enlace,

    1 < ρ(n)/ρ(z) ≤ exp(h(K)) · (1+1/(3y)).

Al crecer K, el extremo superior tiende a 1. Se pueden escoger sucesivamente residuos estrictamente decrecientes que convergen a ρ(z). Cuando z∈[196608,393216), es la primera entrada bajo 393216 siempre que R>393216. El resultado vale en particular para 250817. Para z=1 el ínfimo de ρ en cada clase de carga es 1. Se alcanza en las cargas no negativas mediante potencias de 2. En las negativas hay por lo menos un paso impar.

La hipótesis 3∤z describe exactamente dónde funciona el enunciado con paso obligado por z. Si 3|z, un paso abreviado impar no llega a un múltiplo de 3. Toda rama que termine en z se reconstruye sólo duplicando. En carga q el único posible inicio es 2^(q−λ(z))z cuando q≥λ(z), y en ese caso el residuo coincide exactamente con ρ(z).

Para el cierre común basta aplicar la construcción a cada valor ρ(z) del conjunto total de unidades. El propio cierre de las unidades es perfecto incluso sin el teorema de Weaver: los enlaces directos y, al crecer j, producen infinitos valores ρ(y)>ρ(z) que convergen a ρ(z) para cada z. Por ello su cierre carece de puntos aislados; un conjunto perfecto no vacío de la recta tiene cardinalidad del continuo. La construcción no afirma que el cierre contenga un intervalo ni le asigna dimensión o medida. El principio topológico y la transferencia ergódica quedan en la prueba escrita. Las desigualdades de quinta potencia y los casos racionales figuran en [el verificador](verificar_frontera.py).

La [construcción explícita de dos inversas](FRONTERA_CARGA.md#dos-pasos-impares-permiten-prescribir-el-resto-de-la-semilla) permite elegir simultáneamente λ(n)=q, n mod 2ᵇ y n mod 3ᵃ, conservando el paso por z. Para este refinamiento se toma como x un impar profundo del rayo de y y se aplica el lema en lugar de doblar. Cualquier estado intermedio previo a y sigue siendo ≥R. Resultan infinitas aproximaciones aparte de la primera, incluidas semillas impares congruentes con 2 mod 3.
