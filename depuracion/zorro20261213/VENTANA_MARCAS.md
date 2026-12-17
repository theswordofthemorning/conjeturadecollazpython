# Ratón, Leonas, Cigarras y Vicuñas · Cuándo aparece la primera marca de una componente

17 de diciembre de 2026 · C137, B128 y A127 · [Mínimos](MINIMOS_ESCALA.md) · [Reloj de cruce](RELOJ_CRUCE.md) · [Evidencia](evidencia_ventana_marcas.txt)

Tomar T en los positivos, T(x)=x/2 en pares y (3x+1)/2 en impares, prolongado tras 1. Para enteros M≥X≥1, K=M/X, h=⌊log₂ X⌋ y 0≤n≤h, contar Vₙ(X,M) índices distintos z=27u+20, u≥0, con 8z>9M+7 que sean la primera visita de este tipo de **algún** x≤X entre las fechas 2 y n. El [detector](DETECTOR_TECHO.md) asigna un único mínimo bajo M a cada índice. Vₙ mira la fecha más temprana disponible en la componente entre los orígenes hasta X. El mínimo podría verla después.

Con a=ln K, μ=(3/4)ln 3−ln 2, σ=(√3/4)ln 3, sea

    tₙ = (n−a/μ) μ^(3/2)/(σ√a).

**Si X→∞, K→∞ y tₙ→t en la recta ampliada, entonces**

    Vₙ(X,M) / (X/K) → c κ Φ(t).

Φ es la distribución normal estándar. Usamos las constantes [c de la ganancia](../revision20261210/COLA_EXACTA_GANANCIA.md) y [κ de primera marca](FACTOR_MARCAS.md). La prueba es escrita, con la parte aritmética indicada abajo formalizada. La restricción K·B(X)=o(X) del equivalente para **todos** los mínimos desaparece aquí.

En particular, para M=⌊X^(1+λ)⌋, λ>0 fija y η=μ/ln 2≈0,188722,

- si λ<η, Vₕ∼cκ X^(1−λ),
- si λ=η, Vₕ∼(cκ/2) X^(1−λ),
- si λ>η, Vₕ=o(X^(1−λ)).

Así, a λ=3/25 se obtienen al menos (cκ−o(1))X^0,88 mínimos distintos. Esta cuenta deja abierta su fecha de caída. La [construcción con caída](EXCURSION_MARCAS.md) da una garantía adicional para un subconjunto de orden al menos X^0,85.

## Se pueden perder unas pocas fechas al final

Fijar w=⌈h^(1/4)⌉ y L=min(n,h−w). Para x≤X, j≤h y Tʲ(x)=z exterior, la ganancia gⱼ=3^r/2ʲ de la palabra de j paridades y peso r cumple gⱼ>z/(X+2ʲ)>K/2. Por la biyección de paridades en dos períodos de longitud 2ʰ, la cantidad de orígenes a fecha j está acotada por

    2^(h+1) E* [1_{gⱼ>K/2}/gⱼ] = O(X/(K√j)).

Bajo P* el peso es binomial de parámetro 3/4. La masa de cada peso es O(1/√j) por Stirling y 1/gⱼ decrece geométricamente con el peso. Así Vₙ−V_L=O((X/K)w/√h)=o(X/K). El plazo L tiene el mismo límite normalizado que n. En efecto, si se modificó n, entonces n∼h y o bien a es de orden h o mayor, o bien ambos plazos quedan muy a la derecha del centro. Esto cubre toda subsucesión pasando a un límite de a/h.

Para z>AM con A>2, algún gⱼ supera AK/2. La [cota del máximo directo](ESPERA_MARCAS.md) cuesta O(X/(AK)) orígenes por todas esas visitas juntas. Basta tratar 9/8≤s=z/M≤A con A fijo.

## Un período adaptado a la ganancia

En sentido inverso desde z usar E(y)=2y y O(y)=(2y−1)/3 si y≡2 módulo 3. Una palabra de j letras y r unos es legal en un cilindro módulo 3^r. Se busca una ganancia estrictamente superior a D, con D/K fijo positivo, dentro de L pasos. **Cortar cada palabra en su primer cruce** preserva la existencia de una rama ganadora y las restricciones de ausencia de marcas intermedias. El último paso multiplica por 3/2 y la ganancia al cruzar es a lo sumo 3D/2. Entonces

    3^(r+3) ≤ (81/2) D 2ʲ ≤ (81/2)(D/K) M 2^(−w).

El período 3^(r+3) decide a la vez la legalidad y los residuos módulo 27 de todos los antepasados de la palabra. Esto se ve al trasladar z en un múltiplo de ese período. Tras cada paso impar se pierde una potencia de tres y tras uno par se conservan todas. Como son potencias del mismo primo, basta el mayor período entre las palabras permitidas para decidir cualquier unión.

Si f indica una unión de residuos de período N, R es su suma en un período y S en un intervalo de l enteros, entonces |NS−lR|≤NR por los períodos completos y el resto. Así se tiene error **relativo** O(N/l) incluso cuando R es pequeño. [VentanaMarcas](VentanaMarcas.lean) comprueba el salto, la cota del módulo con D=a'/X y la estimación de intervalo. El argumento se aplica en cada banda fija de longitud proporcional a M.

## Masa en la ventana y filtro

Por [la ley del primer cruce](RELOJ_CRUCE.md) para Haar ternaria π,

    D² π(alguna ganancia >D hasta L) → c Φ(t).

Cambiar ln K por ln D desplaza el centro en una constante. Para un prefijo inverso fijo v, la masa multiplicada por D² de ganar por él tiende a cΦ(t)P*(v). En efecto, se cambia D por D/g(v), se restan sus pasos a L y se multiplica por 3^(−peso(v)). En el caso t=−∞ basta la cota para la unión, incluso si L es acotado. Para los demás t la suma de estos límites a profundidad fija iguala el límite de la unión. El exceso de multiplicidad es o(D^(−2)).

Se puede por tanto aplicar el [filtro de primera marca](MINIMOS_ESCALA.md) hasta d pasos inversos fijos. Bajo P*, Zⱼ es el residuo del antepasado j determinado por los tres primeros unos posteriores a j. Basta leer un prefijo largo y luego hacer tender su longitud a infinito, pues la probabilidad de tener menos de tres unos tras d tiende a cero. Se exige

    Z₀=20,    gⱼ≥8s/9 si Zⱼ=20 y 1≤j≤d.

En efecto, el antepasado a fecha inversa j dista menos de 2ʲ de z/gⱼ. Los saltos del filtro en s forman un conjunto finito a d fijo. Pasado d, una violación obliga a gⱼ<8A/9. Sumando las masas de las palabras de primer cruce con esa infracción se pierde a lo sumo

    D^(−2) Σ_{j>d} P*(gⱼ<8A/9) = O_A(D^(−2)ρ^d),     ρ=(1+√3)/(2√2)<1.

Se usaron la disjunción de las palabras de primer cruce como prefijos de bits y E* gⱼ^(−1/2)=ρ^j. La exclusión por ganancia se decide con el mismo período pequeño.

## Volver a los enteros

En una banda b≤s≤e, una ganancia >eK alcanza un entero positivo ≤X. A la inversa, alcanzar x≤X requiere una ganancia >z/(X+2^L)>(b−ε)K para X grande. En el primer caso el cruce tiene al menos dos pasos y se excluyen todas las marcas anteriores. En el segundo, al cortar en el primer cruce tampoco se encuentra una marca intermedia, pues ni x ni T(x) son exteriores para K grande. En el filtro se usan e+ε y b−ε respectivamente. Se omite para la cota inferior una banda arbitrariamente fina junto a 9/8 para absorber el término +7 del umbral.

Trasladar las masas a cada intervalo con el período anterior. Sumar, refinar las bandas y tomar ε→0. Al dividir por M/K²=X/K y luego hacer d→∞ y A→∞, queda

    c Φ(t) ∫_{9/8}^∞ P*(Z₀=20, gⱼ≥8s/9 para todo j≥1 con Zⱼ=20) ds/s² = c Φ(t) κ.

## Comprobación independiente

    python3 -B control_ventana_marcas.py --origenes 1 4 31 256 2047 8192 16385 65536 --factores 2 3 6 --banda 3

El [control](control_ventana_marcas.py) enumera en sentido directo las primeras marcas hasta 3M y en sentido inverso explora por separado cada raíz exterior de esa banda. Compara los diccionarios de fechas mínimas y las dos cotas de ganancia para cada plazo. El cotejo incluye X=1 y ambos lados de potencias de dos. Es una verificación finita de los cortes.

La [ley del plazo conjunto](REGRESO_MARCAS.md) añade un regreso tras la marca. Para techos de exponente 1,12 la [garantía de caída](CAIDA_MARCAS.md) aprovecha regresos rápidos.
