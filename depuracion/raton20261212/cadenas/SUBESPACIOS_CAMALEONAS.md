# Camaleonas y la separación de dos órbitas

13-12-2026 · [Camaleonas](../CAMALEONAS.md) · [Ratón](../RATON.md) · [Tres tramos](DOBLES_CAMALEONAS.md)

## Resultado

Trabajamos en los enteros positivos con el atajo T. Una entrada par z va a z/2 y una impar a (3z+1)/2. Se sigue iterando después de visitar 1. Sean x,y menores que 2^B, con B entero positivo, y N pasos. Denotamos por s el número de índices t en [0,N) en los que las entradas T^t x y T^t y tienen distinta paridad. Exigimos T^N x ≠ T^N y. Se permiten encuentros a tiempos distintos.

**Para cada entero a≥1 hay una constante Eₐ, independiente de ambos orígenes, de B y de N, tal que**

    a ⌊log₂(N/B)⌋ ≤ s + Eₐ,                         N≥B.       (1)

En particular s/ln(N/B) tiende a infinito si N/B tiende a infinito. La uniformidad permite que cambien los dos orígenes. La [cota anterior para dos recorridos](DOBLES_CAMALEONAS.md) daba una pendiente fija. Aquí se usa el teorema de los subespacios de Schlickewei, en el [teorema 2.3 de la exposición de Bilu, página 4](https://arxiv.org/pdf/0907.2098#page=4). Es una prueba escrita con formalización parcial. No se obtiene un valor de Eₐ.

**Para todo ciclo positivo de período mínimo n que evita 1, bajo la cota homogénea de Rhin, y todo giro 0<h<n,**

    a ⌊log₂ n⌋ ≤ s(h) + E'ₐ.                                 (2)

Aquí s(h) es la distancia de Hamming entre la palabra circular de paridades y el giro h. Por tanto, en cualquier sucesión hipotética con n creciente hacia infinito, el mínimo de s(h)/ln n sobre todos los giros propios tiende a infinito. Incluye las medias vueltas y los giros de cualquier orden fijo. No se presupone un rango verificado de convergencia, abc, LBH ni una distribución aleatoria de los bits. Las [cotas numéricas](../ciclos/AJUSTE_CAMALEONAS.md) mantienen su interés porque (2) carece de umbral calculado.

## Fijar primero el número de discrepancias

El punto central es que **para cada R fijo existe C_R entero tal que s≤R implica N<16(B+C_R)**. El 16 es independiente de R. El orden de los cuantificadores es esencial.

Escribimos x_t=T^t x, y_t=T^t y. Sean P(t), Q(t) los números de impares respectivos antes de t. Entonces |Q(t)−P(t)|≤R en todo el prefijo. Como un impar a lo sumo duplica su valor y un par lo divide por dos,

    1 ≤ x_t ≤ x 2^(2P(t)−t) < 2^(B+2P(t)−t).
    t < B+2P(t).                                              (3)

Fijado R, estudiaremos N≥16B y N suficientemente grande. Para cada separación entera fija d≥1 se construye una muestra. Se parte de t₀=0, que no es coordenada. Después de u se toma la primera discrepancia t≥u+d anterior a N. Si no existe y u+d≤N se toma N. Si u+d>N se termina. Para N≥d salen m índices t₁,…,tₘ con

* 1≤m≤R+1, tᵢ−tᵢ₋₁≥d y N−tₘ<d,
* las paridades coinciden en [tᵢ₋₁+d,tᵢ),
* salvo acaso tₘ=N, cada índice elegido es una discrepancia.

Esta regla deja libres las d entradas a partir de cada índice anterior. Incluye el caso de discrepancias consecutivas desde t=0. En adelante Pᵢ=P(tᵢ), Qᵢ=Q(tᵢ), qᵢ=Pᵢ−Pᵢ₋₁ y eᵢ=tᵢ−tᵢ₋₁−qᵢ cuenta los pares de la primera órbita en el intervalo i.

## Las dos valoraciones finitas

Usamos las coordenadas enteras con signo

    Zᵢ = 2^tᵢ 3^(N−Pᵢ) (x_{tᵢ}−y_{tᵢ}).

Ninguna es cero porque la igualdad se propagaría hasta N. Tenemos ‖Z‖∞≤2^(5N) al usar x_t,y_t<2^(B+t), 3^N≤2^(2N) y B≤N. En los lugares 2 y 3 tomamos las formas coordenadas, con |p|ₚ=1/p. Si u=tᵢ₋₁ y t=tᵢ, se cumple

    |Zᵢ|₂ ≤ 2^(−t),        |Zᵢ|₃ ≤ 3^(−N+Pᵢ₋₁+d).             (4)

La primera es igualdad para t<N. En el sufijo común los términos aditivos desaparecen al restar. Así

    2^(t−u−d) (x_t−y_t) = 3^(P(t)−P(u+d)) (x_{u+d}−y_{u+d}).

La coprimalidad de 2 y 3 y P(u+d)≤P(u)+d dan la segunda cota. Se admite el sufijo vacío.

## Las formas reales

La idea es conservar los dos valores iniciales sólo hasta disponer de dos direcciones distintas. Normalizamos por separado

    X_t = 2^t 3^(−P(t)) x_t,         Y_t = 2^t 3^(−Q(t)) y_t,
    rᵢ = 3^(Qᵢ−Pᵢ),                  wᵢ = 3^R rᵢ,
    Zᵢ = 3^N (X_{tᵢ}−rᵢ Y_{tᵢ}).

Las wᵢ son enteros entre 1 y 3^(2R) y sólo hay un número finito de listas posibles para R fijo. Definimos

    Fᵢ = 2^(tᵢ₋₁+eᵢ) 3^(−Pᵢ₋₁).

En la posición v del intervalo i, X aumenta en cero o en 2^v/3^P(v+1). Si ya pasaron f impares y g pares en ese intervalo, 2^v/3^P(v) es 2^tᵢ₋₁ 3^(−Pᵢ₋₁) (2/3)^f 2^g, a lo sumo Fᵢ. El incremento de Y se acota por 3^R Fᵢ usando Q(v)≥P(v)−R. Además

    Fⱼ/Fⱼ₊₁ = (3/2)^qⱼ 2^(−eⱼ₊₁),
    máx_{l≤j≤i} Fⱼ ≤ Fᵢ (3/2)^(Pᵢ₋₁−Pₗ₋₁).                   (5)

Partimos la lista w₁,…,wₘ en rachas constantes maximales. Por cada i tomamos una forma Lᵢ y dos enteros no negativos kᵢ,cᵢ. Los dos son cero salvo donde se indique.

1. Para i=1, L₁=Z₁ y k₁=B.
2. Si i>1 y wᵢ=wᵢ₋₁, Lᵢ=Zᵢ−Zᵢ₋₁.
3. Al empezar la segunda racha, Lᵢ=Zᵢ, kᵢ=B y cᵢ=Pᵢ₋₁.
4. Al empezar cualquier racha posterior, sea l el inicio de la racha precedente y j=l−1. Tomamos cᵢ=Pᵢ₋₁−Pⱼ y

       Lᵢ = (wᵢ₋₁−wⱼ) Zᵢ − (wᵢ−wⱼ) Zᵢ₋₁ + (wᵢ−wᵢ₋₁) Zⱼ.

La matriz es triangular y la diagonal nunca se anula, incluso al volver a una dirección antigua. En el cuarto caso los coeficientes suman cero y su producto escalar con (rᵢ,rᵢ₋₁,rⱼ) es cero. Se pueden restar X_{tⱼ},Y_{tⱼ} a todos los valores correspondientes, con lo que sólo quedan incrementos en los intervalos l,…,i. En el segundo caso sólo interviene el intervalo i. En los casos primero y tercero se añaden los valores de partida y se usa F₁≥1.

Cada coeficiente absoluto es ≤3^(2R). Una vez retirado el valor común, cada expresión X−rY aporta a lo sumo 2N·3^(2R) veces el máximo de los F de los intervalos involucrados. Las dos formas sin resta pueden necesitar además (1+3^R)·2^B. Por (5), con M=8·3^(4R)(N+1),

    |Lᵢ(Z)| ≤ 3^N M 2^kᵢ Fᵢ (3/2)^cᵢ.                       (6)

Se paga como máximo dos veces B. Los cᵢ positivos se suman telescópicamente sobre los inicios de racha, desde P₀=0 hasta el peso justo antes del último inicio. En particular Σcᵢ≤Pₘ y Σkᵢ≤2B. Esta contabilidad evita repetir la pérdida por todos los tramos ya recorridos.

## Contracción y subespacios

Sea A el producto de las m normas reales de (6) y las 2m normas finitas de (4). Como Fᵢ 2^(−tᵢ) 3^Pᵢ₋₁=2^(−qᵢ), para p=Pₘ se obtiene

    A ≤ (M 3^d)^m 2^(Σkᵢ) 2^(−p) (3/2)^(Σcᵢ)
      ≤ C 2^(2B) (3/4)^p,            C=(M 3^d)^m.              (7)

Para R,d fijos, C tiene crecimiento a lo sumo polinómico en N. Tomamos N suficientemente grande para que C^160≤2^N y 16d≤N. De (3), tₘ>N−d y 16B≤N sale 64p>32(N−d−B)≥28N. Como 3^5·2²≤4^5,

    A^160 · 2^(5N) ≤ 2^(N+320B+5N−64p) ≤ 1.

En particular A≤2^(−N/32)≤‖Z‖∞^(−1/200). Si m=1, el producto de las tres normas de un entero no nulo es al menos uno y ya hay contradicción. Para m≥2 aplicamos el [teorema 2.3](https://arxiv.org/pdf/0907.2098#page=4) con S={∞,2,3} y ε=1/200. Las formas son independientes en cada lugar. Sus coeficientes pertenecen a un conjunto finito fijado por R, **independiente de d**. Para pasar a |Zᵢ| basta absorber los signos en las columnas, también con finitas posibilidades.

Para cada una de esas familias hay una unión finita de subespacios racionales propios que contiene todas las soluciones de la desigualdad del teorema. Se toma una ecuación entera no trivial por subespacio. Existe pues H=H(R) que acota los valores absolutos de sus coeficientes. Se obtiene así la proposición [SubespaciosFijos](RelacionesSeparadas.lean) con el siguiente orden de elección. Primero se toma H. Para cualquier d fijo las muestras de N suficientemente grande bajo las condiciones anteriores han de satisfacer una de esas relaciones. El umbral de N sí puede depender de d.

Elegimos ahora d con 2^d>H. En cualquier relación, la primera coordenada con coeficiente no nulo no puede ser la única, pues todas son no nulas. Corresponde entonces a una discrepancia t<N. Su valoración en 2 es exactamente t y las de todas las coordenadas siguientes son al menos t+d. El coeficiente inicial tendría que ser múltiplo de 2^d, contradicción. Por consiguiente, si s≤R y N≥16B, N está acotado en función de R. Aumentando una constante C_R se obtiene el enunciado de prefijos.

## Acumulación y ciclos

Para R≥1, un bloque completo de 16(B+C_R) pasos consume al menos R discrepancias si las salidas siguen distintas. Tras t pasos ambos valores caben en B+t bits. El presupuesto B+C_R pasa así a 17(B+C_R). Se aplica sucesivamente el argumento a los bloques completos y al resto, usando que una reunión en cualquier índice impediría la separación final. Para cualquier S≥s,

    N+B+C_R ≤ 17^(⌊S/R⌋+1) (B+C_R).                          (8)

Para (1), fijamos R=6a, S=s y u=⌊S/R⌋. Al dividir por B≥1, el factor B+C_R se reemplaza por 1+C_R. Se usa 17^u≤2^(5u), u+1≤2^u y 6au≤S. De hecho vale Eₐ=a(⌊log₂(17(1+C_R))⌋+1).

Para (2), se toma S=s(h)+82. Los lemas [log_por_distancia](../ciclos/DesplazamientoUno.lean) y [minimo_por_rhin](../ciclos/OchentaDos.lean) dan ⌊log₂ n⌋+1≤S y mínimo ≤n^15 con la premisa CotaRhin. Se gira simultáneamente hasta ese mínimo sin cambiar la distancia. La otra fase cabe en S bits adicionales por [razon_bits](../ciclos/OrdenGiro.lean) y 3^⌊s(h)/2⌋≤2^S. Ambas caben así en B=16S bits y siguen distintas tras n pasos por minimalidad del período. Con R=6a se tiene 16S+C_R≤(96a+C_R)(u+1). Se absorbe u+1 como antes y sirve E'ₐ=82+a(⌊log₂(17(96a+C_R))⌋+1).

El resultado permite que las discrepancias estén dispersas y tengan densidad tendente a cero. Sigue abierto excluir las palabras de un ciclo positivo no trivial y controlar una órbita divergente.

## Patrones de período variable

Ahora w es cualquier sucesión binaria de período h≥1, sin exigir período mínimo. Sea e la distancia entre sus primeras N entradas y las de x. Se puede elegir la mejor w después de ver la órbita. Para k=⌊N/2⌋ y cada entero a≥1 hay un error aditivo Dₐ uniforme en B,N,x,h,w con la siguiente alternativa.

* Desde el índice k, el valor vuelve tras h pasos y la sucesión de paridades coincide con w para siempre.
* Se cumple a ⌊log₂(k/(B+h))⌋ ≤ e+Dₐ cuando k≥B+h.

Por tanto, salvo la coincidencia periódica, e/ln(N/(B+h)) tiende a infinito cuando N/(B+h) tiende a infinito. El período puede crecer. Si en una vuelta de w hay q impares con 3^q≥2^h, el primer caso es imposible. De hecho una vuelta así envía cualquier positivo z a un valor estrictamente mayor que z, pues hay algún impar y su término aditivo es positivo. Esta observación cubre los patrones de −1, −5 y −17 y todas sus fases. La alternativa también vale para patrones de menor frecuencia.

**Prueba.** Con k≥B+h, comparamos x con T^h x durante k pasos. Ambos caben inicialmente en B+h bits. Cada discrepancia en i obliga a errar frente a w en i o en i+h. Un error dado se cuenta a lo sumo dos veces y k+h≤N. Si T^k x≠T^(k+h) x, basta (1) con pendiente 2a.

Si los dos valores son iguales, el tramo desde k se repite con período h. Cuando hay un error en la primera vuelta, hay al menos uno por cada vuelta completa y por tanto e≥⌊k/h⌋. Para u=⌊k/(B+h)⌋, se cumple a⌊log₂ u⌋≤u+a². En efecto, si l=⌊log₂ u⌋>a entonces a(l−a)≤2^a 2^(l−a)≤u. Para l≤a basta a². Si no hubo error en la primera vuelta, se cumple el primer caso. Sirve Dₐ=E₂ₐ+a².

## Qué está formalizado

| Parte | Evidencia |
|---|---|
| (3), crecimiento de los bits y (8) | [PrefijosSeparados](PrefijosSeparados.lean) |
| Existencia, cardinal y separación de la muestra | [MuestraSeparada](MuestraSeparada.lean) |
| Exclusión de la relación por divisibilidad en 2 y paso a C_R | [RelacionesSeparadas](RelacionesSeparadas.lean) |
| Divisibilidad en 3 del sufijo común y cota de la norma | [ValoracionesMuestra](ValoracionesMuestra.lean) |
| Combinación de los exponentes de (7) y contracción racional | [AhorroSubespacios](AhorroSubespacios.lean) |
| Paso a cualquier pendiente y a cualquier giro | [PendienteLibre](PendienteLibre.lean), [GirosSinExcepcion](GirosSinExcepcion.lean) |
| Enunciados con todas las premisas externas visibles | [ConclusionesSubespacios](ConclusionesSubespacios.lean) |
| Comparación con cualquier palabra periódica y tratamiento de la reunión | [ErroresPeriodicos](ErroresPeriodicos.lean), [PlantillasVariables](PlantillasVariables.lean) |

**Parte escrita pendiente de formalizar.** La elección de formas, la estimación real con la suma de sus costes, el paso del factor polinómico al umbral y la aplicación del teorema de Schlickewei que produce SubespaciosFijos. Los lemas aritméticos de valoración y contracción se comprueban por separado. Lean recibe SubespaciosFijos como argumento y añade CotaRhin sólo para el resultado sobre giros. La exclusión de una vuelta positiva con 3^q≥2^h se explica arriba por escrito. Estas conclusiones no demuestran LBH ni Collatz.

## Reproducción local

Desde esta carpeta, con Lean 4.32.2 y Mathlib local, se pueden ejecutar los controles por separado. El tercero compila desde cero los prerrequisitos locales y los diez módulos, compara las [26 consultas de axiomas y los enunciados](axiomas_subespacios.txt) y repite el primer control.

    python3 -B control_subespacios.py --bits 6 --pasos 96
    python3 -I control_plantillas.py --tope 512 --periodo 11 --pasos 65
    sh comprobar_subespacios.sh

El [control aritmético](control_subespacios.py) emplea las [órbitas](control_dobles.py) de los pares distintos del 1 al 63 en ambos órdenes, descarta las reuniones a igual tiempo y usa N=5,6,96 y d entre 1,2,⌊N/2⌋,N sin repeticiones. Comprueba con enteros las potencias exactas en 2 y 3, las formas reales, el producto por fila y (7). Hubo [34104 muestras y 314012 filas](evidencia_subespacios.txt), 186 muestras sin discrepancias y 5084 con final omitido. Costó 9,41 s y 13080 KiB de máximo residente.

El [control por máscaras](control_plantillas.py) forma independientemente las palabras. Para 512 orígenes y todas las palabras binarias de uno a once bits, con N=65, k=32, coteja [2096128 comparaciones](evidencia_plantillas.txt). En 1655556 las fases en k difieren, en 438957 se obtiene al menos un error por vuelta y en 1615 la cola coincide, 1605 de ellas con algún error previo. Costó 1,81 s y 11692 KiB. Ambos experimentos son finitos y no evalúan los umbrales asintóticos.

La [reproducción de la cadena](comprobar_subespacios.sh) desde una carpeta temporal vacía con Mathlib ya instalada llevó 173,19 s, con 5115908 KiB de máximo residente por proceso, incluidas las verificaciones del primer control. Las 26 consultas terminaron sin `sorryAx`. La segunda revisión de los diez módulos nuevos mediante `LEAN_NUM_THREADS=1 leanchecker --verbose` consumió 44,15 s y 2323128 KiB. Reutiliza el núcleo de Lean y los módulos importados.

## Continuación

La [prueba para intervalos de longitud variable](INTERVALOS_CAMALEONAS.md#dos-órbitas-con-pesos-próximos) resuelve la pregunta que quedó aquí. Si N≥16B y los valores siguen distintos, un número fijo de intervalos de longitud total o(N) no puede cubrir todas las discrepancias cuando N tiende a infinito. Se usan potencias de 3 para convertir las direcciones variables en formas fijas.
