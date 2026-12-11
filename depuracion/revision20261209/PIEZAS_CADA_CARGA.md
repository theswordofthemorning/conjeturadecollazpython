# Alpacas. Muchas piezas para cada carga prescrita

Una pieza en un intervalo es un tramo maximal de enteros consecutivos terminantes de una carga λ=E−2O. Un entero fuera de la cuenca se cuenta como interrupción. Sea b=log₂Y. Para cada K,η>0 y todo Y suficientemente grande, la [ley local del reloj](https://doi.org/10.5281/zenodo.23252397), la masa positiva de la cuenca y el [certificado local de residuo](PANDAS_ENTRADAS.md) implican, para **cada** entero |q|≤K√b,

    número de piezas de q en [Y,2Y) ≥ c Y · 2^(−η√b)/√b.

En particular log₂(Y/número de piezas)=o(√log₂Y) uniformemente en las cargas centrales. También el logaritmo de la longitud media de sus piezas es o(√log₂Y), pues su ocupación total no supera el tamaño de la ventana. Con los insumos de la [cota puntual de ventanas](VENTANAS_CARGA.md), vale en [Y,1,065Y) y en toda ventana de anchura logarítmica fija w>G. Se pueden contar solamente las piezas que contienen un bloque completo de cualquier longitud fija, con idénticos E,O y primer miembro en una progresión fija módulo 2ᵘ3ᵛ, usando además la coalescencia de Gao–Alpacas. El umbral de Y depende de todos los parámetros fijos. Se desconoce el factor preciso que multiplica a Y y la distribución de las longitudes. El argumento responde a la pregunta de [Frinkle y Nikzad, §9](https://hexagonmath.org/pdf/2612.00891v1).

## La comparación entre impares

En un intervalo J=[y,cy), c>1 fijo, llame Nⁱᵐ_y(p) al número de impares de carga p y Pⁱᵐ_y(p) a sus piezas en el orden **solamente de los impares**. Estas piezas alternan con impares de otra carga o con impares no terminantes. Para un impar x>1, F(x)=4x+1 llega al sucesor abreviado de x con dos divisiones adicionales y la misma cuenta impar. De ahí λ(F(x))=λ(x)+2 y Fʲ(x)=4ʲx+(4ʲ−1)/3. Estas imágenes forman una clase de cada 4ʲ impares. Su preimagen del intervalo difiere de [y/4ʲ,cy/4ʲ) por un corrimiento de magnitud <1/3. El error en los conteos de impares en sus bordes es a lo sumo dos. El [argumento por piezas](PIEZAS_DOBLADOS.md) da

    |Nⁱᵐ_y(p)−4ʲNⁱᵐ_{y/4ʲ}(p−2j)| ≤ (4ʲ−1)Pⁱᵐ_y(p)+2·4ʲ.

Para las tres escalas que emplearemos, las fuentes son mayores que 1. La equivalencia de terminación en la identidad alcanza también a la etiqueta de no terminación.

**La ley en J.** Escriba a=log₂ y, v=2/β, w₀=log₂c y φᵥ para la densidad normal de varianza v. A partir de la ley acumulada de todas las semillas, reste los conteos en cy e y, y quite los pares mediante λ(2n)=λ(n)+1. En norma ℓ¹ el resultado para Nⁱᵐ_y(p)/y es

    W_c(p−a) · g_{va}(p) + error,      ||error||₁ → 0,
    W_c(s) = (β/2)∫[c k_β(s−w₀−r)−k_β(s−r)] dν(r).

Al restar los pares, su fase coincide exactamente y el desplazamiento de la gaussiana por uno cuesta o(1) en suma. La masa de ν es h>0. El corchete es ln 2 por la suma de 2^(s−r+mβ) en 0≤s−r+mβ<w₀. Cuando w₀>β está acotado por abajo por ln 2, uniformemente. Para w₀>G más pequeño se usa otro argumento: la cota puntual de ventanas para la clase impar da Nⁱᵐ_y(p)/y≥c₁/√a para todas las cargas centrales. Por tanto en todas las cargas centrales con error individual o(1/√a), W_c(p−a) tiene una cota inferior positiva uniforme, ya que la gaussiana se acota por C/√a. Sólo se necesitará esa cota en tales cargas.

**Disponibilidad de piezas en la fuente.** Para todo θ>0 y rango central fijo, salvo o(√a) valores p, se tiene Pⁱᵐ_y(p)≥c₂ y·2^(−θ√a)/√a. Aplique la desigualdad de comparación con 2j/√a tendiendo a θ/2 y θ, tomando los dos j por defecto. En las tres escalas quite las o(√a) cargas de error individual superior a (√ε+1/a)/√a, donde ε es el máximo de sus tres errores ℓ¹. La fase (p−2j)−log₂(y/4ʲ)=p−a es idéntica. Los límites gaussianos reescalados son φᵥ(x)−φᵥ(x−θ/2) y φᵥ(x)−φᵥ(x−θ). El máximo de sus módulos tiene mínimo positivo en todo compacto, pues sus únicos ceros son distintos. Alguna diferencia de conteos normalizados es al menos c₃/√a. El error aditivo 2 del estimador después de dividir por 4ʲ es despreciable en la cota de Pⁱᵐ. Ésta es la versión impar del argumento de los doblados.

## Una aplicación creciente que conserva las interrupciones

Para una unidad t>1 módulo 3, seleccione f∈[1,18] por 2ᶠ≡2²⁴t−12 (mod 27), y defina

    V(t)=(2²⁴t−2ᶠ−3)/9.

El lado derecho de la congruencia es una unidad. Las potencias de 2 recorren las 18 unidades módulo 27. El [lema de dos inversas](FRONTERA_CARGA.md#dos-pasos-impares-permiten-prescribir-el-resto-de-la-semilla) da un entero impar V(t)≡1 mod 3 que alcanza t tras 24 pasos, con dos impares. En efecto u=(2^(24−f)t−1)/3 y V=(2ᶠu−1)/3 son impares enteros mayores que 1. Antes del corte los tramos son crecientes hacia atrás en sus doblados, y los dos impares anteriores son mayores que 1. Así se transporta la terminación en ambos sentidos y se añade carga 20.

Con D=2²⁴/9 se tiene 0 < t−V(t)/D = (2ᶠ+3)/2²⁴ < 1/32. La fórmula prueba que V es estrictamente creciente sobre su dominio, incluso al cambiar f entre residuos distintos. Por iteración 0 < t−Vᵐ(t)/Dᵐ < (1/32)/(1−1/D)<1/16 para m≥1. Para un impar x>1, t=(3x+1)/2 siempre es una unidad y tiene carga λ(x)+1 si termina. Para enteros m≥1,H≥0, la aplicación

    L(x)=2ᴴ Vᵐ((3x+1)/2)

es estrictamente creciente en los impares x y transforma la carga por una traslación fija Δ=1+20m+H. Una semilla que no termina conserva esa propiedad. Si D₀=(3/2)2ᴴDᵐ, entonces L(x)/D₀=x+O(1) uniformemente, y

    log₂ D₀ = Δ+(2m−1)β.

Dos piezas separadas de p entre los impares de J producen puntos de carga p+Δ separados por la imagen de un impar de etiqueta distinta. Por consiguiente aportan piezas distintas al recortar el conjunto al intervalo de destino. La imagen debe quedar dentro de dicho intervalo; el margen se elige a continuación.

## Elegir una buena carga de origen para cada objetivo

Fije la anchura w=1 del destino [Y,2ʷY). Escoja β<w₀<w y ponga γ=(w−w₀)/2. Con el insumo puntual basta G<w₀<w. Elija d=⌊η√b/3⌋, y=Y·2^(γ−d), J=[y,2^(w₀)y). Su escala a=b−d+γ es común a **todos** los objetivos q a esta altura. Para 1≤m≤⌊d/48⌋ conserve los m que satisfacen dist((2m−1)β,ℤ)<γ/2. Hay ≫_γ d de ellos para d grande. En efecto 2β es irracional por factorización única de 2 y 3, y los múltiplos de un irracional son equidistribuidos módulo 1. Sea k_m el entero más próximo a (2m−1)β y escoja

    Δ=d−k_m,       H=Δ−1−20m,       p=q−Δ.

Aquí H≥0 para d grande porque m≤d/48 y 2β<1. Los k_m tienen multiplicidad acotada, pues crecen con pendiente 2β>0 antes del redondeo. Se obtienen ≫_γ d cargas p distintas, todas en un rango central fijo de la fuente. Las o(√a) excepciones de esa fuente no pueden agotarlas porque d/√b→η/3>0. Para cada q se selecciona entonces una carga buena p, utilizando siempre la misma lista de excepciones. El factor D₀ queda a distancia logarítmica <γ/2 de d. Como L(x)/D₀=x+O(1) y y→∞, la imagen de J conserva margen estricto dentro del destino. Elija θ=η/3 en la cota de piezas de la fuente. El coste d+θ√a es ≤η√b para todo b grande. Esto demuestra la cota uniforme anunciada.

**Congruencias y bloques.** Para imponer una clase de comienzo, se puede postcomponer con una aplicación creciente fija U del [lema de dos inversas con prefijo binario](VENTANAS_CARGA.md#un-intervalo-que-contiene-muchos-representantes-de-una-carga-prescrita). La entrada L(x) es coprima con 3. Dados el resto binario y el ternario, se fija s mayor que el período F₀=2·3^(v+o+1) más diez, donde o es la cuenta impar del prefijo binario. Con las letras de ese lema se obtiene U(t)=C t+c_f, C=2^(u+s)/3^(o+2), 1≤f≤F₀. Las únicas diferencias de los c_f vienen de −2ᵘ2ᶠ/3^(o+2), por lo que max|c_f−c_g|/C≤2^(F₀−s)<1. Esto garantiza monotonía estricta. La carga añadida Δ_U=u+s−2(o+2) y log₂ C son constantes. En la selección anterior se aproxima (2m−1)β+log₂ C a un entero k_m y se usa p=q−Δ_U−(d−k_m); todo lo demás es igual. Los tramos fijos previos alcanzan L(x) antes de cualquier visita a 1 para x suficientemente grande. Si se pide un bloque de ℓ, refine de antemano la clase binaria mediante la [prueba de Gao y Alpacas](RACHAS_CARGA.md). Las imágenes de los impares de carga p abren bloques completos de longitud ℓ dentro del destino. Una imagen intermedia de carga distinta o no terminante separa las piezas que contienen estos bloques. Se cuenta la clase del primer miembro del bloque, sin exigir que sea el borde izquierdo de la pieza maximal.

El [control entero](verificar_transporte_piezas.py) comprueba las identidades de conteo en impares, la monotonía al cambiar de clase ternaria, la fórmula de escala, las preimágenes sucesivas y los signos en primeras llegadas concretas. Como ejemplo, entre los impares de 101 a 1499 hay 14 piezas impares de carga −12. La transformación con m=2 y H=3 certifica 14 piezas separadas de carga +32 mediante imágenes ordenadas y separadores concretos. Además, los 590 impares de carga −12 en [262144,1,065·262144) ocupan 399 piezas en el orden impar. Sus imágenes certifican **al menos 399 piezas distintas de carga +32** dentro de [10931459492128402088,11641944023162038952], una ventana de anchura menor que el 6,5 %. La [tabla de 399 testigos y 398 separadores](certificado_399_piezas.csv) permite verificar la afirmación por primera llegada directa de 797 enteros, sin hipótesis analíticas y sin recorrer todo el intervalo. Son comprobaciones finitas. El paso asintótico, incluida la selección entre cargas, es la prueba escrita.

Una [prueba con leyes débiles](PIEZAS_LEY_DEBIL.md) reduce los insumos para las octavas y, usando el residuo terminal, para las ventanas más estrechas.
