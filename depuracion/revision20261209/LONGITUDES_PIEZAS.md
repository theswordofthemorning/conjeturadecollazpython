# Alpacas. Longitud media de las piezas de carga y saltos entre vecinos

En el mapa abreviado positivo, B es la cuenca de primera llegada a 1. E cuenta los pasos abreviados, O las entradas impares y λ=E−2O. Una pieza es un tramo maximal de enteros consecutivos que terminan con una misma carga, recortado al intervalo observado. Una semilla fuera de B recibe una etiqueta separada ⋆. En todo lo que sigue se permite que la densidad h de B sea menor que uno. Frinkle y Nikzad preguntan por la distribución espacial de estas piezas. [Frinkle–Nikzad, §9](https://hexagonmath.org/pdf/2612.00891v1).

**Resultado sobre la media.** Fije c>1 y un intervalo real J con interior no vacío, incluido J=ℝ. En [Y,cY) guarde las piezas cuya carga satisface λ/√b∈J, donde b=log₂Y. Elija una de esas piezas dando el mismo peso a cada pieza y mida su longitud en enteros. Para Y suficientemente grande, su media está entre dos múltiplos positivos de √b. Vale en cada ventana, también cuando c=1,065. Se utilizan la [ley gaussiana débil de la carga](FRONTERA_CARGA.md) para la cota superior de la media y la tasa de sincronización de vecinos para la cota inferior. Una banda de anchura fija en la variable λ/√b reúne un número creciente de cargas. La longitud media de una carga individual sigue abierta. [Leen, ley global del reloj](https://doi.org/10.5281/zenodo.23046896). [Leen, teorema A de sincronización](https://doi.org/10.5281/zenodo.23268751).

**Dos muestras distintas.** Para piezas de longitudes L₁,…,L_P, la media por pieza es ΣLᵢ/P. Una semilla uniforme entre las semillas de esas piezas observa en cambio ΣLᵢ²/ΣLᵢ. En [262144,279184) se contaron exactamente 1035 semillas de carga −12 y 499 piezas. La media por pieza es 1035/499≈2,07 y la mediana inferior es 1. Por semilla, la media es 411/115≈3,57 y la mediana inferior es 3. El resultado asintótico anterior controla la primera media en una banda fija de cargas normalizadas. El [verificador](verificar_longitudes.py) reproduce por dos mapas el siguiente histograma.

| Longitud | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Piezas | 265 | 104 | 68 | 24 | 14 | 7 | 8 | 3 | 1 | 1 | 1 | 0 | 2 | 1 |

## Una desigualdad finita para cada umbral

Sea Y≥4 entero, I=[Y,2Y) y T=(4Y−1)/3. Divida I en A=[Y,T) y B′=[T,2Y). En A tome los impares y aplique z=(3x+1)/2. Sus imágenes son los z≡2 mod 3 de [(3Y+1)/2,2Y), y ganan una unidad de carga. En B′ tome x≡1 mod 4 y aplique z=(3x+1)/4. Sus imágenes son los z≡1 mod 3 de [Y,(6Y+1)/4), y conservan la carga. Las dos franjas de llegada particionan los **enteros** de I: el intervalo entre (6Y+1)/4 y (3Y+1)/2 carece de enteros. Las dos ramas preservan la terminación y no pasan por 1 antes de z.

Para un q entero ponga v_q(x)=1 si x termina con λ(x)≤q y cero en otro caso. Sea P_{≤q} el número de componentes consecutivas de este conjunto en I. La siguiente desigualdad es incondicional:

    P_{≤q}+1 ≥ (3/10) · #{x impar en A : x∈B, λ(x)=q}.

**Prueba.** En cualquier pieza [l,r]⊂I, para un resto a módulo m, las sumas parciales de 1−m·1_{n≡a} tienen módulo ≤m−1. Una suma por partes con el peso decreciente 1/n da error ≤(m−1)/l al reemplazar la suma completa por m veces la de ese resto. Al cortar I en sus dos franjas se divide a lo sumo una componente. Para la muestra inicial, con módulos 2 y 4, el error total es ≤3(P_{≤q}+1)/Y. Para la final, con módulo 3, es ≤2(P_{≤q}+1)/Y. La suma completa de v_q(n)/n sobre I es la misma antes y después de la partición. Por tanto la diferencia entre ambas muestras con sus factores es a lo sumo 5(P_{≤q}+1)/Y.

Para s=2 o 4 se tiene s/x−3/z=s/[x(3x+1)]>0. En la rama de ganancia uno, cada x de carga exactamente q aporta 2/x a la diferencia y los demás aportan una cantidad no negativa. En la otra rama todos los aportes son no negativos. Como x<4Y/3 en A, cada testigo aporta al menos 3/(2Y). Esto prueba la desigualdad.

Con la [cota puntual de ventanas](VENTANAS_CARGA.md) para impares, A contiene ≥c_KY/√b testigos para **cada** |q|≤K√b, para todo Y grande. Por tanto el umbral λ≤q presenta al menos ese orden de componentes en cada octava. El número de cambios de su indicador es 2P_{≤q} menos los valores del indicador en los dos bordes. La tasa de sincronización los acota por O(Y/√b). Cada umbral central tiene por tanto Θ_K(Y/√b) cruces en cada octava bajo ambos insumos. Saltar de −2 a +2 cruza el umbral cero aun cuando ninguno de los dos vecinos tenga carga cero.

## El número de piezas en una banda de cargas

Ponga v=2/log₂(4/3), sea φᵥ la densidad normal centrada de varianza v, y sea P_Y(J) el número de piezas individuales en la banda J. Se distinguen piezas contiguas con cargas diferentes aun cuando ambas estén en J. Para una octava,

    liminf √b·P_Y(J)/Y ≥ (h ln(4/3)/5) ∫_J |φᵥ′(u)| du.

Tome f∈C² de soporte compacto contenido en el interior de J, defina F(n)=f(λ(n)/√b) en la cuenca y F(⋆)=0. En cada pieza F es constante, aunque puede tener signo. Los mismos errores de muestreo se acotan por 5||f||∞(P_Y(J)+1)/Y. Cambiar el peso de llegada por el de salida cuesta a lo sumo 4||f||∞/(3Y), por la identidad de pesos anterior y la longitud Y de la octava. La rama de ganancia cero se cancela. El valor absoluto que queda por acotar es

    |2 Σ_{x impar en A∩B} [f(λ(x)/√b)−f((λ(x)+1)/√b)]/x|.

Al multiplicar por √b, Taylor y la ley débil dan como límite h ln(4/3)|∫ f′ φᵥ|. Para obtener la ley en A con peso 1/x, se restan los conteos acumulados en dos extremos fijos y se aproxima 1/(x/Y) por constantes en una partición. Para quitar los pares se usa λ(2n)=1+λ(n), cuyo desplazamiento tiende a cero tras reescalar. El factor 2 compensa la proporción de impares. Integrando por partes y aproximando el signo de φᵥ′ en el interior de J por funciones suaves acotadas por uno se obtiene la desigualdad.

Por otra parte el número total de piezas terminantes es a lo sumo uno más el número de cambios de etiqueta completa, incluyendo ⋆. Una fusión equilibrada conserva esa etiqueta: el ciclo abreviado de 1 añade dos pasos y un impar, de carga cero. Para t=⌊log₂(Y/ln Y)⌋, la proporción de restos malos módulo 2ᵗ es p_t∼κ/√t según Leen. En una ventana con H enteros hay a lo sumo (H+2ᵗ)p_t pares malos. La ocupación de J dividida por Y tiende a h∫_J φᵥ en [Y,2Y). Si M_Y(J) es la media por pieza, salen las cotas explícitas

    (h/κ)∫_J φᵥ ≤ liminf M_Y(J)/√b ≤ limsup M_Y(J)/√b
                 ≤ 5∫_J φᵥ / [ln(4/3) ∫_J |φᵥ′|].

Los extremos de J son conjuntos de masa gaussiana nula. Las constantes son finitas y positivas incluso para una banda alrededor de cero de anchura pequeña pero fija.

## Cómo localizar la prueba en una ventana corta

Para demostrar el orden en [Y,cY) con c>1 arbitrario, fije dos pares de enteros (o₊,e₊), (o₋,e₋) con r₊=3^o₊/2^e₊>1>r₋=3^o₋/2^e₋ y 1<c₀=r₊/r₋<c. Se pueden tomar oᵢ<eᵢ<2oᵢ: las partes fraccionarias de o log₂3 se acercan tanto a cero como a uno para o arbitrariamente grande. En la [palabra de o impares y e−o pares](PIEZAS_CARGA.md), x recorre una clase módulo s=2ᵉ, z recorre una clase módulo t=3ᵒ y z=(t/s)x+d con d=(3ᵒ−2ᵒ)/2ᵉ fijo. Su ganancia de carga es g=2o−e>0. Para Y grande, todos los prefijos están por encima de uno.

Para c=1,065 sirven (o₊,e₊)=(12,19) y (o₋,e₋)=(17,27). El factor c₀ es exactamente 256/243<1,065, y las ganancias son 5 y 7.

En [Y,c₀Y) corte en Y/r₋. Las imágenes de las dos franjas por las pendientes puras r₊ y r₋ cubren consecutivamente [r₊Y,c₀Y) y [Y,r₊Y). Las constantes aditivas d sólo alteran O_c(1) enteros en los extremos. Para el cálculo ponderado, |s/x−t/z|=O_c(1/Y²) en cada par. El coste total de ambos efectos es O_c(1/Y). La cota de muestreo en piezas es ≤C_c||f||∞(P_Y(J)+1)/Y con C_c fijo. Al expandir el cambio de carga por Taylor, la derivada aparece multiplicada por

    h [ g₊ ln(1/r₋) + g₋ ln(r₊) ] > 0.

Para ver esto sin importar una ley en progresiones ternarias o binarias, se puede reemplazar la muestra inicial de f′ en cada clase por la suma completa, mediante la misma cota en piezas. Este error viene multiplicado por 1/√b. En la desigualdad original añade a lo sumo O_{c,f}((P_Y(J)+1)/(Y√b)), que se incorpora al coeficiente del lado derecho. La ley débil sin condición de resto evalúa las dos sumas completas. Para cualquier f con ∫f′φᵥ≠0 sale P_Y(J)≥c_{J,c}Y/√b: se puede elegir f suave sobre cualquier subintervalo que esté a un solo lado de cero. Separaciones interiores en la ventana contenida siguen siendo separaciones en la ventana mayor. La cota superior de la tasa de vecinos y la ocupación h(c−1)Y∫_Jφᵥ completan el resultado sobre la media. Esta prueba utiliza únicamente la ley global y la tasa de sincronización, incluso en la ventana de 6,5 %.

**Cada umbral en una ventana arbitrariamente estrecha.** Si además se importa la estimación puntual de la [nota de ventanas](VENTANAS_CARGA.md#un-intervalo-que-contiene-muchos-representantes-de-una-carga-prescrita) con el insumo de predecesores positivos, cada umbral central q tiene Θ_{c,K}(Y/√b) cruces en cada [Y,cY), para cualquier c>1 fijo. Para verlo elija primero 1/c<r₋<1 y una subventana fija con margen dentro de [Y,Y/r₋), de anchura logarítmica a>0. En la rama positiva elija luego 1<r₊<c r₋ con g₊ tan grande como se necesite. Esto es posible por las aproximaciones recurrentes de o log₂3 a enteros desde arriba. Para el indicador v_q, cada fuente de carga p∈[q−g₊+1,q] en la clase binaria de esta rama aporta s₊/x al cambio; en la otra rama la ganancia también es positiva. Los extremos de las imágenes cuestan O_c(1/Y), y el mismo muestreo acota el cambio por C_c(P_{≤q}+1)/Y.

Fije una sola unidad terminante, por ejemplo 5. La cota puntual con transferencia de congruencias da ≥c₁Y/√b fuentes en la clase binaria exigida cuando uno de los puntos p+βj−R(5) cae en el interior de la subventana logarítmica con un margen fijo. En un bloque suficientemente largo de p consecutivos sus fases módulo β forman una red de paso máximo menor que a/2: las traslaciones por uno son una rotación irracional y una órbita finita suficientemente larga cubre el círculo hasta esa precisión. Fijando g₊ acorde con a, algún p sirve para todo Y,q; la elección de la clase binaria no cambia esta condición de fase según la fórmula de transporte de la nota de ventanas. Los desplazamientos de p son fijos frente a √b. Se obtiene P_{≤q}≥c₂Y/√b dentro de la suboctava, y la tasa de sincronización da la cota superior en toda la ventana. Esto puede suceder incluso en ventanas vacías de la carga exacta q, pues los vecinos pueden saltarla.

**Duración media a uno y otro lado.** En [Y,cY) tome ahora como tramos las componentes de v_q=1 y de v_q=0, con longitudes medias M₁ y M₀. Ambas son Θ_{c,K}(√b) para cada umbral central bajo los insumos del párrafo anterior. Su cociente admite una fórmula más precisa que sólo usa la ley débil. Uniformemente para |q|≤K√b,

    M₁/M₀ = h Φ(q/√(vb)) / [1−h Φ(q/√(vb))] + o(1).

Φ es aquí la distribución normal **estándar**. La ocupación de cada lado viene de la ley débil con error uniforme por continuidad de Φ. Las cantidades de componentes de ambos lados difieren en a lo sumo una porque alternan. Para que su cociente tienda a uno basta que ambas crezcan sin límite: para cualquier m fijo divida [Y,cY) en m subintervalos de proporciones fijas. La ley débil da masa positiva de ambos lados en cada subintervalo para Y grande, uniformemente en el rango central. Hay al menos m cambios. Ésta es una ley sobre tramos por encima y por debajo de un umbral, agrupando todos sus valores de carga en cada lado. Para un q fijo el cociente tiende a h/(2−h), con los enteros fuera de la cuenca en el lado cero.

## Tamaño de los saltos: una lectura de los mismos conteos

Tome M=⌊K√b⌋ con K>0 fijo. A cada entero terminante asígnele su carga recortada a [−M,M+1], y a ⋆ asígnele M+1. La suma de las diferencias absolutas de vecinos en la octava es exactamente la suma, sobre −M≤q≤M, del número de cambios de v_q. Por la desigualdad finita y los dos bordes, es al menos 3/5 por el número de impares de A con carga en esa banda, menos 4(2M+1). La ley débil marginal da al conteo el equivalente (h/6)Y∫_{−K}^K φᵥ. En consecuencia la variación recortada es ≥c_KY en cada octava grande. La tasa de sincronización da a lo sumo O(Y/√b) cambios, de magnitud máxima 2M+1. De ahí que haya Θ(Y/√b) cambios no nulos y que su magnitud media sea Θ(√b); incluso una fracción positiva de ellos tiene magnitud ≥c′_K√b. La convención para ⋆ incluye explícitamente los bordes con la cuenca. Esto no prueba una ley de tamaños de salto condicionada a que ambos vecinos terminen.

En [2²¹,2²²), todos los enteros se verificaron terminantes. Hubo 1 058 437 cambios de carga y 587 443 cambios del umbral cero. Al recortar a [−4,5] quedaron 836 445 cambios y variación total 5 106 953. El conteo mediante diferencias de vecinos coincide exactamente con la suma de cruces por umbral.

La [nota sobre paridad y orientación](ORIENTACION_PIEZAS.md) obtiene una ley con signo para las piezas de longitud impar al promediar octavas cercanas. Todas las afirmaciones infinitas de estas notas son pruebas escritas bajo los insumos indicados, y los controles finitos registran su dominio.

[LongitudesPiezas.lean](LongitudesPiezas.lean) cubre las ramas con sus extremos enteros, el cambio de pesos, la escala 256/243 y la paridad de longitud. Las partes de análisis y muestreo por piezas se demuestran por escrito.
