# Cigarras y Alpacas. Qué parte de un entorno comparte la órbita del centro

Sea b=log₂Y, h=⌊b/2⌋ y n uniforme en los enteros de [Y,CY), C>1 fijo. Use como etiqueta a plazo h el par (Tʰ(n),Sₕ(n)), donde S cuenta salidas impares. Para r≥1 llame Dᵣ(n) a la fracción de sitios de [n−r,n+r] con etiqueta distinta de la de n. Uniformemente en 1≤R≤Y/10, para Y grande,

    E[D_R] ≍_C min(1, √(ln(2+R)/b)),
    P(sup_{1≤r≤R} Dᵣ>ε) ≤ C₁ ε⁻¹ min(1, √(ln(2+R)/b))    (0<ε≤1).

En particular, si R=Y^o(1), una fracción que tiende a uno de los centros tiene su propia etiqueta en una proporción 1−o(1) de **cada** radio hasta R. A potencias fijas de Y, la primera fórmula impide esa concentración completa en probabilidad. Hasta h ningún sitio de estas ventanas llega a 1, pues (Y−R)/2ʰ>1. Por ello la cota superior sirve también para las etiquetas finales: (pasos hasta 1, impares hasta 1) para terminantes, o ⋆ en otro caso, y en particular para la carga λ=E−2O. La cota inferior se refiere a la etiqueta a plazo h; dos clases distintas aún pueden acabar con la misma carga.

## Promediar la separación de dos sitios

Para cada desplazamiento d, la [cola de una pareja](CIGARRAS_ORDEN_DE_LA_COLA.md) da fallo O((1+√ln(2+|d|))/√h). Su comparación en los enteros con la ley diádica cuesta O_C(2ʰ/Y), uniformemente en d, porque la fusión equilibrada a h depende sólo de un residuo módulo 2ʰ. Se promedia en |d|≤R. La misma cota vale si se amplía la ventana exterior por un múltiplo fijo de R, siempre que los orígenes sigan positivos y de orden Y.

Para la cota inferior en la ley diádica se puede usar sólo d positivo. Tome k=min(⌊log₂R⌋,⌊h/2⌋). Si k≥1, al menos la mitad de los d=1,…,R se pueden agrupar en bloques completos de 2ᵏ. En cada bloque, a fecha k la diferencia firmada de pesos tiene ley Bin(2k,1/2)−k por la [identidad de pares de residuos](CAPACIDAD_Y_DISTANCIA.md). Con probabilidad separada de cero su módulo g es al menos c√k. Esto se sigue del límite central y de los finitos k iniciales, o de Paley–Zygmund aplicado al cuadrado. Desde ese prefijo, para que falte fusión en h basta que el paseo de cambios desde g no toque cero en h−k cambios: cada cambio usa al menos un paso físico. Por reflexión, esta última probabilidad es ≥c′ min(1,g/√h), usando la masa binomial central en un intervalo de anchura g. Para R=1 se usa directamente la cota inferior de la pareja adyacente. La media es por tanto al menos c min(1,√(ln(2+R)/h)). El error discreto por desplazamiento se promedia y resulta despreciable. Esta prueba también da la media diádica para cualesquiera h≥2 y R≥1.

## Todos los radios a la vez

Parta la ventana en bloques de R enteros, completando el último, y amplíe cada bloque con R sitios por lado. En el bloque ampliado de 3R elija la etiqueta más frecuente. Su número de sitios minoritarios es a lo sumo el número de pares ordenados con desacuerdo dividido por 3R, porque Σ pᵢ²≤max pᵢ para las frecuencias relativas. Al sumar en bloques, cada sitio se repite a lo sumo tres veces y cada par considerado tiene separación <3R. La estimación anterior en la ventana ampliada acota la suma de minorías por O_C(Y min(1,√(ln(2+R)/b))). No se presupone que los bloques individuales tengan ley uniforme en residuos.

En el bloque central se cuentan primero los sitios minoritarios. Si un centro restante tiene Dᵣ>ε para algún r≤R, su intervalo contiene una fracción >ε de sitios minoritarios del bloque ampliado. De esos intervalos elija, en orden decreciente de longitud, una subfamilia disjunta maximal. Sus ampliaciones al triple cubren los centros elegibles. La suma de sus longitudes es ≤(número de minoritarios)/ε por disjunción. Se obtiene el límite de la probabilidad maximal después de sumar los bloques. Para R=Y^o(1), por ejemplo, se puede tomar ε=(ln(2+R)/b)^(1/4).

## Una de las dos piezas contiguas a un cambio suele ser corta

Para la carga terminal considere los cambios entre n y n+1. Si ambas piezas contiguas tienen longitud al menos r, los r intervalos con extremos a distancia r que contienen ese cambio en su interior de aristas tienen etiquetas diferentes en sus extremos. Ningún otro cambio aparece en esos intervalos. Dos cambios así no pueden cargar el mismo intervalo. Por tanto el número de esos cambios en [Y,CY) es a lo sumo 1/r por el número de pares (m,m+r) con etiquetas distintas en la ventana ampliada. Para r≤Y/10 la cota de pareja da para su fracción respecto de **todas** las semillas

    O_C((1+√ln(2+r))/(r√b) + Y^(−1/2)/r).

Bajo la [cota inferior de cambios por ventana](../revision20261209/LONGITUDES_PIEZAS.md) hay al menos c_C Y/√b cambios de carga. Condicionado a un cambio, la probabilidad de que **ambas** longitudes sean ≥r es así O_C((1+√ln(2+r))/r). En particular el menor de los dos tamaños es acotado en probabilidad. Si r→∞ con r=o(√b/(1+ln b)²), la [exclusión de la tercera etiqueta](VECINDADES_DE_CARGA.md) implica que casi todo cambio tiene en ese entorno otro de sentido inverso entre las mismas dos etiquetas: uno de los tramos termina y el único otro color debe reaparecer. La cuenta por intervalos vale también para cada umbral central λ≤q bajo los insumos de la cota inferior de cruces para ese umbral.

En una lista de P piezas recortadas a la ventana, las largas pueden alternarse con las cortas; exactamente, si hay A pares consecutivos de piezas ambas largas, el número de largas es ≤(P+1+A)/2. En consecuencia, para cada cuantil fijo por debajo de la mediana, la longitud de una pieza elegida uniformemente entre **todas** las piezas queda acotada al crecer Y. Esto es compatible con una media por pieza de orden √b. El argumento deja abierta la media condicionada a una carga individual prescrita.

En [262144,279184), sólo 28 de los 8942 cambios tenían ambas piezas de longitud al menos cuatro, y ninguno tenía ambas de longitud ocho. Se contrastaron las etiquetas de la ventana y de sus márgenes por dos mapas.

[Cotejo por perfiles y por cambios en la ventana de cargas](cotejar_mayoria_local.py) · [Evidencia](evidencia_mayoria_local.txt).
