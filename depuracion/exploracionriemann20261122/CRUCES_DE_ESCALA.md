# Perdices. Reentradas en franjas contiguas de razón tres

Considere los tramos inyectivos de M pasos con máximo U≤M^{2+o(1)} de la [nota de ocupación](OCUPACION_CON_REENTRADAS.md). Elija cualquier X>0 y divida el eje en franjas [3ˡX,3ˡ⁺¹X), para todo l entero. En cada tramo suficientemente largo **más del 11 % de los pasos cambian de franja**. Esto vale incluso eligiendo X por separado para cada tramo. Se obtiene una franja visitada repetidamente aunque ninguna ocupe tres quintos del tiempo.

## Demostración

Con la notación de la nota, una vez dada la referencia bⱼ, saber si se cambia de nivel reconstruye la paridad eⱼ. Si se permanece, eⱼ=bⱼ. Si se cambia, eⱼ=1−bⱼ. Sea γ la proporción de cambios en M pasos. A las palabras de cruces de k pasos asigne peso v por cambio y 1−v por permanencia, con 0<v<1. Para cada referencia la suma sobre las palabras es 1. Como hay 2^{o(k)} referencias y W palabras de paridad distintas en el tramo, la media geométrica da

    (log₂ W)/k ≤ −γ log₂ v − (1−γ) log₂(1−v) + o(1).

Se puede usar v=11/100. Para γ≤11/100 el extremo derecho sin el o(1) es a lo sumo H₂(11/100)<1/2. La desigualdad estricta es 100¹⁰⁰<2⁵⁰·11¹¹·89⁸⁹. Y (log₂ W)/k≥1/2−o(1) por la altura polinómica. Obtenemos la proporción anunciada. Los saltos de nivel son de una unidad. La diferencia entre el número de subidas y de bajadas tiene valor absoluto ≤log₃U+1 por los extremos del tramo.

Hay a lo sumo s=⌈log₃ U⌉+1 franjas ocupadas. A lo sumo s llegadas por cruce son la primera aparición de esa franja en el tramo. Luego **alguna franja recibe al menos (0,11 M−s)/s reentradas** después de su primera aparición. Para una órbita eventual xⱼ≤A(j+1)² y los bloques M=⌊N/ln N⌋ se deduce más de 0,06 N/(ln N)² reentradas en alguna franja de cada bloque suficientemente tardío, pues 0,11·ln(3)/2>0,06. Se puede fijar la rejilla X=1 desde el principio. El índice l de la franja que recibe las entradas puede cambiar con N.

## Cuántas vueltas son realmente posibles

La [construcción entera para la franja de factor tres](FRANJA_TRES.md#construcción-independiente-que-dura-un-número-logarítmico-de-pasos) produce, para cada k, una semilla n y k pasos distintos en [n,3n). Ahora observe [2n,6n). En el paso j, xⱼ=Pⱼ n+Bⱼ con Pⱼ=3^⌈jp⌉/2ʲ, p=log₃2 y 0≤Bⱼ≤3k/2. Ningún Pⱼ es 2, porque 3^⌈jp⌉≠2ʲ⁺¹. La rejilla da |Pⱼ−2|n≥n/2ᵏ≥2k, así que xⱼ está en la segunda franja exactamente cuando Pⱼ>2.

Esa desigualdad equivale a ⌈(j+1)p⌉=⌈jp⌉. No hay empate porque (j+1)p es irracional. Dos de estas igualdades no pueden ser consecutivas porque 2p>1. La semilla empieza fuera, y cada fecha interior 1≤j≤k constituye una entrada desde fuera. Sumando las diferencias de techos entre 0 y k se obtienen exactamente

    entradas = k+1−⌈(k+1)log₃2⌉.

La cantidad crece como 0,36907…·k. Para k=192, el trayecto entero entra 71 veces en una misma franja y nunca repite valor. Esto excluye una cota absoluta independiente de la altura para todos los tramos finitos. En esta familia k es del orden de log n. Queda abierta una cota para el número de reentradas por franja en recorridos mucho más largos, que son los que exigiría la fuga cuadrática.

## ¿Esas vueltas obligan a regresar muy cerca del mismo entero?

Entre E≥2 puntos de entrada distintos en [X,3X) dos distan a lo sumo 2X/(E−1). En la familia construida, el orden de ese argumento elemental es óptimo en infinitas escalas. Elija k=Q−1, donde Q recorre los denominadores convergentes de p=log₃2. Para 1≤h<Q la distancia de hp al entero más cercano supera 1/(2Q), por la propiedad de mejor aproximación de los convergentes. La [demostración por el determinante de dos convergentes](MEDIA_LLEGADAS_COMUNES.md#demostración) vale para cualquier rotación irracional.

Como log₃ Pⱼ=⌈jp⌉−jp y 0≤log₃(xⱼ/n)−log₃Pⱼ≤3k/(2n ln 3), para Q grande cualesquiera dos valores del tramo distan más de 1/(4Q) en logaritmo de base tres. En altura su distancia es mayor que n·ln(3)/(4Q), usando que ambos son ≥n. Por otro lado las E entradas pertenecen a [2n,3n), y la pareja más próxima dista a lo sumo n/(E−1). Como E/k→1−p, **el hueco mínimo entre alturas de entrada es de orden n/k** en esos tramos. No se puede deducir un hueco o(n/k) únicamente de que una proporción positiva de los k pasos entre en la franja.

El trabajo de Murmuration Collatz y Aaron Kyle Solomon estudia el regreso a un valor inicial con tolerancias mucho más estrechas. Su teorema 1(b) requiere error a lo sumo x^{1−ε} en tiempo x^{o(1)}. La familia anterior tiene tiempo del orden de log n y distancias mínimas del orden de n/log n, que exceden n^{1−ε} para todo ε>0 fijo. Para utilizar ese teorema hace falta explicar por qué alguna pareja concreta de la fuga se aproxima mejor. No usamos ese preprint como premisa ni establecemos prioridad. [Time, Depth, and Description Complexity of Precise Collatz Returns, teorema 1](https://rstation.ai/problems/collatz/papers/147) · [Certificados y trayectos comprobados](evidencia_reentradas.txt).

En [bloques de altura polinómica mucho más largos](RELOJ_RETORNOS_PRECISOS.md) sí se fuerzan vueltas a distancia x^{1−ε}, junto con su tiempo de espera típico. La posibilidad de una vuelta excepcional en tiempo subpolinómico sigue abierta.
