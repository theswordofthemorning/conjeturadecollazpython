# Cigarras. La paridad distingue las dos constantes triangulares

En el mapa abreviado T(x)=x/2 para x par y T(x)=(3x+1)/2 para x impar, se sigue la pareja orientada (X,3ˢX+D). X tiene la ley uniforme 2-ádica. El nivel s es la diferencia absoluta de los contadores de pasos impares, con sus ventajas iniciales incluidas. La absorción A ocurre al coincidir tanto los valores como los contadores. M cuenta, antes de A, los pasos iniciados en nivel cero con desplazamiento impar. Escribimos g(e)=Eₑ[M], h(e)=s+g(e). Las [dos familias de Cerdá](VECINDADES_Y_TRIANGULOS.md) empiezan, después de su primer paso, en e₊=(2,+1) cuando H₀ es par y e₋=(2,−1) cuando H₀ es impar.

## Resultado

Sea Δ=g(e₋)−g(e₊)=h(e₋)−h(e₊). Un certificado entero da

    12993469/134217728 ≤ Δ ≤ 715024803/2147483648,
    en particular 3/32 < Δ < 1/3.

Para cualquier entero K≥3, sea W el máximo nivel alcanzado antes de la absorción, incluido el nivel inicial. Vale simultáneamente

    1/(32K) < P₋(W≥K) − P₊(W≥K) < 3/(8K).

En K≤2 las dos probabilidades son uno. Así el máximo en la familia impar domina estocásticamente al de la familia par. Para K=3, alcanzan ese nivel el 86,83 % de la familia par y el 88,56 % de la impar (redondeo a dos decimales). Un segundo conteo encierra la diferencia entre 1,729 y 1,732 puntos porcentuales. Bajo el teorema 7.2 de Leen, la ventaja asintótica en el *tiempo* de sincronización se obtiene multiplicando Δ por 2/√π. El [piloto de Ladin](MUESTREO_CAPACIDADES.md) sirvió para identificar la dirección que merecía comprobarse. Las desigualdades de esta nota usan aritmética entera y las [cotas globales de la recompensa](COTAS_CAPACIDADES.md). [Leen](https://doi.org/10.5281/zenodo.23268751). [Cerdá Bennassar](https://doi.org/10.5281/zenodo.24944215). [Ladin](https://doi.org/10.5281/zenodo.24901908).

## Un certificado para la diferencia

Escriba r(e)=1 si s=0 y D es impar, y cero en otro caso. El núcleo P elige dos hijos equiprobables y g=r+Pg. En nivel cero los desplazamientos d y −d tienen la misma ley de recompensas y niveles futuros. Intercambiar las dos trayectorias sustituye X por X+d, que conserva la ley de Haar. Se identifica entonces ese estado con (0,|d|). El estado muerto vale cero.

Arranque con masa Q en e₋ y −Q en e₊. En un estado e se pueden retirar 2w unidades, sumar w a cada hijo y apuntar 2wr(e) de recompensa R. El entero w puede tener cualquiera de los dos signos. Tras un número finito de repartos, con masa restante μ, vale exactamente

    Q Δ = R + Σ μ(e) g(e).

La identidad se prueba en un reparto multiplicando la ecuación de g por 2w. Para reproducirla basta la tabla de pesos acumulados en los estados, en cualquier orden. Para todo estado vivo valen

    3 ≤ g(e) ≤ U(e) = 28 + [min(17s,167) + √(4+|D|/3ˢ)]/64.

Si μ(e)>0 se usa el extremo inferior para la cota inferior de la suma; si μ(e)<0 se usa el superior. Se redondea sólo la raíz hacia arriba, al entero siguiente cuando es necesario. Para Q=2²⁶, restringiendo los repartos a s≤12 y |D|≤600000, se obtiene R=5734448. Quedan 268626 estados con residuo no nulo. Cada estado exterior conserva su masa y recibe su propia cota. El límite de siete millones de repartos garantiza la terminación del generador incluso si se modifica la regla de selección.

## La mayor distancia entre los contadores

Detenga la cadena la primera vez que alcanza el nivel K o se absorbe. Escriba g_K para la recompensa esperada hasta esa parada, con valor cero en las dos fronteras. Para 0≤s<K vale 0≤g_K≤g y r+Pg_K=g_K en los estados vivos. La deriva de s por paso es r. Deteniendo primero en un número finito de pasos, se obtiene

    K Pₑ(W≥K) = s + g_K(e),     0≤s<K.

Para pasar al límite, el nivel detenido está entre 0 y K, la absorción es casi segura y las recompensas parciales crecen. Esto explica por qué el factor K multiplica la diferencia de probabilidades.

El certificado anterior sólo reparte en s≤12. Sirve a la vez para todas las paradas K≥13 si se sustituye el piso 3 por cero. Resulta el intervalo [9713401/134217728, 717775875/2147483648] para g_K(e₋)−g_K(e₊), incluso si un hijo ya es frontera. Para K=3,…,12 se detiene cada reparto al llegar a K, con Q=2²³ salvo 2²⁴ en K=12. Todos los extremos para la diferencia están dentro de (1/32,3/8). El [registro exacto](evidencia_brecha.txt) recoge las once comprobaciones. Para K=3 se cuentan además las palabras físicas hasta 160 pasos. Se dejan sin decidir las que salen de |D|≤512 o llegan vivas al plazo. La probabilidad de éxito queda entre [86826334,86827001]/10⁸ para e₊ y [88556190,88557890]/10⁸ para e₋. Este cotejo usa sólo la partición en éxito, absorción y palabras sin decidir.

Al hacer crecer K, g_K aumenta a g. También hay una cota de error explícita. Para e=e₊ o e₋ y todo entero L≥0,

    0 ≤ h(e) − K Pₑ(W≥K) ≤ L h(e)/K + 174(28/29)^L.

Las salidas pendientes sólo aparecen si se alcanzó K. En ese suceso se acotan por L+(M−L)₊, y P(W≥K)≤h(e)/K. La [cola del contador](MUESTREO_CAPACIDADES.md) da E[(M−L)₊]≤174(28/29)^L. Tomando L proporcional a ln K con constante suficientemente grande, P(W≥K)=h(e)/K+O(ln K/K²). Sumando las colas, la diferencia de los máximos medios recortados en B es Δ ln B+C+O(ln B/B) para alguna constante real C. Aquí la altura mide la distancia entre contadores, en unidades de pasos impares.

## Qué se puede afirmar sobre la profundidad de Cerdá

Sean f₋(N) y f₊(N) las fracciones de comparaciones vecinas sin certificado común en las familias impar y par. La reducción de los triángulos da f(N)=P(A>N−1). Del teorema 7.2 de Leen se deduce

    √N [f₋(N)−f₊(N)] → 2Δ/√π > 0.

Así la familia impar tiene más fallos para todo N suficientemente grande. El [certificado temporal posterior](RELOJES_TRIANGULOS.md) fija el primer umbral en N=6 y verifica el orden para cada profundidad posterior. La demostración para todo K anterior corresponde a otra magnitud.

Incluso en bloques de índices que empiezan en sitios distintos hay una comparación uniforme. Para N grande, en dos bloques de igual longitud m≥256·2^(N−1), el número de fallos en el bloque impar supera al del bloque par. En efecto, el período es J=2^(N−1). Si q=⌊m/J⌋, el bloque impar contiene al menos qJf₋ fallos y el par a lo sumo (q+1)Jf₊. Como h(e₊)<24 y 256Δ>24, se tiene 256h(e₋)>257h(e₊). La convergencia garantiza 256f₋>257f₊ para N grande, que basta para todo q≥256. Los índices y triángulos pueden variar con N.

## Reproducción

Ejecutar desde la raíz del repositorio:

    python3 -B depuracion/revision20261209/cotejar_brecha.py completo

El [generador](certificar_brecha.py) usa las seis ramas afines. El [verificador](cotejar_brecha.py) reconstruye la suma firmada fuera de la cola del generador, aplicando T por separado a X=0,1 e Y=3ˢX+D. Comprueba toda la masa residual, la recompensa, la conservación de masa contando las fronteras, la deriva de nivel y los extremos racionales. Usa enteros de precisión arbitraria y otra rutina de raíz por cuadrados. El argumento `miniatura` comprueba los bordes sin certificar el teorema. [Lean](BrechaCigarras.lean) verifica un reparto con signo, el intervalo de una suma finita y las desigualdades para bloques. La tabla concreta, el núcleo probabilístico y los pasos al límite se justifican con el cálculo independiente y la prueba escrita. Los resultados se refieren a la ley de parejas y a los certificados de los triángulos. La convergencia universal de Collatz queda abierta.
