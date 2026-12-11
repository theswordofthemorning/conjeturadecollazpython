# Vicuñas. Las primeras k antepasadas y el reloj de cada una

Para el atajo T en los enteros positivos, fijemos un blanco y≥1 y un presupuesto s≥0 de salidas impares del visitante. Se admite el reloj cero. Entre los orígenes que alcanzan y sin exceder s impares se pueden devolver los k menores, en orden numérico, con el **primer reloj de llegada de cada origen**. El coste es polinómico en s, k y la longitud binaria de y, también cuando k forma parte de la entrada. Hay al menos k orígenes porque sirven y,2y,…,2^(k−1)y. Los ciclos, incluido el de 1, se tratan en el propio algoritmo.

La misma estimación prueba una restricción individual en las dos [progresiones sin visita equilibrada](COBERTURA_DE_VISITAS.md). Para t=2048 y 4096, **cualquier** entero menor que visite algún sitio antes del primer descenso debe usar estrictamente más impares de los que ha usado el candidato hasta ese sitio. Se permite cualquier reloj. La [ley del presupuesto](PRESUPUESTO_DE_LAS_ANTEPASADAS.md) cuantifica con qué frecuencia el cálculo ordenado recupera la lista de reloj y peso ilimitados. El [orden de ganancia sin presupuesto](MINIMA_FISICA_Y_GANANCIA.md) concuerda con el físico salvo en una población con ahorro de potencia.

## Un intervalo corto para el primer origen

Escriba la llegada como y=Gn+B/2ʰ, con n≥1, G=3ʳ/2ʰ y r≤s. Sea M el máximo de ganancia sobre todas las palabras inversas legales en y con ese presupuesto. Incluye la palabra vacía. Es finito, se alcanza y se calcula por el [máximo por grados](MAXIMO_INVERSO_POR_GRADOS.md). Si Gᵢ denota la ganancia del prefijo leído desde el blanco hasta cada nuevo padre impar, entonces 3B/2ʰ=ΣGᵢ≤sM. Todos los prefijos siguen siendo legales en la misma raíz. Un camino de ganancia máxima da un origen ≤y/M. Para cualquier camino, y≤Mn+sM/3. En consecuencia la menor antepasada a satisface

    max(1, ⌈y/M−s/3⌉) ≤ a ≤ ⌊y/M⌋.

El intervalo contiene como máximo ⌊s/3⌋+1 enteros. Probarlos en orden por iteración directa devuelve el primer origen y su reloj. Un camino desde n, de h pasos y con r impares, termina a lo sumo en n·2^(2r−h), pues cada paso impar multiplica como máximo por dos. Su extremo positivo obliga a h≤log₂ n+2s. La búsqueda incluye el paso cero y todas las mitades permitidas aun después de gastar el último impar. [Identidad del aditivo](MAXIMO_INVERSO_POR_RESIDUO.md)

## Ordenar sin abrir todo el árbol

La cola de prioridad contiene dos tipos de entradas. Un origen individual z lleva la clave z y su reloj h hasta y. Un subárbol en z con presupuesto restante r lleva por clave el extremo inferior del intervalo anterior calculado en (z,r). Al abrirlo se introduce el origen z y se crean las ramas 2z y, si z≡2 mod 3 y r≥1, (2z−1)/3. Se omite toda rama que vuelva a y. La órbita directa es determinista, de modo que cada origen aparece en una única ruta, la primera llegada a y. La cota inferior se puede calcular en el árbol que sí admite vueltas: seguiría siendo inferior para el árbol recortado. Al extraer un origen ninguna rama pendiente puede esconder un origen más pequeño. Se termina al extraer k orígenes. Si y es múltiplo de tres o s=0 toda la lista se obtiene doblando.

Sea aₖ el verdadero origen de rango k para ese presupuesto. Toda rama abierta antes de terminar tiene clave ≤aₖ, pues cualquier origen pendiente entre los primeros k dispone aún de su entrada individual o de una rama que lo contiene. Por el intervalo, la rama **sin el recorte de vueltas** contiene un origen n≤aₖ+s/3. Concatenar su llegada a z con la ruta de z a y prueba que n llega a y con ≤s impares. Entre tales n hay a lo sumo k+⌊s/3⌋ diferentes: los primeros k y los enteros en (aₖ,aₖ+s/3]. Cada z de esa ruta está entre los primeros 1+⌊log₂ n⌋+2s sitios de alguno de esos n. El recorte evita abrir dos veces el mismo z. Esto también excluye una secuencia infinita de expansiones antes de dar la siguiente respuesta.

Se abren por tanto O((k+s)(1+log y+k+s)) ramas, usando aₖ≤2^(k−1)y. Cada una exige a lo sumo dos máximos por grados y operaciones de cola. Los enteros manipulados tienen O(1+log y+k+s) bits. Un segundo método conserva las palabras de ganancia ≥2M/(3·2^(k−1)): si a₁>s, la identidad del aditivo con Gᵢ≤y/a₁ da 3(y−Gn)≤sy/a₁≤y y por tanto Gn≥2y/3. Todo origen de los primeros k está por debajo o a la altura de 2^(k−1)a₁. Si a₁≤s, basta examinar los orígenes hasta 2^(k−1)s. Este segundo método es práctico para la comparación a k pequeño.

## Cuándo el orden por ganancia decide todos los rangos

A presupuesto fijo, existe una separación multiplicativa entre dos ganancias distintas, aun permitiendo relojes arbitrariamente largos. Para d=1,…,s se examinan los cocientes de 3ᵈ con la potencia de dos inmediatamente inferior y de la potencia inmediatamente superior con 3ᵈ. Sea gₛ el menor de esos cocientes menos uno y de 1, con g₀=1. El cociente de dos ganancias distintas, mayor sobre menor, es ≥1+gₛ. Esto cubre también el caso de pesos iguales. Para toda palabra, su origen está en [(y−sM/3)/G, y/G]. Si 3ygₛ>sM(1+gₛ), dos ganancias diferentes ordenan estrictamente los orígenes en sentido inverso. Un empate tiene el mismo reloj y peso; decide el mayor aditivo. La conclusión vale para **todo el orden**, antes de elegir k.

En particular gₛ≥(2s+2)^(−14) para s≥1. Para una razón cercana a uno se aplica la cota homogénea de Rhin a |d ln 3−e ln 2| con |e|≤2s+1. Se usa exp(v)−1≥v, y el caso de coeficientes de tamaño uno se comprueba directamente. Como M≤(3/2)ˢ, basta y>C(3/2)ˢ(s+1)¹⁵ con una constante absoluta. Esta forma uniforme permite convertir clases ternarias con un máximo nuevo en ejemplos físicos en su primer período. Para los dos grados largos de abajo basta la separación exacta en enteros. [Rhin, ecuación (7), comprobación del original](../cst20260930/revision_rozier_20261016/REVISION.md)

## Un coste obligatorio en las dos rampas largas

Para cada progresión de [cobertura](COBERTURA_DE_VISITAS.md), j=D−1, s=t+1 y P=3ˢ/2ʲ. En el último sitio anterior al descenso se tiene y/P=m+1−2ᵗ/3ˢ>m. El máximo hasta grado s es P y el único empate corresponde al candidato m, por los dos descartes de primer cruce de la ficha de cobertura.

Para una ganancia G<P con r≤s, escriba d=s−r. Si d=0 entonces P/G≥2. Si d>0, P/G es 3ᵈ multiplicado por una potencia entera de dos. Por tanto P/G≥1+g, donde g es el mínimo de 1 y de los números 3ᵈ/2^⌊log₂3ᵈ⌋−1 para 1≤d≤s. El mínimo se alcanza en d=665 para ambos presupuestos. Si un origen n≤m llegara con esa ganancia, resultaría

    Pm < y ≤ Pm/(1+g) + sP/3.

La desigualdad es imposible cuando 3mg≥s(1+g). Bastan m≥15646062 y m≥31284488 respectivamente, umbrales ya inferiores a 2ᵗ−1. Así en j sólo m puede llegar desde un origen ≤m con a lo sumo s impares. Una visita menor en un sitio i≤j con a lo sumo el peso del candidato en i se propagaría a j con a lo sumo s impares. Esto prueba la restricción anunciada para **cada miembro** en todos los sitios antes de D. La fracción con ausencia de visitas a cualquier coste sigue teniendo el denominador y las cotas demostrados en la ficha original.

## Comprobaciones

El programa compara cuatro orígenes y sus relojes para todos los y=1,…,120 en seis presupuestos, por búsqueda directa, la cola y el método de fracción fija. Para rangos de hasta 256 usa también un árbol inverso exhaustivo: si el último origen declarado es N, una rama en z ya no puede contribuir cuando z+1>(3/2)ʳ(N+1). Este árbol prescinde del máximo de ganancia. El blanco 1 comprueba las vueltas; el 27, la lista de duplicaciones. En [4096,8192) el presupuesto de 13 impares devuelve la lista completa de cuatro en 3924 de los 4096 blancos al contrastar con las órbitas completas. El primer desacuerdo es y=4120: el cuarto origen es 10011 y llega en 52 pasos; el presupuesto devuelve 10287 en 14 pasos.

El [programa](cotejar_lista_antepasadas.py) y su [salida](evidencia_lista_antepasadas.txt) reproducen los controles y las dos separaciones de ganancias. [Lean](VicunasAntepasadasOrdenadas.lean) verifica el intervalo a partir de la cota del aditivo y la contradicción por separación, junto con las desigualdades del segundo método. El orden de la cola, la complejidad y la propagación del coste tienen prueba escrita.
