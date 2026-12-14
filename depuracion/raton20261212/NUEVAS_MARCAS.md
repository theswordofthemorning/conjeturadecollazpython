# Cuántos descensos deja pendientes la marca

[Descenso por exponente](DESCENSOS_DE_EXPONENTE.md) · [Capas en Lean](CapasMarcas.lean) · [Primeras marcas en Lean](NuevasMarcas.lean) · [Control](control_nuevas_marcas.py)

## Los dos relojes

Para T(x)=x/2 en pares y (3x+1)/2 en impares, sea sₘ(x) el número de impares en las entradas de los pasos 0 a m−1, incluso tras una visita a 1. Para b≥1 use U(b)=(9^b−1)/8 y la marca

    Mₘ(b) = (T^m(U(b)), 2b+sₘ(U(b))).

La letra M con subíndice m aquí designa una pareja, distinta del Mersenne 2^b−1. Los Mersenne de exponentes 2b−1 y 2b pasan por U(b). Una marca en b es nueva a fecha m si no coincide con ninguna de 1,…,b−1 a esa fecha. Su repetición da un descenso a un índice menor. La novedad no descarta un encuentro posterior o con otros relojes.

* **Fecha fija m.** En cualquier intervalo de 2^m índices positivos quedan al menos binom(m,⌊m/2⌋) marcas nuevas. En todo el intervalo la cantidad es Θ(2^m/√(m+1)), con constantes absolutas. Vale en particular en el bloque donde se usa m=⌊log₂ b⌋.
* **Fecha propia m=b.** Para cada n≥0 hay un j con n<j≤2n+1 cuya marca es nueva a fecha j. Por tanto el [criterio de las marcas nuevas](DescensoExtensiones.lean) siempre deja infinitas obligaciones. Su número en cualquier intervalo de X índices positivos es O(X/√log X) para X≥2.

Ninguna afirmación supone que los Mersenne lleguen a 1.

## Por qué no desaparecen todas

Sea j el primer índice positivo con la marca de b a fecha m. Igualando la segunda coordenada sale

    2(b−j)=sₘ(U(j))−sₘ(U(b))≤m.

Así j≥b−⌊m/2⌋. Su marca ya era nueva a cualquier fecha k≤m porque una igualdad persiste al avanzar los dos relojes juntos. Para b=m=2n+1 se tiene j>n y se puede tomar k=j. Es [sin_fin](NuevasMarcas.lean). A fecha fija el mismo argumento acota por ⌊m/2⌋ cualquier racha de índices con marca repetida.

## Una barrera física con dos relojes independientes

**Para cada entero r≥28 hay un b entre 2r y 5r tal que hasta m=⌊6b/5⌋ no se reúne U(b) con ningún U(i) de 1≤i<b, ni se reúne ninguna de las dos cimas Z(2b−1), Z(2b) con ninguna Z(e) de 1≤e≤2b−2.** Aquí Z(e)=3^e−1. Ambos relojes recorren 0,…,m por separado desde sus respectivas entradas. Las dos cimas del mismo bloque quedan fuera de la comparación porque siempre se reúnen en dos pasos.

El argumento permite un índice menor arbitrariamente pequeño. Para t≤m escriba

    V = 8·2^m T^t(U(i)),     P = 3^(2i+sₜ(U(i))) 2^(m−t).

El [margen afín](PlazoRama.lean) y 8U(i)=9^i−1 dan P≤V+3^m y V<P+8·3^m. En cualquier encuentro con U(b) a tiempos t,u≤m, la segunda expresión principal P' es al menos 9^b. Si 12·6^m≤9^b, el valor común V es al menos 11·6^m. Por tanto el exponente de tres en P es al menos m+2, pues de lo contrario P≤3^(m+1) 2^m=3·6^m. Lo mismo vale para P'. Los dos son múltiplos de 9·3^m y su diferencia absoluta es estrictamente menor que 9·3^m. Son iguales. La potencia de dos fuerza t=u y la de tres fuerza la igualdad de los pesos ajustados. Avanzando juntos se igualan las marcas a fecha m. En sentido inverso basta la igualdad de las marcas para una cita física.

Para b≥55 y m≤⌊6b/5⌋ se cumple la condición de tamaño. Escriba b=5k+d con k≥11 y 0≤d<5. En k=11 se cumple 12·6^(6k)≤9^(5k), y se conserva porque 6^6≤9^5. Añadir d a los dos exponentes también la conserva. Esto da la equivalencia entre cita y marca en [RelojesMarcas](RelojesMarcas.lean) y [CimasSinDescenso](CimasSinDescenso.lean).

Tome ahora la primera marca de 5r a fecha 6r. Su índice b es al menos 2r y esa marca ya era nueva a fecha ⌊6b/5⌋≤6r. Como b≥56, el criterio anterior excluye todas las citas de U. Desde cualquiera de las cimas de cada bloque bastan tres pasos para llegar a su U. Si dos cimas coincidieran a tiempos t,u, avanzar tres pasos en ambas daría una cita de las U a esos mismos tiempos t,u. Es la contradicción que formaliza **sin_descenso**.

Este resultado parte de las cimas. La [barrera ampliada](MAS_DEL_DOBLE.md) incluye también las subidas y lleva el margen posterior a más del doble del índice en una sucesión infinita de bloques. Siguen abiertas las citas posteriores y la llegada universal a 1.

## El borde de un período

Ponga P=2^m. En cualquier tramo de P índices, U(b) módulo P es una permutación por [permutacion](PermutarRama.lean). Los pesos hasta m sólo dependen del residuo. Al pasar de m a m+1, las entradas x y x+P dan los mismos primeros m bits de paridad y luego paridades opuestas porque sus imágenes distan una potencia de tres. Por la recurrencia de Pascal hay exactamente binom(m,s) índices con sₘ(U(b))=s, como comprueba [por_periodo](CapasMarcas.lean).

Para a≥1 fije s y considere los t entre 0 y P−1 con sₘ(U(a+t))=s. Tome la primera aparición j de la marca de **a+t+P**. La desigualdad anterior da a≤j<a+2P. Si j≥a+P, sustitúyalo por j−P. La marca de este índice sigue siendo nueva, pues toda repetición se trasladaría al sumar P por [aplicar](ExponenteDoce.lean). Se obtiene así un representante a+u en el intervalo pedido. Su segunda coordenada es

    2(a+t)+s   o   2(a+t+P)+s.

Con s fijo, esa coordenada determina t módulo P. El envío es inyectivo, aunque la primera aparición original estuviera al otro lado del borde. [minimo_periodo](NuevasMarcas.lean) prueba la desigualdad para cada s, incluido m=0. La capa central da la cota inferior de orden 2^m/√(m+1) por la estimación binomial central.

Para la cota superior basta comparar con el índice inmediato anterior. En efecto U(i+1)=9U(i)+1. En un período, U(i) es uniforme módulo P y [Cigarras](../revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md) con diferencia de peso 2 y aditivo 1 deja O(P/√m) fallos cuando m≥1. Si se incluye b=1 se cuenta por separado. Para X≥2 arbitrario use m=⌊log₂ X⌋. Se cubre cualquier intervalo de X índices con dos períodos, permitiendo superposición. La novedad a fecha b≥m exige novedad a fecha m. Los b<m añaden a lo sumo m al total. Las cotas superiores son escritas.

## Rachas de descensos en una clase prescrita

Para L≥1, r≥0 y cualquier residuo n₀ módulo 2^r, se puede fijar una clase de n≡n₀ módulo 2^r, de módulo 2^l con

    r≤l≤C(L+r+1)^(4/3),

tal que Mₗ(n),…,Mₗ(n+L) coinciden para todo n positivo en ella. Así, los últimos L índices descienden directamente al primero, también a fecha propia si n≥l. Esto cuantifica la [construcción sucesiva de un vértice](VERTICE_MERSENNE.md#de-dos-exponentes-a-un-bloque).

### Extensión de la prueba por bits

Usamos la [reunión subcuadrática](REUNION_POTENCIAS.md#un-problema-finito-de-residuos). Su argumento vale para cualquier lista de hasta N sitios

    aᵢ + 3^pᵢ v,    0≤aᵢ≤2^N,    0≤pᵢ≤N,    N≥2,

con hasta N bits bajos de v prescritos, peso inicial pᵢ y plazo total O(N^(4/3)). Se justifican aquí los cambios en el primer tramo. En la representación 3^q v/2^t+Z el término Z parte de aᵢ. Tras los bits fijados se tiene Z+1≤(3/2)^N(2^N+1). Añada C₄ N bits justos. La [contracción de la raíz](REUNION_POTENCIAS.md#un-problema-finito-de-residuos) deja E√Z acotada por una constante absoluta si C₄ es grande. Fije una palabra con Σ√Z≤C₅ N. La amplitud de pesos es aún O(N), por el número de bits usados.

Ordene entonces las etiquetas por peso y compare vecinos. Si sus pesos difieren en g, sus sitios son X y 3^g X+d con d=Z₂−3^g Z₁ entero. Condicionado al prefijo fijado, X es uniforme en cada módulo binario porque tiene pendiente impar en los bits restantes. Ahora

    1+g+√ln(2+|d|) ≤ C₆(1+g+√Z₁+√Z₂).

La suma sobre las aristas de esta cadena es O(N) por telescopía de los g y el control de la suma de raíces. Por Cigarras en ⌈N^(4/3)⌉ bits justos, la esperanza del número de aristas que no se reúnen es O(N^(1/3)). El cuarto momento de la cuenta de impares y la contracción de √Z del [primer tramo](REUNION_POTENCIAS.md#primer-tramo-con-bits-justos) dejan simultáneamente amplitud O(N), O(N^(1/3)) etiquetas y √Z≤K N en todas. Desde ahí se aplica íntegramente la prueba por pares y la [suma de costes](PresupuestoPotencia.lean).

Aplique esta extensión con v=U(n), aᵢ=U(i), pᵢ=2i, i=0,…,L, N=4L+r+2. La identidad U(n+i)=9^i U(n)+U(i) da los sitios buscados y el ajuste 2n es común a todos los pesos. Fije v≡U(n₀) módulo 2^r. La permutación de U a precisión l y su compatibilidad a precisión r convierten la clase obtenida de v en una de n con el prefijo pedido.

### Tamaño del hueco

Para m grande, elija r=0 y L=⌊c m^(3/4)⌋ con c absoluto pequeño. Se obtiene l≤m. Se puede escoger n en [2^m,2^(m+1)) porque la clase tiene período 2^l. Las L repeticiones consecutivas se mantienen a fecha m y también a las fechas propias. En particular el mayor hueco entre marcas nuevas a fecha fija m, medido por el número de repeticiones consecutivas, está entre c′ m^(3/4) y ⌊m/2⌋. Si se exige que el tramo entero quede en el mismo intervalo diádico, basta elegir c para que l≤m−1 y escoger n en su primera mitad.

Este argumento es escrito. La existencia de grandes huecos en clases elegidas no elimina las marcas nuevas de un índice prescrito.

## Control entero

A precisión m basta almacenar q=2i+sₘ(U(i)) y z=8·2^m T^m(U(i))−3^q. El valor inicial de z es −1 y en el paso t permanece igual en un par o pasa a 3z+8·2^t en un impar. El [control](control_nuevas_marcas.py) usa esa recurrencia con residuos y coteja los enteros completos hasta m=10. Desde b>⌊m/2⌋ la novedad es periódica porque basta comparar los últimos ⌊m/2⌋ índices y trasladar todas las marcas. Para m=17 el período tiene 131072 índices, con 113895 marcas nuevas y una racha máxima de tres repeticiones. [Evidencia](evidencia_nuevas_marcas.txt) y [reproducción](comprobar_ocho.sh). Estos conteos no determinan las constantes asintóticas.

El segundo cotejo usa los enteros completos y todos los tiempos hasta ⌊6b/5⌋. Para 55≤b≤240 verifica 27249 pares de índices y obtiene 90 valores de b sin reunión de U con índices anteriores. Para esos b compara las dos cimas con ambas cimas de cada bloque anterior. La prueba universal de la barrera está en Lean 4.32.2.
