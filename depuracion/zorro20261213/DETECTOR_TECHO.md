# Ratón, Leonas, Cigarras y Vicuñas · Reconstrucción de componentes desde T

17 de diciembre de 2026 · C171, B162 y A161 · [Máximo del ciclo](MAXIMO_CICLO.md) · [Evidencia](evidencia_detector_techo.txt)

Fijar M≥1 y 1≤x≤M. Se usa T(a)=a/2 para a par y (3a+1)/2 para a impar, prolongada tras 1. Red M permite P, D, R, V e inversas entre los positivos hasta M. Para n≥0 poner zₙ=27n+20 y cₙ=24n+17.

**Desde la fecha 2 inclusive, buscar la primera visita de T a un zₙ tal que cₙ>M. Se obtiene n si y sólo si la componente de x contiene la fuente cerrada sₙ.** Si falta tal visita, x pertenece a la componente del 1 o a una componente de exceso. La afirmación admite ciclos hipotéticos y trayectorias divergentes.

La fecha inicial importa. Bajo M=13, el valor 13 llega en un paso a 20 con c₀=17>13, pero 13 se conecta con 1 por 13, 10, 5, 4, 2, 1. La búsqueda desde la fecha 2 no encuentra ninguna marca exterior.

## Invariancia

Registrar la visita dos fechas antes. Entonces se busca el primer y de la órbita, desde la fecha cero, que tenga una de las dos formas

    y=36n+26 o y=108n+80,    cₙ>M.

Estas son exactamente las dos preimágenes de zₙ por T². Ambas son pares, mayores que M. La primera detección se conserva en las cuatro bajadas a→b.

- En P se omite a≤M. En R se omite el impar b al pasar de b a a=T(b).
- En D se omiten a y T(a). Si T(a) fuera una de las dos preimágenes, se tendría a≥cₙ>M.
- En V, para G=F(b)≡3 módulo 4, los primeros pares de las dos órbitas son 3G−1 y G−1. O ambos dan evento con el mismo índice o ninguno lo da. Las fechas pueden ser distintas. El sucesor de G−1 es impar y el de 3G−1 es 1 módulo 3. Ninguno es evento. Tras dos pasos coinciden.

[PrimeraMarca](PrimeraMarca.lean) prueba la conservación por todos los caminos. En sₙ el primer par es precisamente 36n+26. Por tanto una fuente cerrada determina la detección de toda su componente. La componente de 1 carece de ella. Por [el máximo del ciclo](MAXIMO_CICLO.md), una componente de exceso contiene algún dₖ=18k+13 con cierre y cₖ≤M. Su órbita desde la fecha 1 recorre el ciclo de zₖ, sin marcas mayores. Así se excluyen también esas componentes. [DetectorTecho](DetectorTecho.lean) certifica ambas implicaciones.

## Conexión de dos enteros y llegada a 1

**Para 1≤x,y≤M, Red M x y equivale a que las órbitas de T se encuentren y tengan la misma primera marca exterior, incluida la ausencia en ambas.**

En efecto, si la marca existe, la fuente común basta. En su ausencia, el encuentro fuerza que ambos lleguen a 1 o que los dos sean de exceso. En el segundo caso las [componentes de exceso distintas](CICLO_TECHO.md) tienen órbitas disjuntas. Cada arista de Red conserva el encuentro y la detección.

En particular Red M x 1 equivale a que T llegue a 1 y que cₙ≤M para toda visita a zₙ desde la fecha 2. [ConexionMarca](ConexionMarca.lean) formaliza estas equivalencias. Si x llega a 1, el **menor techo para llegar a 1** por las bajadas e inversas es por tanto

    H(x) = máx({x} ∪ {24n+17 | existe j≥2 con Tʲ(x)=27n+20}).

La cola en 1 y 2 no añade términos. Esta última extracción de un máximo finito es escrita. El coste es la mayor etiqueta de vértice en la ruta, sin cobrar longitud. El [pico ordinario](PICO_ORDINARIO.md) difiere de este mínimo por un factor acotado y óptimo.

## Dos procedimientos independientes

    python3 -B control_detector_techo.py --techos 1 7 13 16 17 128 1024 4096 16384 --plazo 1024

El [control](control_detector_techo.py) calcula primero las marcas ordinarias. Para cada x≤16384 verifica la conexión con 1 al añadir H(x), y la desconexión en H(x)−1 cuando el origen ya está presente. El proceso de uniones construye directamente las cuatro bajadas hasta 3012713. En 5612 casos el mínimo supera el origen. En nueve techos se compara además la primera marca de cada vértice con la fuente de su componente. Los resultados y axiomas se conservan en la [evidencia](evidencia_detector_techo.txt).

La [versión con plazo finito](RED_FINITA.md) permite decidir cualquier conexión sin construir la red completa.
