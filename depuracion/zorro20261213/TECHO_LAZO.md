# Ratón y Leonas · Una misma clase separa a los vecinos en cada banda

17 de diciembre de 2026 · C235, B226 y A225 · [Vecinos](VECINAS_LAZO.md) · [Coste de reunión](DOBLE_LAZO.md) · [Control](evidencia_vecinas_lazo.txt)

Usar T, ∼, s=4q−1, H y J de [Vecinos](VECINAS_LAZO.md). Para Y entero positivo sea B(Y) el conjunto de q≡19 mod 24 en [Y,384Y]. Para x≥1 con

    517(x+1) ≤ 1536Y,

si x no llega a 1 entonces **algún q de B(Y) tiene exactamente uno de s−1,s en la clase de encuentro de x**. Se puede fijar x antes de variar Y. En particular Collatz equivale a que haya bandas completas de reuniones a alturas arbitrariamente grandes. No se presupone densidad positiva de una clase excepcional.

## Transporte de una propiedad

Fijar M≥2304Y. En los índices a≥1, colorear a por cualquier propiedad C(a) de 2a−1 constante en cada componente de la red bajo M. Una consulta en q pide C(q)↔C(2q). Las [identidades elementales](PasosLazo.lean) se recorren sin superar el mayor de los dos impares. En una consulta que usa 3q se pasa por 2q. Las tablas acotan el doble de cada índice intermedio.

1. Las [26 hojas de subida](bandas_lazos_20261217.txt) llevan q≡19 mod 24 a 2q con consultas del mismo resto en [2q,384q], bajo techo 2304q. Si se conocen las consultas en B(Y), se recuperan todas las de ese resto por debajo de Y por inducción descendente. En efecto, para q<Y toda consulta es mayor y sigue debajo de 384Y.
2. Las [91 hojas de descenso](caminos_lazos_20261217.txt) para 24,19 reducen a>1 bajo techo 1551a consultando 2q≤517a. Si 517a≤768Y, bastan las consultas anteriores y el techo M. Por inducción C(a)↔C(1).
3. Para x impar usar a=(x+1)/2. Para x par dividir primero por dos. Con C(a) dado por x∼2a−1, la ausencia de frontera en la banda implicaría x∼1. El paso de 2q−1 a s−1 usa una sola división por dos.

[BandaLazo](BandaLazo.lean), [VecinasLazo](VecinasLazo.lean) y [LazoFuente](LazoFuente.lean) certifican estos argumentos. Las 211 consultas de subida son apariciones en palabras afines, no un barrido de enteros. Las constantes garantizan cobertura sin pretensión de optimalidad.

## Versión bajo techo

Agregar a la red bajo M las aristas auxiliares {s−1,s} para q de B(Y). Los dos extremos ya están bajo el techo. Con C igual a la conexión a 1 en la red ampliada, los tres pasos prueban la conexión de todos los x indicados. Si x estaba separado de 1 en la red original, al salir de su componente se cruza una de esas aristas con exactamente un extremo en la componente original. [TechoLazo](TechoLazo.lean) formaliza el argumento, incluida la aplicación a 2^(2k+3)−1 cuando 2^(2k+3)≤Y y 2304Y≤9^(k+1).

Sea N(X,M) el [número de mínimos](MINIMOS_ESCALA.md) mayores que 1 hasta X bajo M. Para 517(X+1)≤1536Y resulta

    #{q∈B(Y) con J(q)>M} ≥ N(X,M).

En efecto, inicialmente tocan [1,X] exactamente N+1 componentes. Cada arista auxiliar cuyos extremos ya estaban juntos aporta cero. Cada otra arista disminuye ese número a lo sumo en uno. La cuenta es escrita. Una separación bajo M es compatible con una reunión posterior.

## Del número de mínimos al coste medio

Poner X=Y y tomar η=((3/4)ln 3−ln 2)/ln 2. La [ventana de marcas](VENTANA_MARCAS.md) da para 0<δ<η y M=⌊Y^(1+δ)⌋ al menos (cκ−o(1))Y^(1−δ) pares de B(Y) con J>M. c y κ son las constantes de esa nota. Para δ=0,12 el exponente de la cuenta es 0,88.

Más aún, para δ fijo en ese intervalo y q uniforme en B(Y),

    liminf E[min(J(q),Y^(1+δ))/H(s)] / ln Y ≥ 24 c κ δ / (383·2304).

En efecto para 0<t≤δ aplicar la cota puntual a Y^(1+t). Integrar las colas entre Y e Y^(1+δ) con cambio de variable m=Y^(1+t). Dividiendo la suma de precios truncados por Y² ln Y, el integrando es Y^(t−1) veces el número de J>m. Fatou da cκδ como cota inferior del límite inferior. Usar H(s)≤2304Y y |B(Y)|∼383Y/24. Se permite J infinito antes de truncar. Es una consecuencia escrita que usa la ley asintótica de la ventana, con los insumos de esa nota. [La familia explícita](DOBLE_LAZO.md) da por separado precios altos con encuentro garantizado.
