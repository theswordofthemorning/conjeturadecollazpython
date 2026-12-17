# Ratón, Leonas, Cigarras y Vicuñas · Emparejamiento de terminales por precio

17 de diciembre de 2026 · C201, B192 y A191 · [Precio mínimo](PRECIO_MINIMO.md) · [Evidencia](evidencia_emparejar_fuente.txt)

En los positivos tomar T(x)=x/2 en pares y (3x+1)/2 en impares, prolongado después de 1. Dos positivos están en la misma **clase de encuentro** si sus órbitas de T se encuentran, con fechas posiblemente distintas. Esto equivale a estar conectados por la red P,D,R,V e inversas bajo algún techo.

Los nodos son todos los terminales mayores que 1. Cada uno es la fuente sₙ de un único índice n≥0. Dibujar

    sₙ → m    si el mínimo m deja de ser mínimo al activar cₙ=24n+17.

Es decir, el [menor techo](PRECIO_MINIMO.md) desde m a un positivo menor vale cₙ>m. Se permiten lazos. Un circuito es una vuelta de longitud positiva por estas flechas. El término ciclo de T queda reservado a la dinámica ordinaria.

## Estructura global

[EmparejarFuente](EmparejarFuente.lean) demuestra que cada nodo tiene a lo sumo una salida y a lo sumo una entrada. Falta la salida exactamente en un [cierre](CIERRE_TECHO.md). Falta la entrada exactamente cuando el nodo es el mínimo de toda su clase de encuentro. Las flechas permanecen en la misma clase, pues sₙ y m están conectados bajo cₙ.

**Sea b el menor positivo de una clase. Un nodo x de esa clase queda fuera de los circuitos exactamente cuando b>1 y se llega de b a x por cero o más flechas.** En particular, la clase del 1 consta enteramente de circuitos en sus nodos. Que todo terminal mayor que 1 pertenezca a un circuito equivale a Collatz.

Para probarlo, fijar un techo M que conecte b y x. Mientras no se encuentre b, cada terminal y en esa componente tiene un predecesor en la misma componente. En efecto, y se conecta bajo M a un menor, y su precio no supera M. La fuente que lo empareja queda conectada con y. Si nunca se encuentra b, para toda longitud i se obtiene un camino de i flechas que acaba en x y empieza bajo M. Por el principio del palomar dos caminos de longitudes distintas salen del mismo nodo. Por unicidad de la salida, cancelar el prefijo común da una vuelta positiva en x.

Si se encuentra b y b=1, una flecha tendría que salir de 1, o x sería 1. Si b>1 no hay flecha que entre a b, de modo que b no pertenece a un circuito. La unicidad de la entrada impide que la cadena que sale de b entre en uno. [CadenaFuente](CadenaFuente.lean) y [ClaseFuente.estructura](ClaseFuente.lean) verifican la clasificación y la equivalencia.

Para una clase que no llega a 1, la [longitud finita o infinita de esa única cadena](RAYO_FUENTE.md) distingue repetición de divergencia.

## Contraste de dos construcciones

    python3 -B control_emparejar_fuente.py --hasta 200000 --cotejo 10000

El [control](control_emparejar_fuente.py) sigue las bajadas desde dₙ=18n+13 hasta una hoja. Une las componentes de esa hoja y sₙ, guardando el menor de sus mínimos y asignando el mayor a la salida de sₙ si las componentes eran distintas. Se usan así sólo índices de fuentes y el 1. Se cotejan ambos mínimos con las uniones de todas las bajadas hasta el índice 10000 inclusive.

Hasta n=200000 inclusive se obtuvieron 200001 flechas, 144707 circuitos, 120032 puntos fijos y 18308 cadenas abiertas con al menos una arista. El circuito más largo tiene 14 nodos. Un ejemplo de nueve es

    27 → 31 → 91 → 103 → 175 → 111 → 283 → 159 → 303 → 27.

Una cadena abierta en una red finita puede incorporarse más adelante a un circuito. El [criterio bajo techo fijo](CADENA_TECHO.md) identifica el momento en que pasa esto.
