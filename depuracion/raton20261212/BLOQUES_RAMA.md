# La copa en bloques de una rama

[Plazo de los Mersenne](PLAZO_NUCLEO.md) · [El factor 729](NUCLEO_POSITIVO.md) · [Frecuencias y un solo bit](FRECUENCIA_NUCLEO.md) · [Control](control_bloques_rama.py) · [Salida](evidencia_bloques_rama.txt)

## Cuánto cabe bajo un mismo vértice

Se usa T(x)=x/2 para x par y (3x+1)/2 para x impar. El reloj h cuenta pasos de T. El peso sₕ(x) suma las paridades en las fechas 0,…,h−1. Se permiten semillas no negativas en la aritmética de residuos. Toda afirmación de llegada a 1 se refiere a enteros positivos.

Sea R(x)=9x+2. Partimos de cualquier semilla w≥0 y de los 2^m índices consecutivos n,…,n+2^m−1, con igual peso para cada índice. En cada posición i miramos D+1 sitios consecutivos de la rama, desde x=R^i(w) hasta R^D(x). Se pregunta si **todos llegan al mismo entero con relojes de a lo sumo m+1 pasos**, permitiendo inicialmente relojes distintos. Para m≥1, D≥1 y 2n≥m+3, la fracción que falla es

    Θ(min(1,D/√m)).

Las constantes son absolutas. Si D/√m tiende a cero, la fracción con vértice común tiende a uno. Si D/√m tiende a infinito, la fracción con vértice común tiende a cero. La prueba de este último límite usa la cota por reflexión que sigue. También se obtiene el mismo orden de fallo si sólo pedimos el encuentro de los dos extremos.

Es un resultado sobre **proporciones de posiciones iniciales** en cada bloque. Para decidir una posición dada hace falta considerar sus bits concretos.

## Cuándo se sincronizan dos relojes libres

Escribimos Apto(h,p,q,x,y) si T^h(x)=T^h(y) y p+sₕ(x)=q+sₕ(y). Se conserva al prolongar h. Además la traslación

    T^h(x+2^h v) = T^h(x) + 3^sₕ(x) v

muestra qué se conserva en toda la clase al mover x e y con pendientes 3^p y 3^q. La condición de pesos hace coincidir las pendientes finales.

Para i≤h y c=3^sᵢ(x)·2^(h−i) se tiene

    c x ≤ 2^h T^i(x) < c x + 3^h,     c ≤ 3^h.

Se obtiene al iterar la regla afín de T. Si y=3^g x y x≥3^h, dos relojes i,j≤h que se encuentran obligan a c=3^g c′. Dos múltiplos distintos de x distan al menos x. La factorización da i=j y sᵢ(x)=g+sⱼ(y). Al avanzar ambos hasta h, la reunión equivale a Apto(h,0,g,x,y).

Para y=R^d(x) usamos 4y+1=9^d(4x+1). El número 4·2^h T^i(x) cae entre c(4x+1)−3^h y c(4x+1)+4·3^h, con extremo superior abierto. Si 4x+1≥5·3^h se fuerza c=9^d c′ por el mismo argumento. El encuentro por dos relojes libres equivale entonces a

    E(m,d,x) = Apto(m+1,0,2d,x,R^d(x)),     h=m+1.

El tamaño se cumple para i≥n en la cabecera de esta nota. Una lista de éxitos desde el mismo x proporciona un único vértice a fecha m+1. Véanse [PlazoRama](PlazoRama.lean), [PeriodoNucleo](PeriodoNucleo.lean) y [CuentaRama](CuentaRama.lean).

## Cuenta exacta y ley utilizada

E sólo depende de x módulo 2^(m+1) por [la traslación de clases](PodaMersenne.lean). R conserva la paridad s=w mod 2. En cada bloque los residuos de R^i(w) son exactamente los 2u+s con 0≤u<2^m, una vez cada uno. En efecto, igualar dos residuos equivale a igualar las potencias de 9 módulo 2^(m+3) tras cancelar el impar 4w+1. El orden es 2^m, incluido m=0. Esto prueba la cuenta simultánea para cualquier lista finita de saltos en [PermutarRama](PermutarRama.lean) y [CuentaRama](CuentaRama.lean).

Después del primer paso la pareja queda en

    v,  3^(2d) v + b,    b = (1−2s)(9^d−1)/8,
    v = u si s=0,    v = 3u+2 si s=1.

Ambos pesos han aumentado en s. Los m bits bajos de v son uniformes. Para estudiar b negativo se puede tomar un representante suficientemente grande de cada clase. La prueba se refiere a los mismos bits libres para los dos miembros.

Para un par general v, 3^g v+b con g≥1 se parte de una diferencia de pesos g. Por [Cigarras](../revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md), la probabilidad de seguir sin acuerdo de sitio y peso al cabo de m pasos es a lo sumo

    C (1+g+√ln(2+|b|))/√m.

En sentido inverso, antes de anular el desfase, las diferencias de paridad lo mueven en ±1 con signo justo. Dado el prefijo, el siguiente bit invierte ambas paridades, pues las pendientes son impares. Así se conoce de antemano si habrá cambio, y en caso de cambio el signo es equiprobable. Podemos asignar signos justos sucesivos a esos cambios, completando con signos auxiliares los que no se usen. En m pasos hay a lo sumo m cambios. Si el paseo de g no toca cero en m cambios, falla el encuentro equilibrado. Por reflexión en cero, con Sₘ suma de m signos justos independientes,

    P(fallo) ≥ P(1−g ≤ Sₘ ≤ g).

En efecto para cada extremo positivo se restan los caminos reflejados que saldrían de −g. Se obtiene P(Sₘ≥1−g)−P(Sₘ≥1+g). Las masas binomiales de paridad admisible a distancia ≤√m del centro tienen orden 1/√m por Stirling y el cociente de términos consecutivos. La cota inferior es al menos c·min(1,g/√m). Tiende a 1 si g/√m tiende a infinito por la varianza m.

Para los extremos, g=2D y |b|<3^g. Para el vértice común basta que funcionen las D aristas consecutivas, cada una con g=2. Cada índice trasladado sigue recorriendo un periodo. La unión de los fallos da la cota superior, sin independencia. La inferior sigue del último extremo. Esto prueba el enunciado inicial.

## Qué conjuntos quedan pendientes

Sea m(k)=⌊log₄(k+1)⌋. La siguiente tabla indica en qué posiciones queda una pregunta después del plazo. En todas las filas se permite cualquier par de relojes entre 0 y el plazo, ambos extremos incluidos.

| Conjunto | Índice y pareja | Plazo cuyo fallo lo define |
|---|---|---|
| FaltaQ | k≥0, Q(k)=81k+20 y R(Q(k)) | m(k)+1 |
| Resta729 | k≥0, t=3^p(6k+1)+1 y 729t, p≥1 fijo | m(k)+1 |
| FaltaM | n≥13, A=2n+13, M(A)=2^A−1 y 729M(A) | A+3+⌊log₂ n⌋ |
| Resta | w≥0, w≢2 módulo 9 | Alguno de los 21 índices R^i(w), 0≤i<21, pertenece a FaltaQ |

En Q y en la fila de 729 el tamaño usado arriba se cumple porque 3^(m(k))≤k+1. En la segunda fila, tras un paso par queda u=t/2 con pendiente 3^(p+1) en k. El criterio pasa a Apto(m(k),0,6,u,729u). Su cuenta por periodo de 2^m índices es común a todas las filas p. En Q, de pendiente impar, un periodo completo tiene 2^(m+1) índices y recorre las dos paridades.

Para M(A), en A+2 pasos los sitios son R^(n+7)(0) y R^n(0). Si 2^m≤n, [CimaRama](CimaRama.lean) prueba también la necesidad de E(m,7,R^n(0)) partiendo de los relojes originales. Aquí se usa la [sincronía desde M](SincroniaNucleo.lean) para descartar encuentros tempranos. Se puede visualizar la rama de cero entera. Para r≥1, M(2r−1) y M(2r) llegan a R^r(0) en sus respectivos exponentes más dos pasos, pues T^a M(a)=3^a−1 y bastan dos aplicaciones más. Un bloque ganador une así dos Mersenne por cada posición de la rama.

[ExcepcionesRama](ExcepcionesRama.lean) y [CortesRama](CortesRama.lean) prueban que Collatz equivale a reunir sin plazo los pares restantes de Q. También basta pedir alguno de los siete saltos en cada posición pendiente de las 21 por raíz. En M basta reunir sin plazo el par de FaltaM cuando además se cumple [Pendiente](RestoNucleo.lean). El criterio de Resta729 está en [la nota de frecuencias](FRECUENCIA_NUCLEO.md).

## Tamaño de las excepciones en cualquier intervalo

Para cada conjunto E de la tabla y también para FaltaM restringido por Pendiente se tiene, cuando N tiende a infinito,

    # (E ∩ [0,N)) = Θ(N/√log N),
    sup_{a≥0} # (E ∩ [a,a+N)) = Θ(N/√log N).

La densidad superior de Banach es cero. Las constantes para Resta729 son uniformes en p. Los índices se cuentan una vez, sin ponderar por el valor de la semilla.

* En 4^m≤k+1<4^(m+1) hay 3·4^m índices. Para m≥1 ambas filas recorren periodos completos y se aplican las cotas anteriores con g fijo. Para Resta se obtiene la cota inferior tomando i=0 y w múltiplo de 9. El paso 9 es impar y se pierde como máximo un periodo al contar esos w.
* En 2^m≤n<2^(m+1), m≥4, hay un periodo exacto de la rama de cero. Incluso tras pedir Pendiente queda al menos la cuarta parte n≡0 módulo 4 antes de aplicar el filtro del plazo. En efecto esa cuarta parte cumple Pendiente y corresponde exactamente a R^n(0)=8v por [CortesRama](CortesRama.lean). Sus v recorren los 2^(m−2) residuos. Después de tres pasos los sitios son v y 3^16 v+1345211, con desfase 16 y m−2 pasos restantes. La reflexión da de nuevo la cota inferior.
* Un bloque completo de tamaño comparable a N cabe en [0,N) para N grande. Para la cota superior en un intervalo arbitrario tome h=⌊(log₂ N)/4⌋. Descarte los índices menores que 4^h, a lo sumo √N. En los demás, todo fallo implica el fallo del prefijo con parámetro h, porque Apto se conserva. Para Resta se consideran las 21 funciones Q(R^i(w)), todas de pendiente impar y con R^i(w)≥w. El coste de los periodos incompletos es O(2^(h+1)) por función. Los completos aportan O(N/√h). En M se usa el periodo de 2^h de la rama, y añadir Pendiente sólo reduce la cuenta.

Las equivalencias, permutaciones y cambios de coordenadas indicados están formalizados. Las cotas asintóticas son **pruebas escritas**, con la cota superior de Cigarras como dependencia. El [control entero](evidencia_bloques_rama.txt) ilustra lo lejos que puede quedar el régimen asintótico. En m=17 el par de 729 sólo tiene un acierto entre 131072 residuos, u=93211. Ningún resultado de densidad de esta nota afirma que los Mersenne lleguen a 1 en densidad uno. Un descenso de exponente puede desembocar en una excepción.
