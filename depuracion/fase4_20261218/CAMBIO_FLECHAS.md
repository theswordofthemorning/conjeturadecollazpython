# Leonas y Vicuñas · Qué conserva un cambio de dos flechas

[El reloj](RELOJ_NATURAL.md) · [El primer entero](PRIMER_GLOBAL.md) ·
[Límite de los plazos](LIMITE_RELOJ.md) · [Control](control/comprobarCambio.sh)

**Si sólo se conocen las leyes de la primera reunión en las progresiones,
incluso todas juntas, falta información para decidir qué casillas
contienen mínimos.** Aquí se precisa el alcance de esta observación
comparando el atajo con otros mapas. No hay contraejemplo a Collatz
en esta ficha. El resultado para el atajo sin cambios sobre la frecuencia
de los bloques se da en F4-344.

Para una función de positivos en positivos escribir
\[
 H_f(x)=\min\{j\ge0:\exists\,0<y<x,\ d\ge0,\ f^d y=f^j x\},
 \qquad\min\varnothing=\infty .
\]
Los dos índices son enteros. El suceso con plazos \(J,D\) pide que haya
una pareja de fechas con \(j\le J,d\le D\). Un mínimo de clase es un
entero con \(H_f=\infty\). Para \(f=T\) se divide el par por dos y se
aplica \((3x+1)/2\) al impar, incluso en 1.

## F4-342. Dos ejemplos y cinco controles

En \(g\) se intercambian los valores de \(T\) en dos puntos \(v,w\)
impares. Desde \(b\), tomar \(u=T^i b,\ v=T^j b,\ w=4u+1\).
Entonces \(T w=4T u\).

| \(b\) | \(i\) | \(j\) | \(v\) | \(w\) | \(H_T(b)\) | período en \(g\) |
|---:|---:|---:|---:|---:|---:|---:|
|27|5|30|283|285|59|27|
|1200991791|103|185|1188242748157|1185764128701|397|84|

En el segundo, \(v\equiv w\bmod64\) y la variación relativa de
cada imagen es menor que \(21/10000\). El dato 397 se toma de
[F4-319](PRIMER_GLOBAL.md). Se recomprueba su testigo con el reloj
2, sin repetir la exclusión de visitantes por debajo de esa fecha.

En [cinco cambios](evidencia/cambio/cambios.csv), entre 1 y 1024,
se alteran respectivamente 8, 1, 3, 1 y 2 valores de \(H\).
El programa calcula las órbitas hasta repetición. Para los plazos
\(0\le J\le32,\ 0\le D\le10\) se coteja el recorrido de los menores
con la inversión de cada destino. El último par de columnas cuenta
rectángulos por origen, incluyendo los que tienen plazo cero.
También se compara el primer tramo desde cada \(b\) por composición
afín y por pasos. [Cálculo](control/pilotoCambio.py) ·
[Ejemplos](evidencia/cambio/ejemplos.csv).

## F4-343. La parte que ve cada origen

Si en cada punto donde \(f,g\) difieren **ambos destinos son menores
que \(x\)**, todos los sucesos con los dos plazos coinciden en \(x\).
En particular \(H_f(x)=H_g(x)\). En la ruta de un visitante se puede
empezar directamente en el destino de la última flecha cambiada, con
un reloj más corto. Si es el origen el que usa una flecha cambiada,
en ese primer paso tiene asegurado un visitante con reloj cero en
ambos mapas. Aplicar los argumentos en ambas direcciones.
[RelojLocal](lean/RelojLocal.lean) prueba también el paso de los
rectángulos a un solo plazo dejando libre el reloj del visitante.

Hay una regla complementaria para **todos los orígenes menores que
el elegido**. Suponer \(H_f(b)>j,\ f^j b=v,\ i'\le j\) y
\(f^d(f(w))=f^{i'}b\). Pedir que antes de \(j\) desde \(b\) y antes
de \(d\) desde \(f(w)\) no se toquen \(v,w\). Al permutar las dos
imágenes, \(b\) alcanza \(v\) y desde allí vuelve en \(1+d+j-i'\)
pasos. Ningún menor alcanzaba \(v\) en el mapa de partida, ni tampoco
\(w\) porque lleva a \(v\). Así sus trayectorias permanecen enteras.
La repetición en \(v\) impide todo encuentro con ellos.
[CerrarVisita](lean/CerrarVisita.lean) da \(H_g(b)=\infty\).

[PilotoCambio](lean/PilotoCambio.lean) verifica los dos períodos
mínimos, con \(i'=i+1,d=2\). Para 27 comprueba el supuesto de espera
sin ayuda externa. En 16 pasos todos los menores están en \(\{1,2\}\)
y ninguno ha visitado 283. Para el segundo entero el supuesto formal
es \(H_T(b)>185\). El primer lema se aplica allí desde 1782364122237.

## F4-344. Los bloques de paridad al esperar mucho en T

Fijar una progresión \(P\) de enteros positivos con
\[
 D_P(n)=\Pr_{x\in P}(H_T(x)>n)\asymp_P F(n),\qquad
 F(n)=2^{-(1-\beta)n}(1+n)^{-3/2},\quad
 \alpha=\log_3 2,\quad\beta=H_2(\alpha).
\]
Son densidades naturales relativas a \(P\), con entropía en bits.
Tomar una palabra fija \(q\) de longitud \(l>0\) y peso \(a\).
**Entre los que esperan más de \(n\), la fracción de ventanas de
longitud \(l\) iguales a \(q\) se concentra en
\(\pi=\alpha^a(1-\alpha)^{l-a}\)**, contando también las solapadas.
Para cada desviación fija positiva la probabilidad del fallo
decrece exponencialmente en \(n\). Lo mismo vale al usar sólo
ventanas completamente contenidas en cualquier subintervalo de al
menos \(\delta n\) posiciones, simultáneamente para todos ellos y
\(\delta>0\) fijo. La palabra recoge los bits de \(T^i x,\ 0\le i<n\).

En efecto, salvo finitos enteros para cada \(n\), la espera obliga a
peso \(W\ge\alpha n\). Cada una de las palabras de menor peso da
pendiente menor que uno y por tanto descenso en los inicios grandes.
Toda palabra con \(W\ge\alpha n\) tiene, bajo la ley de bits
independientes inclinada a \(\alpha\), masa por lo menos
\[
 \alpha^W(1-\alpha)^{n-W}\ \ge\ 2^{-\beta n}.
\]
En esa ley, separar los comienzos por su resto módulo \(l\) da en
cada grupo ventanas disjuntas. En un grupo de \(s\) ventanas,
para la cola superior con desvío \(e>0\) sirve
\(\big((1-\pi+\pi e^t)e^{-t(\pi+e)}\big)^s\) por Markov. La base
vale uno en cero con derivada \(-e\), luego es menor que uno para
algún \(t>0\). Cambiar el signo de \(t\) y del desvío para la otra
cola. Sumar sobre los grupos e intervalos. Se obtiene masa
\(O(\exp(-c n))\), reduciendo \(c>0\) para pagar el polinomio.
Al pedir sólo la presencia de \(q\) se puede usar directamente
\((1-\pi)^{\lfloor n/l\rfloor}\) para la omisión.

Las paridades en los enteros recorren una vez cada palabra por período
\(2^n\), levantando un bit cada vez porque la pendiente escalada es
impar. Resultan a lo sumo \(O(2^{\beta n}\exp(-c n))\) palabras malas
de peso alto. Su densidad absoluta se divide por
\(\Pr(x\in P)D_P(n)\gg_P F(n)\), que absorbe el factor polinómico.
No se supone independencia después de condicionar.

En \([X,2X)\) vale la misma convergencia al crecer \(n\) con
\(\lfloor\log_2 X\rfloor-n\to\infty\), por la estimación uniforme
de [F4-288](RELOJ_NATURAL.md) aplicada también a la unión de
palabras malas. Aquí se suma el error relativo de transferencia.
La ley no exige que el mismo entero sobreviva para todos los \(n\).
En particular, para cada bloque fijo y todo \(n\) bastante grande
hay en \(P\) enteros arbitrariamente grandes que lo contienen con
\(n<H_T<\infty\). El límite de \(D_P\) excluye masa de espera
infinita. Se puede pedir además que hasta cualquier fecha fija
elegida en función de \(n\) no haya repeticiones. Dos fechas
distintas en una palabra fija dan pendientes distintas y por tanto
a lo sumo un inicio con igualdad.

## F4-345. Un solo mapa puede cambiar todas las casillas elegidas

Sea \(\mathcal P\) una lista finita cualquiera de progresiones como
en F4-344. Dados \(B,D,L\ge1\) enteros y \(\epsilon>0\), hay un mapa
\(g\) obtenido mediante una transposición de imágenes impares por
progresión, con las propiedades siguientes.

* Toda órbita desde \(1\le x\le B\) queda igual, por tiempo ilimitado.
  En cada progresión hay un \(b>B\) con \(H_T(b)<\infty,\ H_g(b)=\infty\).
  Estos mínimos están en clases distintas, con períodos mayores que \(L\).
* Se mantienen los pasos pares y la biyección de los impares sobre
  los positivos de resto 2 módulo 3. Sigue habiendo aumento estricto en
  los impares. Para todo \(z>0\), \(g(z)\equiv T(z)\bmod D\) y
  \(|g(z)/T(z)-1|<\epsilon\).
* Excepto en un conjunto finito de orígenes, coinciden todos los
  rectángulos de plazos, de modo que se conservan todas las leyes de
  \(H\) por densidad natural en cada progresión. Cada clase nueva
  tiene densidad positiva en todas ellas.

**Elección de los dos puntos.** Basta trabajar con
\(\epsilon<1/4\). Escribir \(D=2^s d_0\), \(d_0\) impar.
Fijar \(t\ge\max(1,s)\) y \(r>0\) tal que \(4^r\equiv1\bmod 3d_0\).
Elegir \(a>L\) tan grande que
\(G=3^a/2^{a+t}>4^r\). Fijar un entero \(M>1\) con
\(4^{r/M}<1+\epsilon/4\) y \(R>Md_0\).
Usar F4-344 con el bloque \((1^a0^t)^R\) en los primeros \(n\)
bits. Primero se fija \(n\), después se hace grande \(b\in P\)
con \(n<H_T(b)<\infty\).

Sean \(u_i\), \(0\le i<R\), los últimos impares de las rachas
de unos del bloque. Se tiene \(3u_i+1\equiv0\bmod2^{t+1}\).
Para \(i<k\),
\[
 u_k=G^{k-i}u_i+O(1).
\]
El término acotado es uniforme por finitud de las elecciones.
Todos los sitios hasta \(n\) son al menos \(b\) por la espera.
Clasificar \(i\) por \(u_i\bmod d_0\) y por el intervalo de
longitud \(1/M\) de la parte fraccionaria de \(i\log_4(G)/r\).
Dos índices \(i<k\) coinciden. Para algún \(p>0\) múltiplo de \(r\)
se tiene \(|p-(k-i)\log_4 G|<r/M\). Hay un techo fijo \(p_0\).
Pedir desde el comienzo que no haya repetición hasta \(n+2p_0+2\).

Escribir \(u=u_i,\ v=u_k,\ U=T u\), con fechas \(h,j\) de \(u,v\).
Poner
\[
 w=(4^p(3u+1)-1)/3,\qquad T w=4^p U.
\]
Es un impar positivo mayor que \(u\), coincide con \(u\) módulo
\(d_0\) y con \(v\) módulo \(2^s\) por la divisibilidad anterior.
Por la estimación de \(G\), tanto \(w/v\) como \(v/w\) son menores
que \(1+\epsilon\) para \(b\) grande. Las dos razones de las imágenes
están entre esos extremos. El cambio conserva el aumento estricto.

El tramo añadido consta de \(2p\) pares desde \(4^p U\) hasta
\(2U\) inclusive. Ni \(w\) ni esos pares aparecen en el prefijo
hasta \(v\). En caso contrario se llegaría otra vez a \(U\) dentro
del margen sin repeticiones, o se llegaría a la misma fecha \(h+1\)
con predecesor par, cuando el predecesor era \(u\) impar. Los
pares añadidos son distintos y evitan \(w\). F4-343 con \(i'=h+1\)
da un período de longitud exacta \(j-h+2p>L\) y una nueva clase
de mínimo \(b\).

**Orden de las modificaciones.** En cada elección tomar \(b\) por
encima de \(B\), de todos los puntos cambiados antes y de sus dos
imágenes. El reloj hasta allí es el de \(T\) por F4-343, el prefijo y
el tramo añadido no tocan los cambios anteriores. El nuevo intercambio
preserva cada órbita iniciada por debajo de \(b\) en el mapa que tenía
justo antes. Por encima de todas las imágenes modificadas se aplica
F4-343 directamente a \(T,g\).

**Masa.** Una clase de \(g\) tiene indicador invariante por \(T\)
por encima de un umbral, de modo que tiene densidad común en las
progresiones por el [resultado de Banthia](../zorro20261213/cruce20261218/LEY.md)
para marcas estables a partir de un corte. Para una clase nueva,
elegir en su ciclo un sitio \(z\) no divisible por 3, por ejemplo
\(4^p U\). Tomar \(c=2^m z\) por encima de todos los cambios. Las
primeras entradas en \([1,c]\) por \(c\) bajo el mapa clásico
también entran por \(c\) en \(T\), pues el sitio omitido en cada
paso impar por encima del umbral sigue por encima. Hasta allí sigue
valiendo \(g=T\) y los pasos desde \(c\) hasta \(z\) son pares. La
[primera entrada](../zorro20261213/cruce20261218/TRONCO.md) da masa
positiva. No se estima la masa con independencia del mapa elegido.

**Qué afecta al nueve.** Se pueden elegir juntas todas las casillas
señaladas por la última columna de [F4-295](LIMITE_RELOJ.md) a la
precisión fija deseada. En el mapa modificado hay mínimos reales en
más de 100 partes por mil millones en **cada** uno de los cinco
padres, con la misma ley de \(H\) que en \(T\). La fórmula impar
de \(T\) en todos los sitios sí distingue esos mapas. Sólo se
descarta una deducción basada exclusivamente en las leyes y demás
propiedades conservadas.

## F4-346. Infinitos cambios con error de densidad cero

Se admite igualmente una lista numerable de progresiones de F4-344,
con repeticiones. Para el intercambio \(i\), tomar \(D_i=i!\),
\(\epsilon_i\downarrow0\), \(L_i\to\infty\) y \(b_{i+1}>2B_i\),
donde \(B_i\) es el máximo de los dos puntos y las dos imágenes de
la pareja \(i\). Así \(g/T\to1\) y \(g\equiv T\) finalmente para
cada módulo fijo. Las órbitas de cada entero se estabilizan enteras
al construir \(g\), porque todos los cambios posteriores preservan
todos los inicios anteriores a su \(b\). Cada \(b_i\) conserva
su calidad de mínimo. Para este argumento no se necesita positividad
de las masas en el límite de los mapas.

Para contar **todos** los cambios de \(H\), el origen \(x\) sólo
requiere considerar el intervalo \([b_i,B_i]\) que lo contiene,
si lo hay. Las modificaciones posteriores preservan las órbitas
de todos los inicios hasta \(x\) inclusive y las anteriores se
pueden borrar por F4-343. En \([2^{h-1},2^h)\) hay a lo sumo una
de esas ventanas que lo toca.

Para un intercambio aislado sea \(S\) la órbita completa hacia
adelante desde \(w\) bajo \(T\). Contiene \(v\) y es estable bajo
ambos mapas. Fuera de \(S\), los caminos hasta la primera entrada
son idénticos. En particular los encuentros en sitios exteriores
son los mismos, también con plazo para el visitante. Si cambia \(H\)
en \(x\), la entrada de \(x\) ocurre en algún \(z\in S\) a una
fecha \(k\) y **ningún menor puede entrar por primera vez en \(z\)**.
Si lo hiciera habría encuentro común a más tardar en \(k\), y todos
los anteriores ya coincidían. Por eso cada \(z\) admite a lo sumo
un \(x\) afectado.

Escribir \(M(h,K)=\#T^K([0,2^h))\). Si \(k>K\), entonces
\(H_T(x)>K\) y los sitios \(T^Kx\) de estos \(x\) son distintos.
Si \(k\le K\), para un \(T^K x\) dado el sitio \(z\) debe estar
en \(S\) a distancia hacia adelante a lo sumo \(K\) de él. Hay a
lo sumo \(2K+1\) posibilidades. Las que preceden a la primera
aparición del destino están en los \(K\) lugares previos, y las
posteriores sólo sirven si están en el ciclo del destino, a lo
sumo \(K\) predecesores cíclicos y él mismo. Por tanto en esa
octava el número de cambios es a lo sumo \((2K+2)M(h,K)\).
Con \(K=O(h\log(h+2))\) de [F4-56](REGRESOS.md), sumando se obtiene
\[
 \#\{1\le x\le X:H_g(x)\ne H_T(x)\}
 \ll X^\beta \frac{\log(2+\log X)}{\sqrt{1+\log X}} .
\]
El conjunto tiene suma de recíprocos finita. Se conservan así las
leyes naturales de \(H\) en todas las progresiones, aun para pruebas
que dependan del origen y elijan un plazo diferente en cada uno.
La conclusión para infinitos cambios se refiere a \(H\) con reloj
libre del menor.

### Evidencia

```bash
bash control/comprobarCambio.sh
```

[Lean 4.35.0-rc2 y leanchecker](evidencia/cambio/axiomas.txt) cubren
F4-343 y los enunciados concretos señalados. F4-342 incluye cálculo
externo. F4-344 a F4-346 son pruebas escritas. Los cambios sirven
para comparar hipótesis. No se ha añadido una sola casilla retirada
en el mapa original.
