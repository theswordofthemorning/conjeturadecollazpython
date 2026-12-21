# Ratón y Leonas · Una fecha común y el tiempo de los mínimos

F4-67 · 19 de diciembre de 2026 · [Prueba de partida](FECHA_COMUN.md) · [Estado](ESTADO.md)

**Demostración escrita.** Los ingredientes de mezcla y de densidad se
identifican por separado. Lean verifica la parte finita del acoplamiento,
el criterio de límite cero y la presencia por bloques. No se ha
formalizado en Lean la identidad asintótica de esta nota.

## Enunciado

El mapa es \(T(n)=n/2\) en pares y \((3n+1)/2\) en impares, con
\(T(0)=0\). Se continúa después de 1. Para un positivo, su clase
son los positivos que se reúnen con él por \(T\) con índices libres.
Sea \(p_m\) la densidad natural de los que tienen mínimo de clase \(m\).
La [ley de la fase 3](../zorro20261213/cruce20261218/LEY.md) da
\(\sum_{m\ge1}p_m=1\), con el mismo reparto en cada progresión
aritmética fija, y \(p_m>0\) exactamente para los mínimos reales.
Usaremos
\[
 L=\log_2 3,\qquad \sigma=1-L/2=0{,}2075187496\ldots
\]
en bits de pérdida típica por paso de \(T\).

Fijar \(u,r\) enteros positivos y \(0<a<b<\sigma\). Para una función
\(g:\mathbb N\to[-1,1]\) y una fecha entera \(J>0\), tomar
\[
 D_J(g)=\frac1J\sum_{\lfloor aJ\rfloor\le l<\lfloor bJ\rfloor}
      2^{-l}\sum_{0\le i<2^l}g(T^J(ui+r)),\qquad
 Q_J=\{q\in\mathbb N:aJ\le\sigma q<bJ\}.
\]
Entonces
\[
 \boxed{\displaystyle
 D_J(g)=\frac{\sigma}{J}
    \sum_{m\ge1}p_m\sum_{q\in Q_J}g(T^{J-q}m)+o(1).}                 \tag{1}
\]
El error tiende a cero uniformemente en \(g\) para esos parámetros
fijos. En ambos lados la masa total tiende a \(b-a\).
La conclusión permite observaciones que dependan de \(J\).
El promedio en anchos es parte del enunciado.

## Consecuencia para la conjetura

Tomar \(a=1/128,\ b=1/6,\ g(x)=\mathbf1_{x\equiv3\bmod4}\).
Para \(m=1\) todas las contribuciones son cero. Si \(m>1\) es mínimo,
[Raices.pendiente](../zorro20261213/cruce20261218/lean/Raices.lean)
da \(149w_k(m)>94k\) para cada \(k>0\), donde \(w_k\) cuenta impares
antes de \(k\). Por [vecinos](lean/DosImpares.lean) hay al menos
\(39k/149-1\) marcas antes de \(k\). Para el intervalo de (1)
se puede perder a lo sumo todo el prefijo anterior a su extremo
izquierdo. Escribiendo \(p=\sum_{m>1}p_m\), queda
\[
 \left(b-\frac{39}{149}a-\frac{110}{149}\sigma\right)p
 \ \le\ \liminf_{J\to\infty}D_J(g)
 \ \le\ \limsup_{J\to\infty}D_J(g)\ \le\ (b-a)p .                 \tag{2}
\]
El primer coeficiente es aproximadamente \(0{,}0114200\).
Como \(2^{19}<3^{12}\) y \(3^3<2^5\), se tiene
\(1/6<\sigma<5/24\) y el coeficiente supera \(619/57216>1/100\).

**Si existe un entero positivo que nunca llega a 1, \(D_J(g)>p/100\)
en toda fecha suficientemente grande, en cualquier progresión fija.**
Por tanto basta demostrar, incluso en una sola casilla fijada antes
de tomar el límite, que existe una sucesión \(J_i\to\infty\) con
\(D_{J_i}(g)\to0\). Queda abierta precisamente esa cota superior.
El umbral a partir del cual se fuerza la señal depende de la
progresión y de la masa. Un cero finito no decide el límite.

Incluso sirve el bit \(g_1(x)=x\bmod2\). La clase 1 da la mitad
salvo los extremos. Para cada otro mínimo se cuentan al menos
\(94k/149\) impares en el prefijo y se descuenta el prefijo anterior
completo. Se obtiene
\[
 \liminf D_J(g_1)\ \ge\ (b-a)/2+
       \tfrac12(b-39a/149-110\sigma/149)p .
\]
Con Collatz hay límite \((b-a)/2\).

## 1. Pasar de potencias de dos a una suma armónica

Sea \(f(x)=g(T^Jx)\) y \(U(N)=N^{-1}\sum_{0\le x<N}f(x)\).
Para dos parejas fijas \((h,c),(h',c')\) de naturales se cumple
\[
 \frac1N\sum_{t<N}
 |f(3^h t+c)-f(3^{h'}t+c')|=o(1)
       \qquad (\min(N,J)\to\infty).                              \tag{3}
\]
Para probarlo se fija primero \(k=M^2\). Si los dos estados de
`walk` coinciden para los \(k\) bits bajos de \(t\), sus imágenes por
\(T^k\) son iguales, cualquiera que sea el resto de \(t\).
Se usan [Parejas.leer](../zorro20261213/cruce20261218/lean/ParejaFisica.lean)
y [TresPistas.palabra](../zorro20261213/cruce20261218/lean/TernasFisicas.lean).
Para \(J\ge k\) el sumando es cero allí. Sobre un período completo
de \(2^k\), la fracción de fallos es \(O_{h,c,h',c'}(1/M)\)
por [`fair_tail` de Banthia](https://github.com/anotb/collatz-density-local/blob/13d5a77337e26bec24e11c0b70c441deddf3a15c/Level/Descent/Coupling/FairTail.lean)
con coordenada real cero. El bloque incompleto cuesta a lo sumo
\(2^{k+1}/N\). Hacer crecer \(N,J\) y luego \(M\).
Todo esto vale uniformemente en \(g\).

Dos usos de (3) son importantes.

1. Si \(u,r\) son fijos, comparar \(ui+r\) con \(ui+c\),
   \(0\le c<u\), cuesta \(o(1)\) en media. Se acota la suma de
   diferencias absolutas por la correspondiente a todos
   \(t< uN\) usando el par \(t+r,t+c\), con un factor fijo \(u\).
   Por ello la media en la progresión equivale a \(U(uN)\).
2. Comparar \(3t+c\), \(c=0,1,2\), con \(t\) da
   \(U(3N)=U(N)+o(1)\). Es la misma fecha \(J\) en los dos lados.

Poner \(V(s)=U(\lfloor2^s\rfloor)\). En la banda de \(aJ-O(1)\)
a \(bJ+O(1)\), los puntos a distancia \(\eta\le1\) dan diferencias
\(O(\eta+2^{-aJ})\). Además \(V(s+L)=V(s)+o(1)\) allí, incluidos
los efectos del redondeo. La misma estimación vale al ensanchar cada
extremo por cualquier constante fija. Se deduce
\[
 D_J(g)=\frac1J\int_{aJ}^{bJ}V(s)\,ds+o(1).
\]
En detalle, agrupar los índices \(l\) en bloques de largo entero
\(H\) fijo. En cada bloque, reducir \(l+\log_2 u\) y la variable de
integración al primer período de largo \(L\) desde el comienzo del
bloque. El coste es \(o_H(1)\) en la media, pues se hacen a lo sumo
\(O_u(H+1)\) traslados. Las fases de \(H\) enteros consecutivos
módulo \(L\) tienen discrepancia que tiende a cero, uniformemente
en el inicio, por irracionalidad de \(1/L\). Esto se ve sumando
la progresión geométrica para cada frecuencia entera no nula.
Para la uniformidad en \(V\), aproximar por constantes en una malla
fija del período usando el módulo anterior y luego afinar la malla.
La integral del bloque difiere de \(H\) veces la media periódica
en \(O(L)\). Primero hacer tender \(J\) a infinito y luego \(H\).
El último bloque cuesta \(O(H/J)\).

Para un intervalo \(I=[A,B)\), \(A>0\), y un peso \(w\), escribir
\[
 H_J(I,w,f)=\frac1{J\ln2}
       \sum_{2^{AJ}\le x<2^{BJ}}\frac{w(x)f(x)}x .
\]
Cambiar \(\lfloor2^s\rfloor\) por el corte real y el denominador
por \(2^s\) cuesta \(o(1)\). Integrar la contribución de cada
entero da
\[
                D_J(g)=H_J([a,b),1,g\circ T^J)+o(1).              \tag{4}
\]
La cola por encima del extremo derecho que falta al integrar
\(2^{-s}\) cuesta \(O(1/J)\) tras sumar, igual que el aporte de
los enteros por debajo del extremo izquierdo.

## 2. El peso ternario

Sea \(\lambda\) la probabilidad de Haar en \(\mathbb Z_3\). En ese
espacio elegir con probabilidad \(1/2\) cada una de las dos aplicaciones
\(z\mapsto z/2,\ z\mapsto(3z+1)/2\). Denotar por \(P\) su operador
sobre medidas. Los bits son independientes aquí sólo para construir
esta medida auxiliar.

Sean \(a_i\) independientes con \(\Pr(a_i=k)=2^{-k}\), \(k\ge1\),
y \(s_i=a_1+\cdots+a_i\). La ley \(\nu\) de
\(\sum_{i\ge1}3^{i-1}2^{-s_i}\) satisface \(P\nu=\nu\).
En efecto los \(s_i\) indican la posición de cada uno en la serie
de bits justos. Separar el primer bit da las dos aplicaciones.
Para \(l\ge1\) sea
\[
 h_l(z)=3^l\nu(z+3^l\mathbb Z_3).
\]
Se usa la [proposición 1.14 de Tao, ecuaciones (1.26) y (1.27)](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/almost-all-orbits-of-the-collatz-map-attain-almost-bounded-values/1008CC2DF91AF87F66D190C5E01C907F).
Los primeros \(l\) términos ya dan la reducción módulo \(3^l\).
La oscilación de esa proposición es exactamente
\(\|h_l-h_s\|_{L^1(\lambda)}\) para \(1\le s\le l\).
Tiende a cero uniformemente en \(l\ge s\) al crecer \(s\). Por
completitud en \(L^1\), \(\nu\) tiene densidad \(h\) y \(h_s\to h\)
en \(L^1\). La identificación se comprueba en cada cilindro fijo.
No se evalúa \(h\) en un entero particular.

Usaremos dos hechos para bandas con \(0<c\le A<B\le C\) fijos como
límites exteriores. Si \(w\) es periódico no negativo con período
\(R\) y media \(\bar w\), por suma parcial
\[
 H_J(I,w,1)=(B-A)\bar w+
   O\!\left(\frac{(1+R)\bar w}{J\,2^{AJ}}\right).                 \tag{5}
\]
La suma acumulada del error respecto de la media está acotada por
\(2R\bar w\). Para cualquier peso con signo se puede aplicar (5)
al valor absoluto.

Además, para \(3^s=o(2^{cJ})\) con \(s\to\infty\),
\[
 H_J(I,h_s,g\circ T^K)=H_J(I,1,g\circ T^K)+o(1)                   \tag{6}
\]
uniformemente si \(K\to\infty\). Sustituir primero \(h_s\) por
\(h_l\) con \(l\) fijo menor. El coste se controla por (5) y
\(\|h_s-h_l\|_1\). Para \(l\) fijo todas las clases módulo \(3^l\)
dan la misma media de \(g\circ T^K\) salvo \(o(1)\), por el primer
uso de (3). En las sumas hasta \(X\ge2^{cJ}\) el error sin normalizar
es \(o(X)\) uniformemente, también si hay una fila incompleta.
La suma parcial con \(1/x\) conserva un error \(o(1)\) en (6).
Hacer crecer \(l\) al final. Para un indicador fijo con la misma
densidad \(p\) en todas las progresiones se razona igual, obteniendo
\(H_J(I,h_s,\mathbf1_E)=(B-A)p+o(1)\).

## 3. Transporte corto sobre los enteros

Sean \(s=\lfloor cJ/100\rfloor\), \(0\le d\le cJ/16\). Tomar
dos bandas \(I\) e \(I'=I+\sigma d/J\) dentro de \([c,C]\).
Para cualquier \(f:\mathbb N\to[-1,1]\),
\[
 H_J(I',h_s,f\circ T^d)=H_J(I,h_s,f)+o(1) .                       \tag{7}
\]
El error es uniforme en las bandas, \(d\) y \(f\), con \(c,C\) fijos.

Una palabra \(\omega\) de \(d\) bits con \(v\) unos actúa por la
aplicación afín \(y=Gx+B_\omega\),
\(G=3^v/2^d,\ 0\le B_\omega\le(3/2)^d-1\). En los enteros el
itinerario se impone por una sola clase módulo \(2^d\). Para verlo,
dos representantes que difieren en \(2^i\) tienen el mismo prefijo
de \(i\) letras y difieren en un impar en su imagen de fecha \(i\).
Se obtiene la biyección bit a bit, o bien se aplica
[Reinicios.alzar](../zorro20261213/Reinicios.lean).
La palabra inversa desde \(y\) es legal si
\(2^dy-2^dB_\omega\equiv0\bmod 3^v\). En ese caso \(x=(y-B_\omega)/G\)
es entero, y satisface la clase módulo \(2^d\) de la palabra, pues
\(3^v\) es impar. Para \(y\) en la banda baja, \(y>B_\omega\).

La densidad ternaria de \(P^d(h_s\lambda)\) es la función periódica
\[
 R_{s,d}(y)=\sum_{\omega\ \mathrm{legal\ desde}\ y}
       G\, h_s((y-B_\omega)/G).
\]
En la rama el peso \(2^{-d}\) se multiplica por \(3^v\) al restringir
a una clase de masa \(3^{-v}\). Cada sumando tiene media \(2^{-d}\)
y el período común divide \(3^{s+d}\). Por contracción de la variación
total y la invariancia de \(\nu\),
\[
 \|R_{s,d}-h_s\|_1\le 2\|h_s-h\|_1=o(1).
\]
Aquí \(3^{s+d}\ll 2^{cJ}\) con cociente exponencialmente pequeño.
Por (5) se puede usar \(R_{s,d}\) en el lado derecho de (7).

Retirar de ambos lados las palabras con \(|v-d/2|>J^{2/3}\).
Su fracción es \(O_C(J^{-1/3})\) por la varianza binomial \(d/4\).
En el lado de \(R_{s,d}\) se usa la media de cada sumando y (5)
para su suma. En el de \(x\) la media de \(h_s\) en cada palabra
es 1 por el teorema chino de los restos. El período conjunto
\(2^d3^s\) también es despreciable en (5). Así se descartan
las palabras atípicas sin ninguna hipótesis de independencia a
lo largo de una órbita entera.

En el resto, \(\log_2 G=-\sigma d+O(J^{2/3})\).
En cualquiera de las dos bandas, o en su imagen correspondiente,
\(B_\omega/y\) es exponencialmente pequeño. Desde \(x\) basta usar
\(y\ge x/2^d\) y \(B_\omega\le(3/2)^d\). Así \(1/x=G/y\) salvo
un error relativo exponencialmente pequeño. Los cortes de bandas
concuerdan salvo franjas de espesor \(O(J^{-1/3})\) en la variable
\(\log_2 y/J\). Las franjas cuestan \(o(1)\) por (5) para el peso
total \(R_{s,d}\) en bandas ligeramente ensanchadas. Cada par
\((y,\omega)\) legal aporta exactamente un \(x\) y cada \(x\)
tiene un solo itinerario. Esto prueba (7).

## 4. Promediar el desfase sin elegir una fecha por entero

Fijar \(\delta>0\) pequeño, con \(2\delta<a\) y
\(20\delta<1-b/\sigma\). Trabajar con \(c=\delta,\ C=b+3\delta\).
Para cada \(q\in Q_J\) se divide \(q\) en a lo sumo
\(1+\lceil32/\delta\rceil\) trozos de longitud \(\le\delta J/16\)
cuando \(J\) es grande. Aplicar (7) sucesivamente, siempre con el
mismo \(s=\lfloor\delta J/100\rfloor\), da
\[
 H_J([\delta,2\delta)+\sigma q/J,h_s,g\circ T^J)
 =
 H_J([\delta,2\delta),h_s,g\circ T^{J-q})+o_\delta(1).
\]
El número de trozos es acotado con \(\delta\) fijo y los errores
son uniformes en \(q\).

Sumar sobre \(Q_J\) y multiplicar por \(\sigma/(\delta J)\).
Cada punto interior de \([a,b)\) a distancia \(>2\delta\) de los
bordes se cuenta \(\delta J/\sigma+O(1)\) veces a la izquierda.
Los otros puntos contribuyen \(O(\delta)+o_\delta(1)\) al error
por (5). Usando (4) y (6) se llega a
\[
 D_J(g)=
 \frac{\sigma}{\delta J}\, H_J\left([\delta,2\delta),h_s,
        y\mapsto\sum_{q\in Q_J}g(T^{J-q}y)\right)
       +O(\delta)+o_\delta(1).                                    \tag{8}
\]

El [lector](../zorro20261213/cruce20261218/lean/Relojes.lean) usado
en [FechaComun.lectura_rapida](lean/FechaComun.lean) acierta con
densidad 1 en cada progresión fija. En tal \(y\), con mínimo \(m(y)\),
hay una reunión en los relojes clásicos a índices como máximo
\(7{,}229(\log_2 y+1)+1\) para \(y\) y
\(\lfloor\log_2\lfloor\log_2 y\rfloor\rfloor\) para \(m(y)\)
en esta banda grande. Si en el reloj clásico la reunión está en un
paso omitido por \(T\), el sitio común es par y basta una división más.
Por tanto \(T^i y=T^l m(y)\) con \(i,l\le20\delta J\) para \(J\) grande.
Para todos los \(q\) considerados \(J-q\ge i\), luego
\(T^{J-q}y=T^{J-q+l-i}m(y)\).

Como \(Q_J\) es un intervalo de enteros, desplazar la suma entera
por \(l-i\) altera a lo sumo \(2|l-i|\) sumandos de tamaño \(\le1\).
El coste en (8) es \(O(\delta)\). El conjunto donde el lector falla
tiene masa \(o_\delta(1)\) por la observación tras (6). El resultado
no necesita que el mínimo pertenezca a la órbita hacia delante de \(y\).

Para cada \(m\) fijo, la banda inferior atribuye a su clase masa
\(\delta p_m+o_\delta(1)\) por esa misma observación. La masa total
de la banda es \(\delta+o_\delta(1)\). Como
\(\sum p_m=1\) por [SerieClases.serie](../zorro20261213/cruce20261218/lean/SerieClases.lean),
la aproximación es válida en norma de suma absoluta sobre todas las
clases. Basta tomar primero una lista finita de masa \(>1-\varepsilon\)
y acotar el resto por diferencia con la masa total. En (8) los sumandos
por clase divididos por \(J\) están acotados uniformemente. Se obtiene
(1) con error \(O(\delta)+o_\delta(1)\), con constante del primer término
independiente de \(\delta\). Hacer \(J\to\infty\) antes de
\(\delta\downarrow0\).

## 5. Otra comprobación de la sustitución de peso

La ley de las palabras también permite entender por qué al transportar
una banda desde peso 1 se obtiene el peso ternario. Para cualquier
probabilidad \(\eta\) en \(\mathbb Z_3\) y dos enteros \(a,b\ge0\),
las imágenes por \(P^k\) de sus traslaciones por \(a,b\) se acercan
en variación total. Elegir \(r\) uniforme módulo \(2^k\), independiente
de \(z\) de ley \(\eta\). Las dos palabras de \(a+r,b+r\) son justas
por separado. La [igualdad de numeradores](lean/TraslacionTernaria.lean)
para todo \(z\) entero se extiende a \(\mathbb Z_3\) por continuidad
y permite acoplar las dos imágenes con probabilidad de fallo \(o(1)\)
a lo largo de los cuadrados. Para los demás \(k\) usar contracción
desde el último cuadrado. Cada \(h_l\lambda\) es mezcla de traslaciones
de la probabilidad uniforme en \(3^l\mathbb Z_3\). También lo es
\(\lambda\). Para \(l\) fijo, sus dos imágenes por \(P^k\) se acercan.
Después dejar crecer \(l\) y usar \(P\nu=\nu\) y \(h_l\to h\) en
\(L^1\). Por tanto \(P^k\lambda\to\nu\) en variación total.
No se afirma regularidad puntual de una densidad en el destino entero.


## 6. Control numérico independiente

En [leyTernaria.py](control/leyTernaria.py) se calculan las
probabilidades por resto \(p_s(y)\) resolviendo exactamente
\(2p_s(y)=p_s(2y)+\mathbf1_{y\equiv2\bmod3}\,p_{s-1}((2y-1)/3)\)
por una vuelta de las unidades módulo \(3^s\). Aquí \(p_s(y)\)
designa la masa de una clase ternaria, distinta de la masa de un
mínimo de reunión. La segunda vía parte de los cilindros iguales
a precisión \(s\), avanza \(d\) pasos en el grupo finito y compara
con la lista inversa por palabras a precisión \(s+d\). Se comprueban
la legalidad en enteros y la contracción en \(L^1\), incluida la
entrada uniforme \(s=0\). Las [24 comparaciones](evidencia/67.csv)
guardan las normas multiplicadas por \(10^9\) y redondeadas hacia
abajo. Estos cálculos no sustituyen el paso al límite. Se repiten con
`bash control/comprobarFechas.sh fechas`.
