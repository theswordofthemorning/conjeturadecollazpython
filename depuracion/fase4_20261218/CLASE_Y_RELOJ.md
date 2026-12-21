# Vicuñas y Leonas · La clase y el primer reloj

[Ley del mínimo](../zorro20261213/cruce20261218/LEY.md) ·
[Progresiones variables](../zorro20261213/cruce20261218/PROGRESIONES.md) ·
[Primer reloj](RELOJ_NATURAL.md) · [Otros mapas](CAMBIO_FLECHAS.md)

**En toda progresión fija, conocer la fecha de la primera cita
con un positivo menor no altera en densidad la distribución del
mínimo de la clase.** Vale también en una sola octava al pedir
esperas cada vez mayores, con las precisiones de F4-348. El propio
suceso de ser mínimo tiene densidad cero. Este resultado no decide
si ese suceso es vacío.

Se usa \(T(x)=x/2\) en el par, \(T(x)=(3x+1)/2\) en el impar, en
positivos y también después de 1. Escribir
\[
 H(x)=\min\{j\ge0:\exists\,0<y<x,\ d\ge0,\ T^j x=T^d y\},\qquad
 m(x)=\min\{y>0:\exists j,d\ge0,\ T^j x=T^d y\}.
\]
Todos los índices son enteros. El primer mínimo vacío es infinito.
El segundo siempre existe. El mínimo no se toma sólo entre los sitios
del camino propio. Pasar del mapa clásico al atajo no cambia las
clases a relojes libres, pues desde cualquier sitio omitido se pasa
al siguiente sitio par dividido por dos.

## F4-347. Independencia en densidad

Sea \(\mu\) la ley común de \(m\) en las progresiones. Se usan dos
resultados del [cruce con Banthia](../zorro20261213/cruce20261218/LEY.md).
Su masa es uno y cada mínimo existente tiene masa estrictamente positiva.
Para toda progresión \(P\) de paso positivo, toda propiedad \(U\)
de los mínimos y todo conjunto \(V\subseteq\mathbb N\cup\{\infty\}\),
las densidades relativas satisfacen
\[
   \Pr_P(m\in U,\ H\in V)=\mu(U)\Pr_P(H\in V).               \tag{1}
\]
El mismo producto vale para cualquier marca estable por encima de un
umbral con densidad común, usando su propia densidad.

**Por qué se puede liberar el segundo reloj.** En [F4-284 y
F4-288](RELOJ_NATURAL.md) la prueba \(A_{n,u}\) tiene período
\(2^n3^u\). Para \(k=\lfloor\log_2(2^n3^u)\rfloor\) y
\(x\ge(k+1)2^n3^u\) equivale a que ningún menor llegue a \(T^n x\)
hasta \(k\). Por tanto para \(n,u\) fijos, \(\{H>n\}\) está contenida
en \(A_{n,u}\) salvo finitos enteros. Al aumentar \(u\), por (4)
de F4-288 y la identificación de su límite, la densidad de la
diferencia simétrica es
\[
 O(F(k)),\qquad F(t)=2^{-(1-\beta)t}(1+t)^{-3/2},\quad
             \beta=H_2(\log_3 2)=0{,}949955527\ldots .           \tag{2}
\]
El conjunto \(A_{n,u}\cap P\) es unión finita de progresiones, donde
el producto es exacto en el límite. Pasar a \(u\to\infty\), luego
restar dos umbrales para cada valor finito del reloj y truncar los
valores de \(H\) usando \(\Pr_P(H>n)\to0\). Da (1) sin suponer
igualdad entre visita corta y libre para cada entero.

Más generalmente se puede sustituir el reloj por **un vector finito**
de relojes \(H(a_i x+b_i)\) para coeficientes enteros fijos \(a_i>0\)
y valores positivos desde cierto punto, y añadir filtros periódicos.
La densidad superior de los errores al sustituir cada coordenada
está acotada por la original multiplicada por \(a_i\), además del
factor fijo por condicionar en \(P\). Sumar los errores basta.
No se afirma independencia de las coordenadas entre sí.
La ley empírica conjunta en un conjunto numerable de valores de
\((m,H)\) converge en variación total, pues la ley límite es una
probabilidad y cualquier lista finita se puede tratar término a término.

**Lectura en los padres.** En toda casilla con cola de espera de
orden máximo y para cualquier mínimo verdadero \(b\), la proporción
de los \(x\) con \(n<H(x)<\infty,\ m(x)=b\) es de orden \(F(n)\)
en densidad relativa. En particular se puede pedir que lleguen a 1.
En este enunciado se toma primero el límite de la muestra y después
se hace crecer \(n\). No se presupone \(\mu(\{1\})=1\).

## F4-348. Un plazo que cambia dentro de una octava

Poner \(s=\lfloor\log_2 X\rfloor\) y tomar los enteros de
\(I=[X,2X)\). Sea \(E\) un filtro periódico de período \(B\).
En cada muestra se puede cambiar \(E\), la lista de a lo sumo
\(h\) pruebas \(H(x)>n_i\), y cualquier función booleana de sus
respuestas que se pide además de \(E\). Llamar \(Q\) al suceso
conjunto y \(\rho\) a su densidad natural absoluta con las
elecciones de la muestra **fijadas**. Supongamos
\[
 \rho>0,\qquad
 \log_2(B+1)+\log_2(h+1)+\max_i n_i+\log_2(1/\rho)=o(s).
\]
Con máximo vacío cero,
\[
 \#(Q\cap I)\sim X\rho,\qquad
 \sup_U\left|\Pr_{x\in I}(m(x)\in U\mid Q)-\mu(U)\right|\to0.    \tag{3}
\]
La muestra condicionada es uniforme entre los enteros seleccionados.
Por ejemplo, en toda casilla fija de orden máximo se puede pedir
\(H>n\) para cualquier \(n=o(s)\). En cada uno de los 6800 padres
se puede pedir también **\(H=n\)** cuando \(n\to\infty,\ n=o(s)\)
por [F4-169](ATOMOS.md). El producto no se deduce sólo del hecho
de que \(Q\) tenga una densidad.

**Demostración.** Escribir \(v=\max_i n_i\). Elegir \(u=o(s)\)
suficientemente grande para que \(h F(\lfloor u\log_2 3\rfloor)
=o(\rho)\), por ejemplo \(\lceil 40(\log_2(h+1)+\log_2(1/\rho)
+\sqrt{s})\rceil\). Los aproximantes \(A_{n_i,u}\) definen \(Q'\)
de período divisor de \(B2^v3^u=2^{o(s)}\). Por (2), su diferencia
simétrica con \(Q\) cuesta \(o(\rho)\) en densidad. En la octava
completa ya vale la inclusión \(H>n_i\Rightarrow A_{n_i,u}\)
por tamaño. Para cada diferencia basta restar las cuentas de los
dos sucesos. El error frente a sus densidades, dividido por \(X\),
está acotado por
\[
 O(2^v3^u/X+(1+s)F(s))
\]
por periodicidad y por (1) de F4-288 con filtro universal.
Aun multiplicando por \(h\), queda \(o(\rho)\).

En cada clase de un período de \(Q'\) la distribución de \(m\)
tiende a \(\mu\) uniformemente en el resto, en variación total,
por [progresiones variables](../zorro20261213/cruce20261218/PROGRESIONES.md)
y la ley de masa uno. Se restan dos tramos iniciales de tamaños
comparables a \(X/(B2^v3^u)\), y la longitud de su diferencia es
del mismo orden. La uniformidad para los mínimos individuales
basta escogiendo una lista finita de masa arbitrariamente próxima
a uno. Las mezclas de esas clases heredan la cota uniforme, sin
dividir este segundo error por \(\rho\). El coste de cambiar
\(Q'\) por \(Q\) ya se pagó por separado. Esto prueba (3).

**Una proporción fija de los bits.** Para un mínimo particular \(b\)
se obtiene algo más en cada \(P\) de orden máximo. Existe
\(\eta_b>0\) tal que, si \(n\to\infty,\ n\le\eta_b s\), en la octava
hay \(\gg_{P,b} X F(n)\) enteros en \(P\) con \(m=b,\ H>n\).
Para ello basta pedir para la marca \(m=b\) un error menor que
\(\mu(\{b\})/10\) en el teorema de progresiones variables. Éste
da un exponente **fijo** admisible para el paso y el resto. Tomar
\(u=n+\lceil\sqrt{s}\rceil\), para que (2) sea \(o(F(n))\),
y elegir \(\eta_b\) tan pequeño que el período
\({\rm paso}(P)2^n3^u\) y su resto estén en el rango del teorema
para ambos tramos, y \(2^n3^u/X=o(F(n))\). El otro error también
es \(o(F(n))\). La resta conserva al menos la mitad de la masa.
No se ha calculado ese exponente a partir de la marca.

## F4-349. Una misma sucesión para todas las clases existentes

Tomar \(u\) uniforme en \([1,2)\) y \(x_s=\lfloor 2^s u\rfloor\).
Para casi todo \(u\), **cada mínimo existente aparece infinitas
veces como \(m(x_s)\)**. Lo mismo ocurre con cada pareja
\((m,H)\) de masa positiva en (1), incluyendo la exigencia de
pertenecer a cualquier progresión fija. Las progresiones y las
parejas son numerables.

En efecto, para un conjunto \(E\) de densidad natural \(p>0\), la
integral de \({\bf1}_E(x_s)\) sobre cualquier subintervalo de
\([1,2)\) tiende a \(p\) por su longitud. Basta restar dos cuentas.
Se extiende a cualquier conjunto medible \(D\) por aproximación por
uniones finitas de intervalos, usando el límite uniforme uno para
el integrando. Tomar \(D\) donde no hay visitas tras un índice
fijo. La integral es cero desde ese índice, así que \(D\) es nulo.
Unir sobre los índices. Adicionalmente, si \(\sum_{x\in E}1/x\)
es finita, casi todo \(u\) visita \(E\) sólo finitas veces, pues la
suma de probabilidades se acota por el doble de esa serie.

Agrupar los mínimos por cualquier partición finita. En el grafo
de grupos ocupados poner una flecha de \(i\) a \(j\), \(i\ne j\),
cuando es infinita la suma de \(1/x\) sobre
\(m(x)\in i,\ m(3x+2)\in j\). Este grafo es **fuertemente conexo**.
En \(x_{s+1}=2x_s+e\), un cambio requiere \(e=1\) y
\(T(2x_s+1)=3x_s+2\). Casi todo recorrido deja de usar las flechas
de serie finita y todavía pasa de cada grupo a cada otro. Se pueden
agrupar por la casilla del mínimo a las precisiones de la fase 4
y separar 1. El resultado no obliga a cada arista directa.

**Cuándo puede entrar una tercera clase.** Para \(k=s\) y
\(N=2^{\lfloor\lfloor\log_2 k\rfloor/10000\rfloor}\), casi todo
\(u\) cumple desde cierto punto que **todos** los descendientes
\[
  2^j x_s+r,\qquad 0\le j\le\lfloor N/2\rfloor,\quad 0\le r<2^j
\]
pertenecen en conjunto a lo sumo a dos clases reales. En efecto,
\(T^j(2^j x_s+r)=3^{w_j(r)}x_s+T^j r\) por
[el levantamiento](../zorro20261213/Reinicios.lean) y
\(2^j(T^j r+1)\le3^j(r+1)\) por inducción. Así \(T^j r<3^j\le 2^N\).
La [lista creciente](../zorro20261213/cruce20261218/LISTAS.md)
da a lo sumo dos estados tras \(k\) pasos, salvo una excepción de
suma de recíprocos finita. El intervalo entre tres clases distintas
debe crecer. Se permite alternar muchas veces entre dos.

Todas las inferencias de esta ficha son escritas con las dependencias
indicadas. El argumento de la sucesión no supone independencia de
las distintas fechas ni da frecuencia puntual en todas ellas.
