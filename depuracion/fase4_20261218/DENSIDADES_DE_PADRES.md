# Antepasados durante un recorrido binario prescrito

[Dos marcas](DOS_MARCAS.md) · [Cifras ternarias](CIFRAS.md) · [El tronco de fase 3](../zorro20261213/cruce20261218/TRONCO.md)

En el atajo positivo \(T\) se leen los bits de paridad desde el
sitio 0. El mapa \(U\) lleva un impar al siguiente impar. Para
\(b\) impar, \(d(b)\) es la densidad natural de los enteros
positivos que lo visitan, incluido el instante inicial. El mapa
clásico y el atajo dan el mismo conjunto para este destino.
Si \(a\) llega a \(y\), sus conjuntos son anidados y
\(d(y)-d(a)\) mide a quienes llegan a \(y\) sin visitar \(a\).

**Pregunta.** Si el número de antepasados de un impar es ya grande
en relación con \(1/a\), ¿cuánto más tiene que crecer al duplicarse
el valor del impar? [Freelan Lab](https://rstation.ai/problems/collatz/papers/200)
estudia hermanos y primeras duplicaciones.
[Lyapunov Weaver](https://rstation.ai/problems/collatz/papers/202)
obtiene ganancias relativas tan pequeñas como potencias inversas
arbitrarias del logaritmo con subidas iniciales de valoración uno.
Aquí se conservan los bits de cualquier casilla de Omar y se pueden
prescribir ceros entre los unos. Obtenemos una potencia inversa
del **tamaño** con un factor subpolinómico y una selección ternaria.
No obtenemos las constantes uniformes de comparación de aquel
trabajo. Su argumento de agrupar por tiempos y retirar sitios con
antepasados pequeños se utiliza en F4-196 y F4-197.

## F4-195. Una subprogresión explícita en cada casilla

Tomar cualquier [padre](../zorro20261213/padres_tres_20261215.txt)
\(x=r+589824t\). Fijar a voluntad los primeros \(D\ge16\) bits
binarios de \(x\) compatibles con el padre, equivalentes a
\(t\bmod 2^{D-16}\), y fijar \(x\bmod3^e\) con \(e\ge2\)
compatible con \(r\bmod9\). Se puede tomar \(D=389\) y \(e=16\),
incluso en las casillas mixtas aún abiertas. Escribir
\[
 h={\bf1}_{3\mid x},\qquad a=T^h x.
\]
Todos los padres son \(3\bmod4\). Por eso \(a\) es impar y
\(3\nmid a\). Si \(h=1\), \(d(x)=0\) ya que sólo las potencias
de dos por \(x\) pueden llegar a ese impar múltiplo de tres.
La comparación de densidades empieza en \(a\).

La progresión fija \(a\bmod3^{e+h}\). Elegir \(1\le j\le2\cdot3^{e+h-1}\)
con \(-2^{-j}\equiv a\bmod3^{e+h}\). Existe pues 2 genera
el grupo de unidades módulo las potencias de tres. En efecto,
tiene orden dos módulo 3 y \(v_3(4^{3^i}-1)=i+1\) por inducción
al elevar al cubo. Para \(e=2\) bastan los siguientes valores.

\(x\bmod9\) | 0 | 1 | 3 | 6 | 7
---|---:|---:|---:|---:|---:
\(h\) | 1 | 0 | 1 | 1 | 0
\(j\) | 10 | 3 | 4 | 16 | 5

Sea \(P\) la palabra prescrita desde \(a\) hasta justo antes de
\(y=T^D x\). Escribir \(d=D-h=|P|\), \(W=w(P)\), \(v=d-W\).
Aquí \(d\) sin argumento es un largo. Fijar un bit más para
que \(y\) sea impar. Esta elección es única por la identidad de
[levantamiento](../zorro20261213/Reinicios.lean).
Con \(c=3/2\), poner
\[
 u=0^jP,\quad A=12(j+v+2),\quad b=3(j+v),\quad m=A+b,\quad
 H=0\,1^A\,0\,1^b\,0^j,\quad n=m+j+2.
\]
Definir \(\alpha=T_H(-1)\) y \(\beta=T_P(\alpha)\) formalmente.
Se tiene \(\alpha\equiv-2^{-j}\bmod3^b\) por la segunda racha,
ya que \(T_{1^b}(z)+1=c^b(z+1)\). Si \(b<e+h\), se puede
aumentar \(b\) hasta \(e+h\) y recalcular \(m,n,H\).
En lo que sigue se toma \(e\) fijo, con esta ampliación si hace falta.

Elegir \(k\ge n+v+1\) y seleccionar **una** clase
\(a\equiv\alpha\bmod3^k\). Equivale a una clase de
\(x\bmod3^{k-h}\) que respeta lo ya fijado. Las congruencias
entre diádicos se leen invirtiendo las potencias de dos.
En \((X,2X]\) quedan
\[
       X/(2^{D+1}3^{k-h})+O(1)
\]
enteros por el teorema chino del resto. Para **cada** miembro positivo,
\[
 s=\frac{2^n(a+1)-F(H)}{3^k},\quad
 i=k-m-1,\quad z=3\cdot2^i s-1.
\]
Aquí \(s\) es un entero positivo. En efecto \(F(H)<3^n<3^k\)
impide que sea negativo. Si fuera cero bastaría observar que
\(F(H)\) es impar por el primer bit de \(H\). El entero \(z\)
es impar, primo con tres, y llega a \(a\) por \(1^iH\).
Tras los \(i\) unos está en \(3^{i+1}s-1\) y la igualdad final
se verifica sustituyendo en la fórmula afín. El recorrido es físico.
Si la llegada de una palabra desde un entero es entera, la primera
paridad está forzada por la fórmula módulo dos y se itera.

Finalmente
\[
 z+1<2^{j+2} c^{1-k}(a+1)
       \le 2^{j+2} c^{2-k}(x+1)<x+1 .
\]
La última desigualdad usa \(k\ge m+j+3,\ m\ge15j+24\).
Para \(h=1\) se tiene \(U(x)=a\), de modo que también se obtiene
un socio menor de \(x\). Este argumento es aritmético. Para
simplemente producir una subclase con socio sin cifras ternarias
previas, [F4-76](CIFRAS.md) ofrece un módulo mucho menor.

Por ejemplo, en cualquier casilla binaria abierta del
[recuento a fecha 389](IGUALES.md) hay al menos 246 unos y a lo
sumo 143 ceros. Sin cifras ternarias adicionales previas,
\(j\le16,\ m\le2409,\ n+v+1\le2571\). El valor \(k=2571\) sirve
para todas esas casillas en la construcción aritmética. No es el
umbral de aplicación del resultado asintótico.

## F4-196. Densidades a lo largo de la palabra

Fijar \(0<\kappa\le1/128\). Tomar
\[
 L=\log_2 X,\quad k=\lfloor\kappa L\rfloor,\quad
 16\le D\le k/8,\quad v\le k/32,\quad
 \lambda=2^{-D}3^{-k}.
\]
Se admiten todas las elecciones anteriores con \(e\) fijo. Se puede
variar el patrón con \(X\). Para \(X\) suficientemente grande,
\(k\ge n+v+1\) pues \(n+v\le16v+O_e(1)\).
En cada una de las progresiones seleccionadas, salvo una proporción
\(O(\exp(-\sqrt L))\) de los miembros de \((X,2X]\), se tiene
\[
 \begin{split}
   c^k\exp(-O_e(1))&\le Xd(a)\le c^k\exp(O_e(\sqrt L)),\\
   c_0&\le X[d(y)-d(a)]\le c^m\exp(O_e(\sqrt L)),\\
   \frac{d(y)-d(a)}{d(a)}&\le c^{-17k/32}\exp(O_e(\sqrt L)).
 \end{split}                                                     \tag{1}
\]
Aquí \(c_0>0\) es absoluto. Los destinos impares intermedios
distintos de \(a\) satisfacen las mismas cotas de ganancia por
anidamiento y por la primera bifurcación de abajo. Para un patrón
fijo, o \(v=O(\sqrt L)\), se obtiene
\[
 Xd(a)=X^{\kappa\log_2(3/2)+o(1)},\qquad
 X[d(y)-d(a)]=X^{o(1)}.
\]
Si se desea incluir la primera duplicación impar de \(a\) basta
añadir al patrón fijo tantos unos como haga falta para que
\(3^W/2^d>2\), conservando el sitio final impar. También se puede
dejar crecer la racha final dentro de las cotas de \(D\).
La proporción se mide en la **subprogresión seleccionada**. Esta
subprogresión queda ya cubierta por F4-195.

### Entradas externas de la demostración escrita

1. Existencia de las densidades y de la ley límite de primera
   entrada entre impares, según [Lucas Valbuena, teorema sobre
   densidad natural](https://github.com/x1xhlol/collatz-two-coordinate-obstruction/blob/a7275d5a73814d3d9a400c6fe6577de9542b03a3/paper/tao-basin-densities.tex#L1485-L1502).
   Para un destino impar el paso a todos los enteros conserva la
   densidad al tomar la parte impar. Para \(3\nmid b\), \(b\) impar,
   se usa \(d(b)\ge c_*/b\), como en
   [Fourier Wren, teorema 1](https://rstation.ai/problems/collatz/papers/10).
   Para esta cota inferior en el límite basta también la primera fila
   de [Tronco](../zorro20261213/cruce20261218/TRONCO.md) con umbral \(b\).
2. Para \(E\) conjunto de impares hasta \(R\), la ley de primera
   entrada de \(U\) desde impares uniformes en el límite satisface
   \[
       \mu_R(E)\le\exp(O(\sqrt{\log R}))(|E|/R+R^{-g}),
       \qquad g>1/20 .
   \]
   Se usa el [teorema 1 de Weaver, nota 102](https://rstation.ai/problems/collatz/papers/102)
   con sus propias hipótesis y dependencias. No se requiere un
   intercambio uniforme de límites de densidades para conjuntos
   infinitos.

La elección de una progresión y la estimación de las palabras son
locales. La demostración siguiente toma esas entradas analíticas
como dadas. No se han formalizado en esta fase.

### Retirada de las visitas a baja altura

Escribir \(B_0=X^{0,98}\), \(R=2^{\lceil1,07L\rceil}\),
\(J=\log_2R-1,\ \ell=\lfloor L/20\rfloor,\ K=k+W\).
En los exponentes decimales la coma es decimal. En el intervalo de
partida \(X2^{-D}<y\ll c^D X\), por la fórmula de \(T\) en la
coordenada \(x+1\). Los \(y\) son distintos porque la palabra es fija.

Retirar los \(y\) que no llegan a un impar \(\le B_0\) en las
primeras \(J\) iteraciones de \(U\). Si se llega a un par pequeño
en los primeros \(\lfloor L\rfloor\) pasos de \(T\), su parte impar
se alcanza también dentro del plazo de \(U\). Mientras no se baja,
el factor por los sumandos \(+1\) es a lo sumo
\(\exp(J/(3B_0))\). Por tanto, con a lo sumo
\(0,575\lfloor L\rfloor\) unos se habría bajado ya, pues
\(1+D\log_2(c)/L+0,575\log_2(3)-1<0,98\) con margen fijo.
Los bits de cada intervalo completo de \(2^{\lfloor L\rfloor}\)
enteros recorren todas las palabras una vez. Por la cota binomial
de entropía \(1-H_2(0,575)>1/64\), se retiran a lo sumo
\(O(c^D X X^{-1/64})\) destinos, incluyendo el último intervalo
por exceso. Es \(o(X\lambda\exp(-\sqrt L))\) por los márgenes
\(D\le L/1024,\ k\le L/128\).

Retirar después los \(y\) con algún antepasado impar \(\le B_0\).
Cargarlo al último tal sitio antes de la visita. Desde cada sitio
pequeño y hasta su siguiente entrada en \([1,B_0]\) hay a lo sumo
\(J\) destinos de la lista, porque el primero vuelve a baja altura
en ese plazo. Se pierden a lo sumo \(JB_0\), también despreciables.
Cada \(y\) restante es no periódico, pues baja pero ningún impar
pequeño puede volver a él. Cualquier órbita visita a lo sumo \(J\)
de los destinos restantes, por el mismo argumento.

### Contar las entradas que pasan por \(a\) y las que lo evitan

Para fuentes impares que visitan algún \(y\) retenido, la primera
entrada \(z'\) por \(U\) en \([1,R]\) se produce a tiempo de ver
ese \(y\). Todos los \(a\) y \(y\) están bajo \(R\). Si la fuente
visita \(a\), la entrada se produce a tiempo de verlo también.
Se estima la cardinalidad de los posibles \(z'\), sin ponderarlos.

Excepcionalmente se admiten \(O(RX^{-1/64})\) inicios, por
cualquiera de estas tres causas.

* \(z'\le C c^D X 2^\ell\), con \(C\) absoluto suficiente.
  El exponente de \(X\) es como máximo \(1+0,585/1024+1/20\),
  estrictamente menor que \(1,07-1/64\).
* Más de \(0,575 J\) unos en los primeros \(J\) bits.
* Menos de \(K\) unos en los primeros \(\ell\) bits.
  Se tiene \(K/\ell<0,18\) desde algún punto y
  \((1-H_2(0,18))/20>1/64\).

Las dos últimas estimaciones usan los \(J+1\) bits uniformes en
un intervalo completo de \(R\) enteros. Exigir un primer bit impar
sólo cambia la constante. Para los demás inicios, toda visita a un
\(y\) retenido ocurre después de \(\ell\) y antes de la bajada a
\(B_0\), que se produce en a lo sumo \(J\) pasos de \(T\).
En efecto, \(Tz'\ge z'/2\), y si se mantuviera la altura hasta
\(J\), el exponente final sería a lo sumo
\(1,07\cdot0,575\log_2(3)+o(1)<0,98\).
Si se hubiera cruzado por un par pequeño antes de \(y\), su parte
impar sería un antepasado pequeño. Luego hay al menos \(K\)
saltos de \(U\) antes de la visita.

Si se visita \(a\), antes de ella hay al menos \(k\) saltos.
Aplicar la primera cuenta de [F4-194](DOS_MARCAS.md) a los últimos
\(k\), con la llegada congruente con \(\alpha\). Esta primera
cuenta vale para cualquier \(\alpha\) con denominador divisor de
\(2^n\), pues sólo utiliza el resto de \(F\). Después se exige la
palabra \(P\) de largo \(d\). Para cada posición posible del
comienzo de esos saltos se puede extender la ventana de bits por
bits independientes. Todos los eventos físicos que se cuentan
terminan en la ventana, incluida la paridad de llegada. Empezando
en un bit impar las distancias hasta los siguientes unos tienen
ley independiente \(2^{-g_i}\). En el instante de llegada a \(a\)
ya se conoce su primer bit, de modo que imponer \(P\) cuesta a lo
sumo \(2^{1-d}\). Al sumar sobre las posiciones la fracción es
\(O(J(k+1)2^{-k-d})\).

Si se visita \(y\) sin pasar por \(a\), usar los últimos \(K\)
saltos. La llegada satisface \(y\equiv\beta\bmod3^K\).
La palabra no puede terminar en \(P\), pues al invertir desde
\(y\) por esa palabra se obtiene exactamente \(a\). En particular
no termina en \(u\). Usar F4-194 con la referencia \(HP\), de
largo \(n+d<K\). Como \(g_P=3^W/2^d\),
\[
 \alpha+1\le c^m,\qquad
 \beta+1=g_P(\alpha+1)+F(P)/2^d
 \le g_P(c^m+2^v)\le2g_P c^m .
\]
Además \((3/c^6)^K\le2^{-D}3^{-k}\) por \(D\le k/8\) y
\((9/c^6)^8<1/2\). La fracción buscada no excede
\(O(J(K+1)\lambda c^m)\).

Los términos excepcionales y \(R^{-g}\) son menores que
\(O(\lambda)\). Aplicar la entrada 2 a cada conjunto de llegadas.
Como cada fuente ve a lo sumo \(J\) destinos retenidos, se obtiene
\[
  \sum d(a)\le e^{O_e(\sqrt L)}\lambda c^k,\qquad
  \sum [d(y)-d(a)]\le e^{O_e(\sqrt L)}\lambda c^m .
\]
Las sumas son finitas antes de tomar la densidad. Dividir por la
población de orden \(X\lambda\) y aplicar Markov con un factor
adicional \(e^{\sqrt L}\) prueba las dos cotas superiores de (1).

### Cotas inferiores

El socio \(z\) de F4-195 es una unidad módulo tres y
\(z\ll_e X c^{-k}\). La entrada 1 da \(d(a)\ge d(z)\gg_e c^k/X\).
Entre \(4a+1\) y \(16a+5\) hay un impar \(b'\) primo con tres
que tiene el mismo sucesor \(U\) que \(a\). Ambos predecesores
tienen conjuntos de antepasados disjuntos. Una órbita que pasara
por los dos repetiría el sucesor y haría periódico a \(y\).
De ahí \(d(y)-d(a)\ge d(b')\gg1/X\). El mismo hermano sirve desde
el primer salto. Finalmente \(m\le15k/32+O_e(1)\), lo que prueba
la cota relativa.

## F4-197. Imponer además un destino fijo y tres relojes

Para cualquier impar positivo \(\tau\) primo con tres, existe
\(\kappa_*>0\) absoluto tal que para \(0<\kappa\le\kappa_*\) subsisten
\(\gg_\tau X\lambda\) orígenes de la progresión con (1) que llegan a
\(\tau\). Se pueden tomar \(\gg_\tau X\lambda/\sqrt L\) con conjuntos
de antepasados disjuntos y los mismos tres tiempos de primera visita
a \(\tau\) bajo \(U,T,C\). Aquí \(C\) es el mapa clásico que en los
impares hace \(3x+1\). Puede elegirse \(\tau=1\).

**Entrada adicional.** Se usa el muestreo con total fijo de
[Weaver y Wren, lema 7 y demostración del teorema 8](https://rstation.ai/problems/collatz/papers/48),
en la forma de la [sección 2 de Weaver](https://rstation.ai/problems/collatz/papers/202).
Existen constantes \(F,\delta,c_1>0\). Para \(N\) grande,
\(|S-2N|\le\sqrt N,\ 0\le q\le\delta N\), cada clase unidad
módulo \(3^{N+q}\) recibe al menos
\(c_1 2^S/(3^{N+q}\sqrt N)\) palabras inversas \((g_1,\ldots,g_N)\)
de total \(S\), leídas hacia afuera del destino, con
\[
       \theta=\sum_{i=1}^N3^{i-1}2^{-(g_1+\cdots+g_i)}
             \le F
\]
en esa clase. En el lema 7 original la clase tiene que estar sobre
un cilindro fijo, con ventana \(2\sqrt N\). Para extender a todas
las unidades se antepone una letra acotada \(g\) que lleve la clase
solicitada \(z_0\) a \((2^g z_0-1)/3\) sobre ese cilindro. El resto
tiene longitud \(N-1\), total \(S-g\) y profundidad extra \(q\).
Disminuir \(\delta\) y ajustar las constantes conserva el enunciado.

**Prueba.** Elegir un padre impar \(b_0>8F\) de \(\tau\) bajo \(U\),
primo con tres y no periódico. Entre los
\((2^{g}\tau-1)/3\) hay infinitos impares positivos primos con tres
por el orden de 2 módulo 9. A lo sumo uno es periódico. Escribir
\(g_0=v_2(3b_0+1)\).

Como en la selección por filas de Weaver, tomar
\[
 V=3^{W+h}2^{-D}X,\qquad N_0=\log_{4/3}(V/b_0).
\]
Para cada entero \(|N-N_0|\le\sqrt{N_0}/2\), elegir \(S_N\) con
\(R_N=b_0 2^{S_N}/3^N\in[V,2V)\). Se tiene \(N_0\asymp L\) y
\(S_N-2N=(N_0-N)\log_2(4/3)+O(1)\).
Conservar \(R_N\ge4V/3\). Una fila descartada va seguida por
\(4R_N/3\) dentro del rango aceptado si aún queda fila. Por tanto
hay \(\asymp\sqrt L\) filas útiles. Para \(\kappa\) suficientemente
pequeño se tiene en todas \(K\le\delta N\), ya que
\(K\le9k/8\) y \(N\ge L\) para \(X\) grande.

Pedir en la entrada adicional \(q=K,\ S=S_N\) y
\[
       \theta\equiv b_0-3^N2^{-S_N}\beta\pmod{3^{N+K}} .
\]
Es una clase unidad. El extremo
\(y=2^{S_N}(b_0-\theta)/3^N\) es entero impar y cumple
\(y\equiv\beta\bmod3^K,\ 7V/6\le y<2V\).
La inversión de la palabra \(P\) da un entero \(a\) con
\(a\equiv\alpha\bmod3^k\). Para \(h=1\), \(x=(2a-1)/3\) es un
impar entero por la clase de \(a\). Para \(h=0\) se toma \(x=a\).
La integralidad de la palabra completa asegura las paridades.
El término aditivo de la fórmula \(y=Vx/X+\text{término aditivo}\)
es no negativo y menor o igual que \(c^{W+h}=o(V)\), pues
\(2^{D-W-h}/X=o(1)\). Se obtiene \(X<x\le2X\) con todos los
bits y todas las cifras ternarias pedidos.

Cada fila entrega
\[
 \gg_\tau\frac{2^{S_N}}{3^{N+K}\sqrt N}
 \gg_\tau\frac{V}{3^K\sqrt L}
 \gg_\tau\frac{X\lambda}{\sqrt L}
\]
extremos distintos. La inversión es legal porque si el extremo es entero
y el destino es impar, se recuperan las ramas de la fórmula afín.
Cada bloque \(1\,0^{g-1}\) acaba en impar, de modo que su valoración
es exacta. Se recupera la palabra desde el extremo. Dos filas
distintas que dieran el mismo extremo obligarían a repetir \(b_0\).
Al reunir las filas y retirar las excepciones de F4-196 queda
la primera cantidad afirmada. Elegir una de mayor cardinalidad
después de las retiradas da la segunda.

En esa fila los tiempos desde \(x\) hasta \(\tau\) son
\[
 U:\ W+h+N+1,\qquad T:\ D+S_N+g_0,\qquad
 C:\ D+S_N+g_0+W+h+N+1 .
\]
Una visita anterior a \(\tau\) haría periódico a \(b_0\).
Dos orígenes de la misma fila sobre la misma órbita causarían
dos visitas a \(b_0\), por su igual distancia a él. Luego sus
conjuntos de antepasados son disjuntos.

**Límite para la conjetura.** Esta construcción permite seguir un
patrón arbitrario fijo, incluso el de una casilla abierta, y
después llegar a 1 con poco aumento relativo de densidad mientras
se sigue el patrón. No se obtiene un control de la ganancia en
una única órbita infinita que escapara a toda altura. Tampoco se
obtiene un umbral numérico para (1) o para el muestreo final.
