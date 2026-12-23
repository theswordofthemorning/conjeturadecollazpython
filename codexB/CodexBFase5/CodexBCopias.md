# Un árbol entero que se puede trasladar

[Inicio](README.md) · [La regla L](CodexBRayo.md) · [Densidad de excepciones](CodexBProporcion.md) · [Ley de la vuelta](CodexBLeyClase.md)

Se toma un origen \(x\in\mathcal O=\{n:n\bmod6\in\{1,3\}\}\).
Una flecha de L va de x al nombre que se retira cuando se incorpora
la primera cima par de x. La retirada depende de todos los competidores
que confluyen bajo ese techo. Conocer los bits que recorre x hasta la
cima solo da una parte de la información.

**Resultado demostrado en Lean.** Para todo x admisible salvo un conjunto
de densidad cero hay un módulo mixto \(M=2^{K+1}3^H\) tal que **para
todo** entero \(t\ge0\) y todo \(n\ge0\),
\[
 L^n(x+Mt)=L^n x+a_n t,\qquad
 p(L^n(x+Mt))=p(L^n x)+b_n t ,
\]
con coeficientes enteros positivos. La vuelta es finita y de igual
periodo exacto. Se conserva el orden, con empates, de la lista completa
de nombres y cimas y su residuo módulo seis. Incluso se copia el árbol
ordenado que permite justificar esas flechas.
[`afines`](lean/CodexBVueltasAfines.lean) y
[`comun`](lean/CodexBLeyVuelta.lean).

## El certificado

Para \(P=b+1\) sea \(Z(P)\) el conjunto de orígenes cuya primera salida
por encima de b es P, incluido P con fecha cero. Sus aristas de T antes
de P forman un árbol dirigido a P. Se pide lo siguiente.

1. \(H>0\), \(P>3^{2H}\) y todo camino de entrada en ese árbol tiene
   longitud estrictamente menor que H.
2. \(x\in Z(P)\) llega en i pasos, \(i\le K\).
3. Desde P hasta el paso \(K-i\) la órbita se mantiene a lo sumo en P y
   al final está estrictamente por debajo de todo el árbol.

Esto es [`Modelo`](lean/CodexBProgresionCopia.lean).
La última condición fuerza la pérdida del menor nombre del árbol
al abrir P. Si siguiera encabezando una salida, la continuación por
debajo de todo el árbol daría un origen menor con esa misma salida.
Es un [cierre](lean/CodexBBajada.lean) para x, aunque el nombre que
se pierde en P pueda ser distinto de x. Una vuelta puede tener más
de un certificado.

## Cómo se transporta

Elija \(k\) par y cambie \(P\) por \(P'=P+3^H k\). Para un nodo z que
llega en j pasos y usa w entradas impares ponga
\[
        f(z)=z+2^j3^{H-w}k .
\]
La identidad afín de los primeros j pasos lo lleva a \(P'\).
La dificultad es que la pendiente depende del camino.

* **Orden.** Si \(z\le y\) y ambos llegan a P en \(j,l\le H\) con
  pesos \(w,v\), entonces \(2^j3^v\le2^l3^w\). En caso contrario hay
  una diferencia entera de por lo menos uno. Las cotas
  \(3^w z\le2^jP\le3^w z+3^j\) y \(3^v y\le2^lP\)
  darían \(P\le3^{j+v}\). Por tanto se preservan también las
  comparaciones entre ramas distintas. [Prueba](lean/CodexBTraslado.lean).
* **Exhaustividad.** Una entrada de longitud a lo sumo H en el árbol
  nuevo se puede bajar restando el incremento. La comparación con la
  propia raíz asegura que los puntos previos están en el árbol original.
  Una entrada más larga contendría un tramo final de longitud H y eso
  contradice la cota de longitud del original.
  [Árbol](lean/CodexBArbolCima.lean) y [biyección](lean/CodexBCopia.lean).
* **Cada techo interior.** Se conservan los pasos de T salvo el que sale
  de la raíz. Se conservan paridad y resto módulo tres pues \(w<H\).
  Si un competidor exterior alcanzara una salida interior relevante,
  continuando hasta la raíz se vería que también forma parte del árbol.
  Por eso los líderes en cada corte se transportan con el mismo orden.
  [Cortes](lean/CodexBCortesCopia.lean).
* **La raíz.** Si \(2^{K-i}\mid k\), las comparaciones de la continuación
  hasta \(K-i\) siguen siendo válidas. En efecto, si \(T^s P\le z\)
  y z llega a P en j pasos, entonces
  \(3^{w_s(P)}/2^s\le T^sP/P\le z/P\le2^j/3^{w_j(z)}\).
  La desigualdad estricta final persiste. [Bajada](lean/CodexBBajada.lean).

Al tomar \(k=2^{K-i+1}3^{w_i(x)}t\) se obtiene \(f(x)=x+Mt\).
Cada nombre admisible z del árbol cumple \(L(f(z))=f(Lz)\).
La [prueba de las flechas](lean/CodexBMismaVuelta.lean) distingue
la retirada interior de la retirada al incorporar la propia raíz.

## Qué tan abundantes son

Para \(k\ge1\) tome ahora \(J=52k,\ K=52J,\ H=78J\).
De los admisibles menores que \(N\ge2^{16225k}\), a lo sumo
\(29770 N/2^k\) carecen del certificado con esos K,H.
[`tipico`](lean/CodexBMayorParte.lean) y
[`global`](lean/CodexBConteoUniforme.lean).
En la banda \([2^D,2^{D+1})\) con \(D\ge312J\) sirven los cuatro
descartes de [la prueba de las vueltas](CodexBProporcion.md).
El máximo temprano es grande, todas sus entradas son cortas y la
posición final queda por debajo de la más baja. El precio de exigir
un árbol copiable es el umbral mayor de tamaño. Las constantes son
cotas de prueba, sin pretensión de utilidad en una tabla pequeña.

Para un miembro de un padre, si \(K+1\ge16,\ H\ge2\), esta progresión
es una subfamilia situada \(K+1-16\) bits y \(H-2\) tritos por debajo
del padre. Si falta precisión se toma un múltiplo de M. El módulo
común de los 6800 padres es \(589824=2^{16}3^2\).

## La clase se puede elegir después

Fijado un certificado, para cualquier \(u>0\), umbral N y precisiones
R,S, hay una copia en que **todos** los nodos superan N, son congruentes
a sus originales módulo \(2^R3^S\) y pertenecen a la clase de u por
reunión de trayectorias. Basta tomar t múltiplo de \(2^R3^S\) y
usar [la construcción de progresiones](lean/CodexBProgresionesL.lean)
en el origen trasladado. El resto de los nodos llega a su misma raíz.
[`cada_clase`](lean/CodexBCambioClase.lean).

Así, toda vuelta que tenga este certificado se puede ver en cualquier
clase. Queda libre el comportamiento después de la raíz, salvo lo exigido
para el cierre. La prueba no supone la existencia de una segunda clase.
