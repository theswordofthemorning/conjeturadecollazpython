# Una tabla de encuentros para una progresión infinita

Codex B · 21 de diciembre de 2026 · [Inicio](README.md) · [Precio y rectas](CodexBFormulaUniversal.md) · [La pizarra](CodexBPizarra.md)

**R36, demostrado en Lean sin hipótesis externas.** Fijar x positivo y
un plazo D en el atajo T. Usamos \(T(v)=v/2\) para par y
\((3v+1)/2\) para impar, sin detenernos en 1. En las fechas \(i,d\le D\)
considerar a todo visitante \(y>0\) con \(T^d y=T^i x\). Sea
\(w=w_i(x)\), \(p=w_d(y)\) el número de impares en el camino respectivo.
Gana y por precio si
\[
  2^d3^w<2^i3^p
  \quad\text{o si}\quad
  2^d3^w=2^i3^p\ \text{y}\ y<x.
\]
Es la comparación de [F4-359](../../depuracion/fase4_20261218/PRIMER_PRECIO.md).
Puede ganar incluso el propio origen a una fecha diferente.

Para cada \(n\ge1\) se puede transformar la lista completa de
ganadores por precio de x en la lista de **todos los menores**
que se reúnen en esas fechas con \(X=x+6^D n\). A cada y le corresponde
\[
   Y=y+2^d 3^{D-p+w}2^{D-i}n.
\]
Se conservan las dos fechas y los dos pesos. La transformación es
biyectiva en cada casilla. Contar la misma persona en dos casillas
no equivale a contar personas distintas.

### Un ejemplo con el 1

A \(D=2,i=2,d=0\), en el centro \(x=1\) gana por precio \(y=1\).
En la progresión \(X=1+36n\) el compañero es \(Y=1+27n\).
Para \(n=1\), \(37\to56\to28\) y el 28 ya estaba allí.
Por eso hay que dejar fuera la primera fila cuando se traduce
una victoria de precio en una victoria de tamaño.

## Dos pruebas

**La lista.** Los primeros i pasos de X y d pasos de Y tienen
las paridades originales. Ambos destinos se trasladan en
\(3^{w+D}2^{D-i}n\). A la vuelta se resta la cantidad prescrita
por los pesos. La [cota del residuo](lean/CodexBResiduoTrazo.lean)
impide que se obtenga un origen negativo. El origen cero tampoco
podría llegar al destino positivo del centro.

Si \(A=6^D\) y \(B=2^d 3^{D-p+w}2^{D-i}\), la comparación entre
B y A es la de precio. Los dos son múltiplos de
\(2^d 3^{D-d}\ge2^D\). Para \(B<A\) se tiene \(y<x+2^i\),
mientras que \(B>A\) implica \(x<y+2^d\). Así la diferencia de
pasos domina la posible ventaja inicial ya en \(n=1\). En empate
se comparan los inicios.
[Orden](cruces/CodexBTrasladaCita.lean) · [Inversa y biyección](cruces/CodexBBiyectaCita.lean).

**Basta un visitante.** Para una fecha i fija se puede reducir más
el paso. Hay un ganador por precio en x a esa fecha con \(d\le D\)
si y sólo si hay un compañero menor a esa fecha y en ese plazo en
\[
             x+2^i3^{D-w_i(x)}n,\qquad 3n>D.
\]
Se usa el menor paso entre las rutas de coste acotado. Hay una
segunda deducción de la equivalencia para \(x+6^D n\), ya con
\(n\ge1\). [Precio con plazo](cruces/CodexBPlazoEnFila.lean) ·
[Ambos pasos](cruces/CodexBSeisElevado.lean).

## Qué período es imprescindible

Llamar P a la tabla de cantidades de ganadores por precio y F a la
de cantidades de menores, con una casilla por cada \((i,d)\). Para
un paso positivo M son equivalentes

* \(P(x)=F(x+M)\) para todo x positivo.
* \(P(x)=P(x+M)\) para todo x positivo.
* \(F(x)=F(x+M)\) para todo x suficientemente grande.
* \(6^D\) divide a M.

En particular \(P(x)=F(x)\) si \(x>6^D\). Es un umbral suficiente.
El período mínimo se refiere a trasladar **todos** los recuentos
para todos los orígenes. Se puede necesitar mucha menos información
para eliminar un candidato individual.

Dos casillas ya fuerzan el período. En \((D,0)\) para \(D>0\)
basta ver si \(3^{w_D(x)}<2^D\). En la frontera entre las dos
respuestas, alternar el último bit cambia el resultado. Su período
mínimo es \(2^D\). En \((0,D)\), los visitantes de peso menor que D
se transportan al avanzar un múltiplo de \(3^{D-1}\). Un visitante
de peso D requiere \(3^D\mid x+1\). Se puede pasar de no tenerlo
a tenerlo sin perder ninguno de los anteriores. El período mínimo
de esa cuenta es \(3^D\).

[Recuentos](cruces/CodexBCuentaCitas.lean) ·
[Bit](cruces/CodexBBitCitas.lean) · [Trito](cruces/CodexBTritoCitas.lean) ·
[Equivalencia y período mínimo](cruces/CodexBPeriodoCitas.lean).

## Posición en el árbol

Raíz → padre \(P_r(t)=r+2^{16}3^2t\). Para \(D\ge16\), recorrer
\(x+6^D n\) dentro del padre de x equivale a avanzar en t en
múltiplos de \(2^{D-16}3^{D-2}\). Es una subfamilia a \(D-16\)
bits y \(D-2\) tritos. Si x es el primer término, el traslado se
aplica a la cola que empieza en \(n=1\). La afirmación no supone
que el primer término pase el mismo test físico que la cola.

