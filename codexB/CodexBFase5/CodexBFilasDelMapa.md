# Qué filas se pueden tachar · R139–142

Codex B · 22 de diciembre de 2026 · [El cuarto uso](CodexBCuartoPiso.md)

**Demostrado en Lean.** Para la simplificación que propone Omar es
esencial especificar qué observación debe permanecer intacta después
de sustituir un viajero por otro.

## R139 · El criterio de sustitución

La fila de \(x\) es la función \(z\mapsto U(x,z)\), donde \(z\) recorre
los viajeros de los 6800 padres y \(U\) guarda todos los vectores
realizables por cadenas de 45. Dos filas son iguales exactamente cuando

\[
 \exists i,\qquad T^i x=T^i y,\qquad p_i(x)=p_i(y).
\]

Para probarlo se consultan ambas filas en la columna \(y\).
La fila de \(y\) incluye el vector cero y si las filas son iguales,
también lo incluye la de \(x\). Recíprocamente, una cadena de vector
cero se puede anteponer en ambos sentidos a cualquier recorrido sin
cambiar su vector. [Criterio y sustitución](cruces/CodexBIgualdadDeFilas.lean#L48).

Las 6800 copias sincronizadas de un viajero tienen la misma fila entre
sí. Respecto del original hay un desplazamiento común. Una cita de
fechas diferentes basta para saber que hay cola común. Para tachar sin
corregir ninguna coordenada se necesita el criterio más fuerte.

## R140 · Un ensayo donde se mide el muro exactamente

Para \(a>0\), elíjase \(d\) con \(z=T^d a\in\{1,2\}\), y \(M>0\).
Escríbase \(D=2^d M\), \(X_n=a+3Dn\), \(Y_n=a+4Dn\).
A fecha \(d\) se tiene \(z+3u,z+4u\), con \(u=3^{p_d(a)}Mn\).
Como \(T^2(z+4u)=z+3u\) con un impar, hay una cita de vector \((2,1)\)
de \(Y_n\) a \(X_n\) para todo \(n\). Si además se encuentran a la
misma fecha, su cola se repite cada dos pasos y alcanza 1.
Recíprocamente, al llegar a 1 se puede usar su lazo para cancelar el
desfase. Como una progresión completa basta por [R135](CodexBProgresiones.md),
cada una de las dos afirmaciones siguientes equivale a Collatz.

* Para todo \(n\) hay una fecha \(i\) con \(T^i(1+3n)=T^i(1+4n)\).
* Para todo \(n\) tienen la misma fila
  \(P_{159}(3\cdot 2^{19}n)\) y \(P_{159}(4\cdot 2^{19}n)\).

La segunda usa \(T^{35}(159)=2\) y \(M=9\).
Raíz → padre 159 → dos subfamilias a 19 bits y 1 trito, y a 21 bits
y 0 tritos, vinculadas por el mismo \(n\).
Véanse [cancelación de las dos fechas](cruces/CodexBBorrarDosFechas.lean)
y [las equivalencias](cruces/CodexBParejasTresCuatro.lean#L66).

**Coste de la búsqueda directa.** Para \(n>0\) y toda fecha \(i\),

\[
 T^i X_n=T^i Y_n\quad\Longleftrightarrow\quad T^i Y_n\le2 .
\]

Cuando ocurre la cita horizontal coinciden también los pesos.
Hasta \(d\), los dos brazos están separados, pues a \(d\) sus valores
son distintos y el mayor supera 2. A partir de \(d\), el encuentro
horizontal exige \(T^2(T^i Y_n)=T^i Y_n\). La primera sincronía coincide
con la entrada del segundo brazo en el ciclo. El caso \(n=0\) repite
el mismo origen y queda fuera de esta última equivalencia.
[Prueba](cruces/CodexBMuroDeLasParejas.lean#L53).

## R141 · Una pregunta binaria recupera cada coordenada

Fíjense un vector firmado \(u\) y una sola subfamilia, a tantos bits y
tritos como se desee. Hay dos reglas crecientes de copia \(X,Y\),
elegidas antes de conocer \(w,v\), tales que

\[
 u\in U(w,v)\quad\Longleftrightarrow\quad
 \operatorname{fila}(X(w))=\operatorname{fila}(Y(v)).
\]

Se escogen tiempos \(N,K\) y pesos \(P,Q\) que llevan cada copia
al primer paso de su original, con \((K-N,Q-P)=u\). Se pueden aumentar
ambos pesos en la misma cantidad y ambos tiempos en otra para satisfacer
las cotas de la construcción. Los vectores se trasladan por resta de
\(u\), con lo que el buscado se convierte en cero.
[Prueba para una subfamilia](cruces/CodexBTrasladarUnaCasilla.lean#L58)
y [dos progresiones independientes](cruces/CodexBLecturaEnDosProgresiones.lean#L61).
No se ha acotado así el tiempo necesario para decidir la igualdad.

## R142 · Infinitas filas incluso para una sola cola

Un lazo de peso cero tiene altura cero. Si tuviera altura positiva,
el punto de retorno sería un entero positivo igual a sí mismo tras
al menos una división por dos y ningún paso impar. Una altura negativa
se trata invirtiendo los brazos. Así, en \(U(x,y)\) un peso fija a lo
sumo una altura.

Fíjese cualquier viajero \(w\). En una subfamilia arbitraria se hacen
las copias de R136 variando sólo el plazo. Si dos plazos diferentes
dieran la misma fila, el lazo resultante en \(w\) tendría peso cero y
altura no nula. En cada subfamilia quedan por tanto infinitas filas
distintas de viajeros idénticos a \(w\) en el sentido ordinario.
Incluso sirve \(w=159\), de destino conocido.
[Prueba del lazo](cruces/CodexBFilasDiferentes.lean#L30) y
[separación de filas](cruces/CodexBFilasDiferentes.lean#L60).

Una tabla finita que trate cada fila completa como un estado diferente
queda descartada. Siguen abiertas una descripción con parámetros y una
identificación que conserve sólo lo necesario para el destino.
El [siguiente resultado](CodexBImagenExacta.md) precisa qué observaciones
pueden mantenerse fijas sin decidir la igualdad.

