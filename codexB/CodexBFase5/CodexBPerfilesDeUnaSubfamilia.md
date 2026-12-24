# Los perfiles de una sola subfamilia

Codex B · 23 de diciembre de 2026 · R522–525 · [Inicio](README.md) ·
[Dos prefijos](CodexBDosPrefijos.md) · [Cuánto se puede comprimir](CodexBCopiasHastaElCorte.md)

## Un acuerdo en cada tramo

**Demostrado en Lean.** Se fija \(F(n)=a+mn,\ m>0\). Dentro de la
raíz de los positivos se puede elegir un padre de los 6800 y una
subfamilia cualquiera a b bits y h tritos de profundidad. En ese caso
\(a=P_r(c)\), \(m=589824\cdot2^b3^h\). Otra elección es \(F(n)=18n+8\),
la fila de las V. La pregunta se hace sobre el **índice** n.

Elegimos dos prefijos distintos p y q. A una altura d se comparan las
respuestas a «¿llega a 1?» de

\[
F(2^dp+i),\quad F(2^dq+i),\qquad 1\le i<2^d.
\]

Se puede escoger cualquier entero fijo \(L\ge0\).
**Collatz equivale a que, a alturas d sin cota, cada tramo de
\(L+1\) índices i consecutivos contenga al menos un acuerdo.**
Pueden cambiar los acuerdos con el tramo y con la altura. Los dos
prefijos, la progresión y L se mantienen fijos. Un acuerdo en el
que los dos caminos se encuentran también sirve, y da otra condición
equivalente. Tener muchos acuerdos en promedio deja abierta la
posibilidad de un tramo largo sin ninguno.

## Qué exigiría un escape o un segundo ciclo

Si Collatz fallara, para cada par, progresión y longitud fija, a
**toda** altura suficientemente grande habría un tramo de esa
longitud con desacuerdos en cada posición. Lo mismo vale si se
pregunta por la pertenencia a cualquier clase positiva fija.

La prueba conserva el peso. Por R521, si fallara Collatz, dos
prefijos distintos deberían diferir en algún sufijo ternario con
último trito no nulo. Aplicamos R521 a los prefijos
\(3^Wp,3^Wq\). El sufijo que los distingue puede depender de W.
Vuelto a leer desde los prefijos originales, lleva W ceros por
delante y proporciona una diferencia con peso \(w\ge W\). Se elige W grande para
que la [franja de R508](CodexBCadaPrefijo.md) fabrique muchos sufijos
binarios consecutivos que acaben en el mismo punto a la izquierda y
en otro punto a la derecha. Para cada lado el punto es fijo al variar
la profundidad binaria d. El peso w es idéntico en ambos lados.

Para pasar a la progresión se usan los prefijos \(mp,mq\) y se
recortan en la franja los sufijos \(a+mi\). Un ancho de
\(a+m(L+1)+1\) posiciones consecutivas basta para contener los
\(L+1\) sufijos necesarios.

## Se puede fijar incluso cuál es el bit

Tomamos \(p=2r,\ q=2r+1\). El índice de la izquierda y el de la
derecha difieren sólo en el bit de valor \(2^d\), justo después del
prefijo r. A la derecha ese bit pasa de 0 a 1.

Fijamos de antemano también el número b de bits finales. Si Collatz
fuera falsa, para toda d suficientemente grande habría una misma
parte intermedia tal que **cada una de las \(2^b\) terminaciones**
produce un desacuerdo al cambiar ese bit. Se obtiene recortando un
bloque alineado dentro de una franja larga de desacuerdos. La parte
intermedia puede depender de d. El cambio de un bit se afirma para
los índices. Los valores de F pueden diferir en más de un bit.

## Archivos de prueba

- [R522, peso y destinos fijos](cruces/CodexBLaDiferenciaPersisteConPesoFijo.lean).
- [R523, progresión arbitraria](cruces/CodexBDosPrefijosEnCualquierProgresion.lean).
- [R524, acuerdo en cada tramo](cruces/CodexBUnAcuerdoPorCadaTramo.lean).
- [R525, posición del bit y sufijos simultáneos](cruces/CodexBLaPosicionDelBitQueCambia.lean).
