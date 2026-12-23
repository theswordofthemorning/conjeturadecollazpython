# R51 · El período mínimo de la decisión en los 6800 padres

Codex B · [Inicio](README.md) · [Los dos relojes óptimos](CodexBRedCorta.md) · [Cómo usar el lector](control/CodexBRedCorta.py)

[R52](CodexBPeriodoPropio.md) da el período mínimo de cada padre por separado.

Para cada padre r marcar el índice t si \(P_r(t)=r+589824t\)
**es el menor de su componente** bajo los enlaces de 14 y 28.
La componente permite cualquier cadena finita en ambos sentidos.

**Demostrado en Lean.** Un entero positivo d es período de todas
las marcas a la vez si y sólo si
\[
                         2^{98}3^{67}\mid d .
\]
El período se mide en t, por debajo del padre. El resultado distingue
todas las reducciones posibles dentro de esta red. No se afirma
que cada padre por separado necesite el período entero.

Cada **descarte** vale también para el menor contraejemplo de
Collatz. Para los viajeros marcados queda la cuestión de los otros
caminos. Encontrar un mínimo de esta red no certifica un mínimo
de la clase completa de Collatz.

## Lo que se gana para una pareja

Sean L y K dos caminos que llegan al mismo z desde x e y en a lo
sumo nueve bloques de 14 pasos cada uno, con \(y<x\).
L usa \(d\) pasos de T y \(h\) tritos. K usa \(e\) pasos de T y
\(k\) tritos. El descarte de x se extiende a **toda** la subfamilia
del padre de x que mantiene el índice t módulo
\[
                         2^d3^{\max(0,k-h)}.
\]
Para cada miembro hay un compañero menor en el padre de y. Los
índices de la segunda subfamilia usan e bits y \(\max(0,h-k)\)
tritos. Son fórmulas sobre todas las filas, también las que preceden
a la fila del hallazgo.

El caso pequeño \(111\) y \(91\) usa sólo nueve tritos del padre 111.
Para todo \(n\ge0\),
\[
 x=P_{111}(3^9n),\qquad y=P_{91}(2^{14}n),\qquad
 y<x,\qquad T^{14}y=V(x).
\]
En este caso y entra en la primera V de x. En las bifurcaciones de
[R50](CodexBRedCorta.md), los dos llegan a la V de un tercero.

## Por qué no cambia el orden de los viajeros

Para una lista no vacía que lleva x a z, de pendiente
\(A=3^h/2^d\), se tiene
\[
                       A(x+1)<z+1,\qquad z+10<A(x+10).
\]
Se comprueba primero para cada pieza y se multiplica a lo largo
de la lista. [Banda para todos los cortes](cruces/CodexBBandaDeCatorce.lean).

Si dos viajeros distintos llegan al mismo z no pueden tener igual
duración por R49. Para dos duraciones distintas de hasta nueve
bloques, el mayor de los cocientes \(3^h/2^d\) es al menos
\(501/500\) veces el menor. Se comprueba dónde queda \(2^{14i}\)
entre potencias consecutivas de tres para \(i=1,\ldots,9\).
[Separación exacta](cruces/CodexBBrechaDeNueve.lean).

Para dos orígenes \(u<v\) de piezas válidas se cumple
\(500(u+10)\le501(v+1)\). Ambos son 3 módulo 4 y el único origen
posible por debajo de 3000 es 91.
[Comprobación](cruces/CodexBOrigenesCercanos.lean).
Así, la pendiente mayor corresponde exactamente al viajero menor.
El caso de una lista vacía se sigue del crecimiento estricto de
la otra. [Comparación en Lean](cruces/CodexBSignoDeLasRamas.lean).

El orden depende por tanto de los exponentes. Los términos
independientes pueden cambiar la posición de la fila, pero la
comparación se mantiene. Para transportar un descarte se retiran
d bits del índice inicial y se añaden h tritos en el extremo común.
Basta conservar tantos tritos adicionales como requiera la otra
ruta para seguir llegando al mismo z de la fila correspondiente.
[Transporte](cruces/CodexBRectasDeRed.lean) ·
[Subfamilia](cruces/CodexBPeriodoDeRed.lean).

## De dónde sale el 67

Por R50 se puede elegir un testigo con \(d\le98\), \(e\le126\)
y \(e-d\le98\). En el camino del menor hacia z, empezar en el
**último** viajero que sea menor que x. Su sucesor en la lista
ya es mayor o igual que x. Por la comparación de pendientes, el
resto de ese camino tiene pendiente a lo sumo la del camino de x.

* Si la primera pieza cuesta 14, aporta hasta 11 tritos.
  Quedan como máximo 84 pasos adicionales respecto al camino de x.
  Como \(2^{84}<3^{53}\), se pueden añadir hasta 52 tritos más.
* Si cuesta 28, aporta hasta 23 tritos y quedan como máximo
  70 pasos adicionales. Como \(2^{70}<3^{45}\), se pueden añadir
  hasta 44 tritos más.

El límite común es \(23+44=67\).
[Prueba de la elección](cruces/CodexBSesentaYSiete.lean) ·
[Periodicidad](cruces/CodexBPeriodoDeRed.lean).
Esto permite decidir con residuos pequeños en comparación con
un viajero arbitrario. No se construye una tabla de tamaño
\(2^{98}3^{67}\).

## Por qué no se puede quitar un dígito

Sea \(D=2^{98}3^{67}\). Las siguientes afirmaciones se han
comprobado en Lean.

* **Padre 159.** El parámetro \(t=180649445839113233214557957882\)
  se [descarta](cruces/CodexBBitSale.lean) por un viajero del
  padre 93951. En \(t+D/2\) [queda el mínimo](cruces/CodexBBitQueda.lean).
  Los dos índices comparten los 97 primeros bits y 67 tritos.
* **Padre 93951.** En \(t=21870795834809544407298549387272454291385\)
  [un viajero del padre 327679](cruces/CodexBTritoSale.lean) es menor.
  En \(t+2D/3\) [queda el mínimo](cruces/CodexBTritoQueda.lean).
  Comparten los 98 bits y 66 tritos. Si \(D/3\) fuera período se
  conservaría el veredicto tras dos saltos. El
  [control de la entrada que falta](cruces/CodexBUltimoTrito.lean)
  agota los 6800 padres.

En ambos casos se descarta explorando sólo el encuentro necesario.
Para certificar que el otro viajero sí es mínimo se verifica
[el componente hasta su extremo](cruces/CodexBCertificaMinimo.lean).
Como el máximo común divisor de dos períodos también es período
y todo múltiplo de un período es período, esos dos ejemplos
excluyen **cualquier** período positivo que no sea múltiplo de D.
[Prueba del período mínimo](cruces/CodexBPeriodoMinimo.lean).

**Recuento exacto complementario.** El [lector](control/CodexBRedCorta.py)
encuentra en el paso intermedio \(t+D/3\) del segundo ejemplo
un compañero del padre 524287. La tabla de salida permite seguir
las tres posiciones. [Registro reproducible](evidencia/CodexBRedCorta.txt).

```sh
python3 -I -B control/CodexBRedCorta.py --padre 159 180649445839113233214557957882
python3 -I -B control/CodexBRedCorta.py --padre 93951 21870795834809544407298549387272454291385
python3 -I -B control/CodexBRedCorta.py --padre 93951 19587201101044934534654161043403791145064022721227770418577337
```
