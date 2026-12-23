# R82 · Dos subfamilias que las 39 plantillas conservan

Codex B · 22-12-2026 · [Plan de ataque](CodexBPlanDeAtaque.md) · [Red de Omar](CodexBRedCorta.md) · [Cruces en todos los padres](CodexBColumnasDePadres.md)

**Ejemplo demostrado en Lean.** En la raíz se consideran los 6800
padres \(P_r(t)=r+589824t\), con \(t\ge 0\). Para todo \(n\ge0\),

\[
  X=P_{327679}(3^{17}n),\qquad
  Y=P_{347839}(15+2^{27}3^3n).
\]

Son cero bits y 17 tritos bajo el primer padre y 27 bits y tres
tritos bajo el segundo. Las [39 plantillas](CodexBPatrones.md)
conservan a ambos. Pero en el atajo \(T\) que divide por dos a los
pares y aplica \((3x+1)/2\) a los impares,

\[
   T X = 491519+2^{15}3^{20}n = T^{28}Y,\qquad X<Y.
\]

Se puede tachar **cada Y como menor contraejemplo a Collatz**. Queda
pendiente el destino de X. Aunque la fecha 28 figure en los dos métodos,
la red original exigía una forma particular de reunión con una V.
Permitir todas las parejas de fechas hasta 28 añade este encuentro.

[Comprobación completa](cruces/CodexBParejaDel327679.lean),
`conserva`, `encuentro` y `elimina`. Los dos padres tienen ventana
binaria cero. Basta excluir las entradas. Los restos de \(3X+1\)
y \(3Y+1\) módulo 729 son 346 y 238. Ninguno figura entre los restos
necesarios de las entradas posibles, reducidos al mismo módulo.
El camino de Y usa 15 impares, incluido el de salida.

## Qué sucede con cualquier viajero pequeño

**Demostrado en Lean.** Fijado un viajero x de los 6800 padres, hay
arbitrariamente grandes y que las 39 conservan y que llegan a \(Tx\)
sin atravesar un [corte de 44](CodexBCortesCriticos.md). Se puede
llegar al corte. Se prohíbe dar el paso que sale de él. Si se precisan
más de 44 pasos se enlazan viajeros intermedios.

1. Para cualquier z positivo que no sea divisible por tres, la
   [cuenta de preimágenes](cruces/CodexBPreimagenesConRelevo.lean)
   garantiza visitantes arbitrariamente grandes de z.
2. [Si el visitante supera \(2^{29}z\)](cruces/CodexBDestinoFijoDeLasUves.lean),
   las piezas de la red antigua preservan la llegada a z. Para la
   [existencia de mínimos antiguos arbitrariamente grandes](cruces/CodexBMinimosPorDestino.lean)
   hay que controlar además cuántos visitantes podrían compartir
   un mínimo. Ahí intervienen las cotas anteriores de la red antigua.
3. Se aplica esto a \(z=Tx\). Si \(T^{1+j}y=Tx\) y hay k impares
   después del primero en y, la desigualdad \(y>x\) obliga a
   \(3^k<2^j\). Por tanto el orden estricto se mantiene al trasladar
   las dos columnas de índices.

Una fórmula universal suma \(2^{99}3^{67+k}n\) al índice de x y
\(2^{99+j}3^{67}n\) al de y. Conserva los veredictos antiguos y los
permisos de paso. Véanse [el traslado](cruces/CodexBCopiaHastaElDestino.lean)
y [la pareja](cruces/CodexBParejasDeSubfamilias.lean),
`orden`, `subfamilias`, `elimina` y `abundan`. En la fórmula
universal los desplazamientos se miden desde los dos índices de
partida, que pueden ser positivos.

## Cómo obtener parejas más cortas

**Prueba escrita de la variante del lector.** Sean \((a,b),(c,e)\)
las precisiones en bits y tritos suficientes para conservar los
veredictos de x e y. Sirven las del [período propio](CodexBPeriodoPropio.md).
Cuando los bits necesarios son cero y se excluyen las entradas con
\(3x+1\bmod 3^s\), para \(3\le s\le8\), bastan \(s-3\) tritos del
índice. Esto se debe a que \(3\cdot589824=2^{16}3^3\).

Se toma \(i=\max(a,c-j)\) y \(h=\max(b,e+k)\). Se suman a los índices

\[
       2^i3^h n,\qquad 2^{i+j}3^{h-k} n.
\]

En la fecha \(j+1\) de Y el incremento es
\(2^{15+i}3^{3+h}n\), exactamente el de X en la fecha 1.
Hasta 44 las fechas están disponibles por construcción. Para caminos
más largos se impone además \(h\ge k+27-p_{44}(y)\), donde \(p_l\)
cuenta impares en las primeras l fechas. En cualquier fecha
\(44\le l\le j\) el desplazamiento de Y tiene al menos 16 factores de
dos y \(2+h-k+p_l(y)\ge29\) de tres. Se conserva así el permiso
de paso por el [criterio de las 95 clases](cruces/CodexBCortesCriticos.lean).
El lector usa esta variante. Cada ejemplo se contrasta también por
iteración directa de las dos trayectorias.

```sh
python3 -IB control/CodexBParejas.py --padre 327679 --indice 0 --copia 1
python3 -IB control/CodexBParejas.py --padre 409839 --fecha 40
python3 -IB control/CodexBParejas.py
```

**Recuento exacto** del [lector](control/CodexBParejas.py)
en [los 6800 orígenes con índice cero](evidencia/CodexBParejas.txt).
Cada uno tiene pareja directa con fecha del mayor entre 17 y 41.
En 6783 casos también se conserva al pequeño en la red antigua.
La única fecha máxima corresponde a 409839 y 94214098203.
No se deduce una cota de 41 para los demás índices. Un resultado
pendiente del lector sólo indica que agotó las fechas solicitadas.

La búsqueda recorre primero las preimágenes de \(Tx\) en orden de
fecha. Pasada la fecha 44 recorre los sufijos permitidos en orden
de longitud y les antepone todas las llegadas desde W a fecha 44.
Se omiten las repeticiones de un mismo punto, cuya primera aparición
ya dio las mismas entradas en fecha menor. El coste puede crecer
rápidamente con el tope. No se modificó la cobertura de fase 4.
