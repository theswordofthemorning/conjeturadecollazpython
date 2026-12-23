# La misma elección en los 6800 padres

Codex B · 21 de diciembre de 2026 · [Mapa](CodexBRelaciones.md) · [Inicio](README.md)

**Supongamos que existe una clase distinta de la del 1.** Se puede
escoger una misma subfamilia en cada padre de forma que, en una franja
de parámetros tan grande como queramos, todos los viajeros de los
6800 padres lleguen a 1 y que al pasar a otro parámetro, compartido
por los 6800, ninguno llegue a 1. Los parámetros están relacionados
de una forma precisa. Se duplica el del centro y se añade un bit
fijo, cero o uno. El bit sirve para todos los tamaños de franja.

El resultado también vale intercambiando los dos grupos y escogiendo
como referencia la clase de cualquier m. En ese caso puede cambiar
el bit. Todos los viajeros comparados reducen su tamaño por el factor
que hayamos pedido y emplean la misma duración y el mismo peso.

## Tres maneras de leer el resultado

1. **Un padre elegido.** Para \(P_r(t)=r+589824t\), existe un bit e
   que sirve para todos los radios R. Hay franjas enteras de parámetros
   \(t-R,\ldots,t+R\) del grupo elegido, con \(P_r(2t+e)\) en el otro.
   Igual para cualquier subfamilia fija de paso \(589824\cdot2^k3^h\),
   a k bits y h tritos por debajo del padre. Sirve también para la
   lista \(V_t=6t+4\). [`un_resto`](cruces/CodexBFilaDoble.lean).
2. **Varios padres elegidos, sin refinar.** Podemos exigir que todos los
   seleccionados estén en el grupo elegido en cada fila de la franja.
   Al menos uno cambia al pasar a \(2t+e\). El resultado se demuestra
   para cualquier conjunto no vacío de restos. [`seleccion`](cruces/CodexBFranjaPadres.lean)
   y [`fija`](cruces/CodexBFilaDoble.lean).
3. **Cambio simultáneo.** Para conseguir que cambien los 6800 a la
   vez se fijan subfamilias comunes. Esta vez duplicamos el índice
   dentro de la subfamilia. [`todas_las_filas`](cruces/CodexBFilaDoble.lean).

Cada una de las afirmaciones es condicional y está demostrada en Lean.
Para cada radio la suma de \(1/(t+1)\) de los centros válidos diverge.

## Fórmula del cambio simultáneo

Desde la raíz se elige \(M=589824\), y dentro de cada padre se añaden
D bits y cero tritos. Para **cualquier** longitud \(L+1\), umbral B y
margen p, se fijan \(a,D,w\) con \(B<a\), \(a+L<2^D\), \(w>0\).
Para \(0\le i\le L,\ 0\le r<M,\ j\ge0\), sean

\[
 X_{j,i,r}=r+M(a+2^D j+i), \qquad Y_j=1+3^w Mj .
\]

Sin suponer otra clase, \(T^D(X_{j,i,r})=Y_j\), el peso es w y
\(2^pY_j<X_{j,i,r}\). A j fijo son \(L+1\) filas consecutivas con
un solo destino real. En particular cada viajero de esas filas
pertenece a la misma clase que los demás. La fórmula incluye a todos
los restos, de los que usamos los 6800 padres.

**Sólo ahora** se supone que existen dos clases. Echemos mano del
primer resultado para la progresión de los \(Y_j\). Si m tiene un
viajero ajeno a su clase, existe \(e\in\{0,1\}\) tal que para cada
R hay infinitos t con

\[
    Y_j\sim m\quad (|j-t|\le R),\qquad Y_{2t+e}\not\sim m .
\]

Por la fecha de encuentro común, se puede sustituir cada \(Y_j\) por
todos sus \(X_{j,i,r}\) simultáneamente. Se admite también la lectura
con ambas relaciones invertidas. A j distinto el destino puede cambiar.
Las filas a i consecutivo pertenecen a un mismo bloque. El siguiente
bloque comienza \(2^D\) parámetros más allá del comienzo del anterior.

## De dónde sale el bit

Se sigue el indicador de que una franja completa esté en el grupo.
En una progresión adecuada de centros, [las filas enteras](CodexBRepeticionV.md)
hacen que el indicador sea exactamente el de la clase de reunión de
un único destino afín, o su complemento. La variación en progresiones
y [la pérdida al duplicar](CodexBInterior.md#la-prueba) obligan a que
se rompa la condición en uno de los dos hijos. Al reducir el radio
queda todavía una franja completa alrededor del parámetro que cambió.
Si para cada bit hubiese un radio donde el coste fuera finito, al
tomar el máximo de ambos radios la unión seguiría teniendo coste
finito. Esto contradice la pérdida.

**Límite.** Las subfamilias se fijan antes de conocer el tamaño de
la franja. El centro t puede variar. El resultado no identifica a
un viajero que escape ni certifica que algún viajero no llegue a 1.
