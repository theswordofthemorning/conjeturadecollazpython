# Una prueba por candidato y por altura

[Inicio](README.md) · [Cambio de 27 a 255](CodexBTransicion27.md) · [Segundo mínimo físico](CodexBMinimo.md) · [Salida común](CodexBSalidaComun.md)

## La pregunta

Al subir el techo N, ¿se puede mantener siempre al mismo primero por
precio? El nombre elegido ha de ser el de un entero concreto. Para
detectar una fuga basta observar el comportamiento de **una sucesión
monótona de enteros definida por pruebas finitas**.

Para \(1\le x\le N\) sea
\[
 j=\min\{i:\lambda_i(x)x>N\},\qquad
 \lambda_i(x)=3^{w_i(x)}/2^i,\quad P=T^j x .
\]
Si falta j se rechaza x. Si existe, P es un récord físico y también de
pendiente. Hay una V clásica de valor \(2P\). En el árbol de primeras
llegadas a P, tomar las entradas positivas de fecha no nula cuya última
pendiente es récord estricto y ordenar por
\((1/\lambda_i(y),y)\). Se acepta x si ocupa el primer lugar.

Se conserva la distinción entre **ganar una llegada** y **no haber
perdido ante ningún visitante**. Aquí el árbol está limitado por P.
El permanente conserva el precio frente a cualquier llegada, incluso
si el visitante salió previamente por encima de P. El paso de la
primera condición a la segunda exige elevar el techo sin límite.

## Reglas demostradas en Lean

1. **Se puede terminar la prueba.** Para cualquier entero \(r^5\ge N\)
   y un primer cruce existente se cumple
   \(N<P,\ j<P<3Nr,\ 64P^5\le12(3N)^6\).
   Para \(N=2^k,\ k\ge4\), además \(P<3^k\). La versión
   [ejecutable](lean/CodexBCribaPrecio.lean) usa el plazo sencillo
   \(3N^2\). Las cotas se obtienen en
   [RecordFinito](lean/CodexBRecordFinito.lean) a partir del
   [control de sexta potencia](CodexBSexta.md).
2. **Cada rechazo es definitivo para x.** Si encabeza una llegada
   récord por precio, también encabezó todos sus récords de precio
   anteriores. Un competidor habilitado en uno de ellos podría
   prolongar su ruta hasta el último récord y seguiría ganando.
   Así, entre los ya presentados, la lista sólo pierde nombres.
   Al elevar el nivel se admiten también nuevos candidatos.
3. **Pertenecer desde N=x para siempre equivale a ser permanente.**
   En una fuga la pendiente acaba superando cualquier constante.
   Y si hubiera una derrota concreta, el competidor acabaría cabiendo
   en el árbol cuando se supere su coste. Es el argumento de
   [CabezaRecord](lean/CodexBCabezaRecord.lean) y
   [PrecioEnCima](lean/CodexBPrecioEnCima.lean).
4. **Para cada aceptado se elige un socio físico.** Es el mínimo
   de su componente bajo \(P-1\), o equivalentemente el menor
   positivo con primera llegada a P sin rebasarlo antes. Mientras
   x siga aceptado, P sólo sube o se mantiene y el socio sólo baja
   o se mantiene. Para una pareja real de mínimo m y permanente v
   que se encuentre en \(T^a m=T^d v\), basta
   \(N\ge\max(v,2^am,2^dv)\) para que v esté en la lista acompañado
   por m. El recíproco para una pareja fija que permanece también
   está en [ParejaPrecio](lean/CodexBParejaPrecio.lean).

## Por qué no se agota la lista

La cima \(3^k-1\) tiene la entrada de k impares consecutivos desde
\(2^k-1\). Su primer nombre por precio x satisface \(x<2^k\). Puede
ser distinto de quien exhibió la subida. Si \(x\le N\) y
\(12N^6<(3^k-1)^5\), tiene que ser aceptado. La desigualdad se consigue
para \(2^k\le N<2^{k+1}\) y \(k\ge5\). Para los primeros niveles
se usan 3, 7 y 15. Por tanto la lista no se agota para ningún \(N\ge3\).
En 1 contiene al 1, en 2 queda vacía. Véanse
[TestigoPrecio](lean/CodexBTestigoPrecio.lean) y
[SiempreAlguien](lean/CodexBSiempreAlguien.lean).

Sea \(V_N\) el menor aceptado y \(m_N\) su socio. Cuando no existe
aceptado el código devuelve \(N+1\) en ambas posiciones.
En [PrimeroPrecio](lean/CodexBPrimeroPrecio.lean) se prueba que
\(V_N\) no decrece y, mientras éste se mantenga, \(m_N\) no crece.
La cantidad \(V_N^2+V_N-m_N\) sube estrictamente cada vez que cambia
la pareja. Si \(N\ge3\), también se tiene
\[
  V_N<2^{1+\lfloor\log_3(CN+1)\rfloor},\qquad
  C=4\cdot32^{18560}.
\]
La constante teórica es muy grande. La utilidad es el exponente
\(\log_3 2<1\). La prueba recupera la cota de F4 a partir del último
sitio bajo de un camino que gana su V. Véanse
[CosteDirige](lean/CodexBCosteDirige.lean) y
[UmbralPrecio](lean/CodexBUmbralPrecio.lean).

## El significado del límite

[EscalasPrecio](lean/CodexBEscalasPrecio.lean) demuestra las equivalencias

* Existe una clase que escapa si y sólo si \(V_N\) está acotado.
  En ese caso la pareja termina fija en el menor permanente de todos
  y el mínimo físico de su clase. Queda abierta su relación con el
  menor entero de todas las clases que escapen.
* Todas las clases terminan repitiendo si y sólo si
  \(V_N\to\infty\). Esto permite otros ciclos.

Para \(k\ge2\), el [primer pendiente](CodexBMinimo.md) satisface
\[
 M_k\ \le\ \min\{x>0:\exists j,\ T^j x\ge2^k\}
       \ \le\ m_{2^k}\ \le\ V_{2^k}.
\]
El primer mínimo se calcula con techo \(2^k-1\). La criba de precio
exige superar estrictamente \(2^k\). Si hubiera un ciclo ajeno y ninguna
fuga, \(M_k\) se fijaría mientras \(V_{2^k}\) se iría a infinito.

[F4-312 a F4-315](../../depuracion/fase4_20261218/CIMAS_PRECIO.md)
ya detectaban una fuga mediante la acotación del coste mínimo entre
todos los sitios altos. Aquí se sigue la identidad del primer candidato,
su rechazo definitivo y el socio de su única V de prueba. Queda
pendiente demostrar la salida de cada candidato fijo y descartar
ciclos ajenos.

**Recuento exacto independiente.** [Control](control/CodexBCriba.py)
y [tabla](evidencia/CodexBCriba.csv) recorren en orden los enteros
hasta el primer aceptado. Una repetición previa al cruce termina la
búsqueda porque el producto de pendientes del ciclo es menor que 1.
Se comparan el árbol entero y la regla de poda. La celda vacía en 2
indica ausencia de candidato o de exceso desde el intervalo.

