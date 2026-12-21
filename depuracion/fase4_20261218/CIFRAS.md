# Ratón y Leonas · Cifras ternarias dentro de cada clase binaria

F4-76 y F4-77 · 19 de diciembre de 2026 · [Estado](ESTADO.md)

Estamos en \(x=P_r(t)=r+589824t\) con uno de los
[6800 padres](../zorro20261213/padres_tres_20261215.txt). Usamos el mismo
[atajo, pesos y criba con signo](CEROS.md), continuando después de 1.
La reunión con un positivo menor permite descartar al origen como
mínimo de su clase. Queda por demostrar tal reunión para cada parámetro.

## Garantía uniforme demostrada en Lean

Fijar **cualquier** número \(h\ge0\) de bits y cualquier \(c\ge0\).
Existe \(z<2187\) tal que para todo \(q\ge0\),
\[
 t=c+2^h(z+2187q)\quad\Longrightarrow\quad
 \exists\,0<m<P_r(t),\quad\exists k\le15,\quad T^k m=T(P_r(t)).
\]
Así se recupera por lo menos una clase de cada 2187 **dentro de cada
clase binaria**, incluso entre las [familias plenas](CASILLAS.md).
La afirmación sigue siendo válida al fijar más bits, resolviendo
de nuevo la congruencia. Una vez elegida una cifra ternaria, repetir
el mismo test no introduce otra condición independiente.

Lean comprueba los cinco restos y las cinco identidades siguientes.
Para una fila se tiene \(T^k b=3a+1\), \(w_k(b)=3+e\) y
\(2^k\le9\cdot3^e\).

| \(x\bmod9\) | \(a\) | \(b\) | \(k\) | \(e\) |
|---:|---:|---:|---:|---:|
| 0 | 1845 | 1727 | 11 | 5 |
| 1 | 18145 | 15103 | 14 | 7 |
| 3 | 273 | 191 | 9 | 4 |
| 6 | 11994 | 9983 | 14 | 7 |
| 7 | 592 | 415 | 9 | 4 |

Para \(x=a+9\cdot3^e n\), tomar \(m=b+2^k n\).
Entonces \(0<m<x\) y \(T^k m=3x+1\). Como \(x\) es impar,
un paso más da la reunión. Para elegir \(n\) basta resolver la
congruencia sobre el parámetro libre, pues tras dividir por 9 queda
el coeficiente invertible \(2^{16+h}\) módulo \(3^e\).
[CincoClases](lean/CincoClases.lean) prueba `uniforme` sin depender
del recuento de doce cifras.

## Añadir doce cifras a los 373 bits

La condición siguiente pide una visita a \(Y=T^{16}x\). Extiende el
[paso ternario](../zorro20261213/PASO_TERNARIO.md) y la combina con
la criba a fecha 389. Para \(0\le a\le A\), se acepta una clase
\(t=t_0+3^a l,\ 0\le t_0<3^a\), cuando se ha construido un socio
\(z+C l\) a partir de una inversión de \(Y\) en \(k\) pasos y peso
\(v\). Con \(W=w_{16}(r)\), se verifica
\[
 0<z<P_r(t_0),\qquad C=2^k3^{W+2+a-v},\qquad
 v\le W+2+a,\qquad C\le589824\cdot 3^a .
\]
La criba acredita toda la clase para \(l\ge0\). Se contabiliza la
unión de las clases aceptadas. Los dos controles dan los mismos
[13 recuentos por padre](evidencia/76.csv) y el mismo
[cruce con F4-57](evidencia/76_total.csv).

| Cifras adicionales \(A\) | Clases por padre | Padres con ganancia | Mínimo recuperado por padre | Máximo |
|---:|---:|---:|---:|---:|
| 2 | 9 | 2720 | 0 | 1 |
| 4 | 81 | 6796 | 0 | 12 |
| 5 | 243 | 6798 | 0 | 48 |
| 7 | 2187 | 6800 | 1 | 474 |
| 10 | 59049 | 6800 | 114 | 14284 |
| 12 | 531441 | 6800 | 1337 | 132408 |

Para un padre con \(S_r\) clases de \(t\) módulo \(2^{373}\) aún sin
decidir y \(U_r\) clases acreditadas módulo \(3^A\), el resto exacto
del filtro combinado es
\[
 \frac{S_r(3^A-U_r)}{2^{373}3^A}.
\]
Cada par de residuos corresponde a una clase por el teorema chino del
resto. La igualdad se refiere a la unión de estas dos pruebas. En el
piloto \(r=212383\) se elimina \(108682/531441\) del resto.
Los padres 65535 y 360447 coinciden en el mínimo de \(U_r=1337\)
con doce cifras. El primero tiene peso inicial 16 y el segundo 15.
Sólo el padre 65535 da el máximo del resto combinado.
El máximo del resto pasa de 0,787946584 a 0,785964267 por millón,
redondeando hacia arriba. Queda garantizado más del **99,9999214 %**
dentro de cada padre. Dando el mismo peso a cada padre quedan
0,042162966 por millón, con igual convenio de redondeo.

## Programas

En [C++](control/digitosPadres.cpp) se invierte un paso cada vez.
Para el impar, si la pendiente actual ya es unidad módulo 3, se fija
la única cifra que permite \((2y-1)/3\). En otro caso la posibilidad
ya está decidida. La condición de pendiente exige
\(k\le16+\lfloor\log_2 3^{A+2}\rfloor\). Para la poda se concede la
máxima ganancia posible en los pasos restantes. Se mantiene \(0<z<C\)
porque \(r<9\cdot2^{16}\) y cada inversión lo preserva. Si se decide
seguir, la prueba de poda da \(C\le589824\cdot3^{12}(3/2)^{30}\).
Incluso \(6C\) cabe en 64 bits. La comparación para podar se hace
en 128 bits.

El [segundo control](control/digitosPadres.py) agrupa las inversiones
pares antes del siguiente impar. Mantiene \(2^kY-b\) como numerador
del visitante. Tras \(g\) pares y un impar se sustituye \(b\) por
\(2^{g+1}b+3^v\). Se obtiene la clase directamente mediante la
congruencia módulo \(3^{v+1}\). Un visitante que empieza por par
puede sustituirse por su mitad antes de esos pasos. Se verifican
también las trayectorias físicas en seis padres.
La primera cuenta marca las extensiones y la segunda resta los
prefijos anteriores. Para reproducir ambas desde esta carpeta se
ejecuta `bash control/comprobarFechas.sh ternarias`.
[Axiomas](evidencia/fechaAxiomas.txt) · [Entorno](FECHA_COMUN.md#reproducción).
