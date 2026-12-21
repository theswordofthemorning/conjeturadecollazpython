# Vicuñas y Perdices · Una sola cuenta para varias potencias de tres

F4-87 y F4-88 · 19 de diciembre de 2026 ·
[Estado](ESTADO.md) · [Prueba de una mayoría](MAYORIA.md)

## Enunciado

Se mantienen el mapa, las dos fechas, el intervalo y los índices de
[la prueba de mayoría](MAYORIA.md). Para cada \(B\) del bloque
\(1,\ldots,R\), se usa \(n=m+2^H3^B t\). Se cuenta por parejas
\((B,t)\). Un parámetro de una fila no borra otro de otra fila,
ni siquiera si ambos dan el mismo entero \(n\).

Con \(K=\lfloor(m-1)/2\rfloor\), cambiar el límite del socio a
\[
     q_R=\lfloor\sqrt{18KR}\rfloor,\qquad
     3 M\, T^h m<q_R\, T^h n .
\]
Siguen vigentes los otros requisitos de (1) en [Mayoría](MAYORIA.md).
En particular los plazos \(H,J\) son comunes a las \(R\) filas y
\(A=3^{H+J+1}(m+1),\ N=3^J\).

Para cada una de las dos filas de la tabla, Collatz equivale a que
**para cada** \(m\ge X\) en los 6800 padres haya \(H\ge0,\ J\ge1\)
con **más de \(RN/2\)** parejas que cumplan la prueba.

| \(X\) | \(R\) | Alcance de la comprobación |
|---:|---:|---|
| 589824 | 2301 | [`LeyConjunta.corta`](lean/LeyConjunta.lean) |
| 1236950581248 | 10781274 | [`LeyConjunta.larga`](lean/LeyConjunta.lean) con [`DescensosPadres.cubre`](lean/PlazoPadres.lean) |

La segunda premisa se respalda por los [dos cálculos externos de F4-70](CASILLAS.md#un-plazo-común-para-los-primeros-21-bits-en-los-6800-padres).
La primera versión prescinde de ese panel. El orden del tamaño
permitido del socio aumenta por un factor \(\sqrt R\) respecto a
una sola fila. Esto **no prueba** que se consiga tal mayoría.
Tampoco se requiere, en la dirección difícil, que cada fila
individual supere la mitad.

## Compartir un centro entre dos exponentes

Escribir \(y_h=T^h m\). Un centro impar \(r\) que paga por un
término de la fila \(B\) tiene
\[
 T^L r=y_h,\qquad w_L(r)=w_h(m)+B .
\]
Supongamos que se repite el centro para \(B'>B\) en \(h',L'\).
Los pasos \(L+h'\) y \(L'+h\) desde \(r\) dan el mismo
\(T^{h+h'}m\). El segundo tiene \(B'-B>0\) impares más, así que
está estrictamente después del primero. Hay una vuelta de longitud
positiva en \(T^{h+h'}m\) con **exactamente \(B'-B\)** impares.

Por tanto, si toda vuelta en el recorrido de \(m\) tiene al menos
\(R\) pasos impares, los exponentes del bloque son disjuntos en los
centros. Para una trayectoria inyectiva vale la disjunción en
cualquier conjunto finito de exponentes positivos. No se imponen
restricciones a las repeticiones dentro de las progresiones auxiliares.

Sea \(C_B\) el número de aciertos en la fila \(B\). El coste de cada
impar en el paso 3 de [Mayoría](MAYORIA.md) se suma una sola vez en
todo el bloque. Bajo el piso (2) de esa nota y la disjunción, la
[cuenta formal de `PesosDistintos.conjunto`](lean/PesosDistintos.lean) da
\[
               4P^2 K\sum_B C_B\le Q^2 N .                    \tag{1}
\]
El lado derecho es independiente del número de filas. Si \(m\) es
un mínimo de su clase, en cada cita el otro origen es al menos \(m\),
luego se satisface el piso. Para \(R+2\le m\), \(P=3,\ Q=q_R\),
se cumple \(4\le Q<P(2K+1)\) y \(Q^2\le18KR\). Por (1) se tiene
\(\sum_B C_B\le RN/2\). La mayoría queda descartada para un mínimo
distinto de 1 siempre que las vueltas tengan la longitud requerida.
Si se llega a 1, el testigo en el paso por 2 sirve a la vez para
todos los \(B\).

## Cuántos impares cuesta una vuelta

Para un mínimo \(m>1\) con \(m\ge X\), todos los sitios de su
recorrido son al menos \(X\). En una vuelta desde un sitio positivo,
de longitud \(n\) y \(w\) impares, \(w>0\). El aditivo de la vuelta
es estrictamente positivo. Acotar cada factor impar \(3+1/x\)
por \(3+1/X\) da
\[
           3^w<2^n,\qquad 2^n X^w\le (3X+1)^w .
\]
Tomar enteros positivos \(a,b,c,d\) con
\[
 2^a<3^b,\qquad (3X+1)^d<2^c X^d,\qquad bc-ad=1 .
\]
Así \(bn-aw\) y \(cw-dn\) son enteros positivos. En consecuencia
\[
 w=d(bn-aw)+b(cw-dn)\ge b+d .
\]
Esto sólo da un piso para \(w\). No construye un ciclo.

| \(X\) | \(a/b\) | \(c/d\) | \(b+d\) |
|---:|---:|---:|---:|
| 589824 | 1054/665 | 2593/1636 | 2301 |
| 1236950581248 | 16785921/10590737 | 301994/190537 | 10781274 |

[`SeparacionPesos`](lean/SeparacionPesos.lean) comprueba las potencias
enteras por el núcleo. El segundo \(X\) sale de
\(589824\cdot 2^{21}\). Un mínimo por debajo de ese límite y mayor
que 1 estaría en el panel y la caída comprobada en él lo impediría.
Como contraste, [F4-87](control/distancias.py) busca los vecinos
sin calcular esas potencias. Para \(z=2,3,3+1/X\) y
\(r=(z-1)/(z+1)\) usa los primeros 64 términos de
\(2\sum_{j\ge0}r^{2j+1}/(2j+1)=\log z\). La cola es a lo sumo
\(2r^{129}/(129(1-r^2))\). Se emplean fracciones para todas las
comparaciones y se comprueba que la fracción mediatriz ya entra
en la ventana. [Tabla](evidencia/87.csv) ·
[Reproducción y axiomas](MAYORIA.md#reproducción).

## Límite de una lectura estadística

Para \(B\ge J\) cualquier socio del panel tiene como máximo
\(J\le B+w_h(m)\) impares. Se está en el primer caso del paso 2
de [Mayoría](MAYORIA.md), donde se retira toda la traslación. Un
acierto da directamente un \(r\) con \(3r\le q_R\). Si \(J-1\le R/2\)
y hay mayoría conjunta, al menos un acierto debe ser de ese tipo.
La mayoría es especialmente interesante cuando el visitante
puede consumir más cifras que las fijadas por la fila. Permitir
todo su reloj lleva a [Estabilidad](ESTABILIDAD.md).
