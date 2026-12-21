# Vicuñas y Perdices · Todas las fechas en una sola ley de cifras

F4-89 · 19 de diciembre de 2026 · [Estado](ESTADO.md) ·
[Combinación finita](EXPONENTES.md) · [El sumando y la primera visita](AFIN.md)

**Demostración escrita.** Usamos positivos, con \(T(x)=x/2\) si \(x\)
es par y \(T(x)=(3x+1)/2\) si es impar. Se continúa tras 1. El peso
\(w_j(x)\) es el número de impares de las primeras \(j\) entradas,
sin contar el destino. Poner
\[
 y_h=T^h m,\qquad G_j(x)=3^{w_j(x)}2^{-j},\qquad
 Q_j(x)=\frac{xG_j(x)}{T^j x}=
 \prod_{\substack{0\le i<j\\ T^ix\ {\rm impar}}}
 \frac{3T^i x}{3T^i x+1}.
\]
Para una palabra \(\omega\) de \(D\ge0\) paridades se escribe
\(F_\omega(u)=G_\omega u+c_\omega\), con
\(G_\omega=3^{W_\omega}2^{-D}\), \(W_\omega\) el número de impares,
\(c_\omega\ge0\). Se aplican las fórmulas de las ramas indicadas sin
examinar la paridad de \(u\). Una palabra **legal** en el destino
\(z\in\mathbb Z_3\) tiene \(F_\omega^{-1}(z)\in\mathbb Z_3\).
Es una clase módulo \(3^{W_\omega}\). La integridad del inverso total
implica la de todos los sitios intermedios por las fórmulas directas.
En un destino entero positivo, los predecesores legales son enteros
positivos con las paridades indicadas. En efecto se retrocede con
\(2z\) o con \((2z-1)/3\) cuando \(z\equiv2\bmod3\).

Tomar **una sola** \(Z\) uniforme de Haar en \(\mathbb Z_3\).
En la fila \(B\ge1\) observar simultáneamente todos los destinos
\[
                    Y_{h,B}=y_h+3^{w_h(m)+B}2^{-h} Z .
\]
La potencia inversa de dos está en \(\mathbb Z_3\).
Hasta cualquier reloj \(H\), las \(T^h(m+2^H3^B t)\) dan esas mismas
fórmulas con \(Z=2^Ht\). En cada plazo de palabras bastan clases
completas de \(t\) módulo una potencia de tres.

## Estabilidad simultánea

Fijados \(m>0,\ \epsilon>0\), comparar, para **cada** \(h\ge0\),
las listas de palabras legales en \(Y_{h,B}\) y en \(y_h\) que
satisfacen \(G_\omega\ge\epsilon y_h\). La probabilidad de que
**alguna** lista difiera tiende a cero cuando \(B\to\infty\).
Si la trayectoria de \(m\) es inyectiva, esas probabilidades son
sumables en \(B\), y casi seguramente hay igualdad definitiva de todas
las listas. Se incluye el reloj cero y no hay cota en \(D\).

Se puede elegir \(\epsilon\) para conservar en particular todos los
máximos. Para una órbita que acaba en un ciclo basta
\(1/\max_h y_h\), por la identidad. En una órbita inyectiva
\(Q_\infty(m)>0\) por la suma de recíprocos de [Regresos](REGRESOS.md).
La palabra desde \(m\) permite tomar \(\epsilon=Q_\infty(m)/m\).
A destino entero las listas son finitas. En efecto, sólo intervienen
orígenes \(r\le1/\epsilon\) y, si repiten un destino, el precio se
multiplica por un número estrictamente menor que uno en cada vuelta.

### Prueba

Una raíz ternaria uniforme \(U\) satisface
\[
  \Pr\{\exists\omega\text{ legal en }U,\ G_\omega\ge a\}
              \le\min(1,a^{-2})\quad(a>0).                       \tag{1}
\]
En el primer cruce al leer desde el destino, los prefijos son
incomparables. Asignar a par e impar probabilidades auxiliares \(1/4\)
y \(3/4\). La masa de la palabra es \(3^{-W_\omega}G_\omega^2\)
y su clase legal mide \(3^{-W_\omega}\). Sumar y pasar al límite
prueba (1). Basta también [la cota finita](lean/CuentaRamas.lean).

Poner \(k=w_h(m)+B\). Hasta \(W_\omega\le k\) la legalidad coincide.
En los destinos enteros \(y_h\) no hay palabras de la lista con
\(W_\omega>k\) para \(B\) suficientemente grande, uniformemente en \(h\).
Para una trayectoria que acaba en ciclo hay finitos destinos y listas.
En el caso inyectivo hay finitos orígenes \(r\le1/\epsilon\) y para
uno dado la diferencia \(W_\omega-w_h(m)\) es única, pues dos citas
se prolongan hasta la misma fecha del origen.

Considerar ahora una palabra legal en \(Y_{h,B}\) con \(W_\omega>k\).
Cortar en el primero de los últimos \(k\) impares. El sufijo de
longitud \(L\) es legal en \(y_h\), y da un impar \(r>0\) con
\[
 T^Lr=T^h m,\qquad w_L(r)=w_h(m)+B .
\]
El resto es legal en \(r+2^{L-h}Z\). Si el precio total alcanza
\(\epsilon y_h\), el precio de ese resto alcanza
\(\epsilon r/Q_L(r)\). Para \(m,B,r\) fijos, el desfase \(L-h\) es
único incluso en un ciclo por
[la identidad de desfase](lean/CitasProporcionales.lean). Por (1),
si \(E_B\) designa la existencia de al menos una de estas palabras,
\[
 \Pr(E_B)\le\sum_{r\ {\rm impar}}
 \min\left(1,\frac{q_B(r)^2}{\epsilon^2 r^2}\right),
 \qquad
 q_B(r)=\sup_{h,L\ {\rm anteriores}} Q_L(r),                     \tag{2}
\]
con cero para el conjunto vacío. La unión sobre todos los \(h\)
ya está incluida. No se suponen independientes las raíces trasladadas.

Si \(m\) tiene ruta inyectiva, cada \(r\) aparece para un solo \(B\)
a lo sumo. Así
\[
 \sum_{B\ge1}\Pr(E_B)
 \le\sum_{r\ {\rm impar}}\min(1,(\epsilon r)^{-2})
 \le 1+1/\epsilon .
\]
La última suma se compara, tras el primer término, con la mitad de
la integral en los reales positivos. En el otro caso, todo \(r\)
que llegue a la ruta entra en el mismo ciclo. Para \(r\) fijo,
\(Q_L(r)\to0\) y \(L\ge B\). La convergencia dominada en (2)
da el límite cero. Este argumento no establece sumabilidad sobre
\(B\) en el caso cíclico cuando se permiten todas las fechas \(h\).
[La prueba afín](AFIN.md) introduce un recorte que sí da sumabilidad
en ambos casos.
## La cobertura ordinaria con socio de reloj libre

En \(n=m+2^H3^B t,\ t\ge0\) tomar la densidad natural relativa
\(d_{B,H}(m)\) de los que admiten un \(0<M<n\) con
\(T^D M=T^h n\), algún \(h\le H\) y cualquier \(D\ge0\).
Sea \(d_B^*(m)=\sup_H d_{B,H}(m)\).

* Si \(m\) tiene un competidor de mayor precio en alguna reunión, o
  de igual precio con origen menor, \(d_B^*(m)=1\) para todo \(B\)
  suficientemente grande. El competidor puede ser el mismo origen
  con otra fecha. Esto incluye toda órbita que entra en ciclo.
* En caso contrario \(m\) es el [permanente](../zorro20261213/victus3_20261218/PERMANENCIA.md)
  de una clase inyectiva. Entonces
  \[
              \sum_{B\ge1}d_B^*(m)\le1+m/Q_\infty(m).            \tag{3}
  \]
  Por [Regresos](REGRESOS.md), el lado derecho es a lo sumo
  \(m+O(1+m^\beta/(1+\log m)^{3/2})\). En efecto si \(\ell\) es el
  mínimo físico de la clase, \(m/Q_\infty(m)\le\ell/Q_\infty(\ell)\).
  Dividir en la cita la misma altura corregida del destino por los
  dos precios. La función \(x/Q_\infty(x)\) se multiplica por el
  precio de cada tramo. Aplicar el control de recíprocos desde \(\ell\)
  y usar que \(x^\beta/(1+\log x)^{3/2}\) es creciente para \(x\) grande.

### Justificación de la densidad y del límite en el reloj

Para plazos fijos \(H,J\) hay finitas palabras de longitud \(D\le J\).
En una legal en el destino, el visitante tiene valor
\[
 M=F_\omega^{-1}(y_h)+\frac{G_h(m)}{G_\omega}(n-m).
\]
Para \(t\) grande es menor que \(n\) exactamente si
\(G_\omega>G_h(m)\) o hay empate y \(F_\omega^{-1}(y_h)<m\).
Así el recuento es una unión de clases ternarias, salvo una lista finita
de entradas. La ley de \(Z\) da la densidad. La misma fórmula con \(H\)
creciente conserva los eventos previos en la misma variable \(Z\).

La cola en \(D\) se retira como en
[Toda la espera del socio](SOCIOS_LIBRES.md#1-una-cota-uniforme-para-las-llegadas-muy-tardías).
Damos los cambios necesarios. Fijos \(m,B,H\), en la octava
\(2^l\le n<2^{l+1}\) los destinos para cada \(h\le H\) son distintos
y están entre \(2^{l-H}\) y \(C_H2^l\), por ejemplo con
\(C_H=2\cdot3^H\). Para \(D\le l+1\), un visitante \(M<n\) que llegue
ahí exige \(3^{w_D(M)}>2^{D-1-H}\). Se usa
\(T^D M<3^{w_D(M)}2^{l+1-D}\). Para \(D\) mayor que una constante
según \(H\), exige \(w_D(M)>3D/5\). Hay a lo sumo \(2^{l+1-D/36}\)
candidatos a ese \(D\).

Para \(D\ge l+1\) en conjunto se parte de
\(A=T^{l+1}([1,2^{l+1}))\), de tamaño \(O(2^{35l/36})\).
En su recorrido hay \(O_H((1+l)2^{35l/36})\) destinos bajo
\(C_H2^l\) por el argumento de pérdida de cardinalidad de la nota
citada. Para cada \(h\) basta contar esos destinos una vez.
Se divide por \(2^l/(2^H3^B)+O(1)\), se suman octavas usando la
cota absoluta completa también en la última y se obtiene una densidad
superior \(O_{B,H}(2^{-J/36})\) para la cola desde \(D\ge J\) con
\(J\) grande. Esto legitima el paso al reloj ilimitado del visitante.
El reloj del origen se amplía **después** de tomar la densidad.

Si hay una mejora real para \(m\), basta una palabra, estable para todo
\(B\) desde su peso. Para una ruta eventualmente periódica, el sitio
de primera entrada al ciclo, con tiempo cero desde él mismo, mejora
la llegada del origen tras suficientes vueltas. Si no hay mejora,
ninguna de las palabras contabilizadas puede tener \(W_\omega\le k\).
Se aplica (2) con \(\epsilon=Q_\infty(m)/m\) y se obtiene (3).

## Una comparación que detecta también mínimos cíclicos

Si se pide en cambio \(D\ge1,\ y_h\ge2,\ M y_h<m T^h n\) con \(m\ge3\),
se tiene automáticamente \(M<n\) por \(mT^h n\le y_h n\).
Existe la misma densidad con el mismo orden de límites. El test estable
a palabra fija pide \(G_\omega>y_h/m\) o igualdad con \(c_\omega>0\).
Si \(m\) es mínimo físico de clase, es impar y cualquier visitante
entero del centro parte de \(r\ge m\). Su precio es a lo sumo
\(y_h/r\), estrictamente menor que \(y_h/m\) incluso para \(r=m\)
porque el primer paso es impar. Por (2) el supremo de la densidad
tiende a cero con \(B\), **también si la clase contiene un ciclo**.
Si \(m\) llega a 1, usar \(y_h=2\) y \(D=1\) para tener cobertura
completa en cada \(B\), como en [Mayoría](MAYORIA.md).

Por la existencia de un mínimo físico en toda clase, basta pedir para
cada origen pendiente que el límite superior en \(B\) sea positivo.
El caso general de recuperar la cita física de un \(m\) que puede
pertenecer a cualquier clase, con el sumando exacto, se estudia en
[Comparación afín](AFIN.md). Estos criterios conservan el problema
de obtener la cota inferior en todos los orígenes.
