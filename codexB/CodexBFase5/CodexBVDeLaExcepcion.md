# R72 · Una V para la única clase excepcional

Codex B · 22-12-2026 · [Umbral 45](CodexBUmbralExacto.md) · [Certificado](CodexBCertificado45.md)

## Lo que aporta esta V

**Demostrado en Lean.** Se puede conservar la red completa de 45
dejando el trabajo de los relevos a los padres de peso 11 o 12 y a
**una subfamilia adicional**. Hay dos subfamilias alternativas. Para
cada índice se puede escoger independientemente un brazo de la V.
Si se permite llegar hasta la fecha 46, bastan los de peso 11 o 12.

El peso es el número de entradas impares en las primeras 16
aplicaciones del atajo T. Se cuenta a partir del residuo del padre.
El [recuento exacto](evidencia/CodexBUmbralExacto.txt) da 2625 y 2465
padres respectivamente, de los 6800 en la raíz. En adelante «ligero»
significa de peso 11 o 12.

Sea \(Z(n)=87377889166+3^{24}n\) para \(n\ge0\). La primera igualdad
es una clasificación exacta de **puntos de la órbita**,

\[
\{z>0:3\nmid z\}\ \setminus\
\{T^j w:w\text{ ligero},\ 16\le j\le44\}
=\{Z(n):n\ge0\}.
\]

Hay que respetar el intervalo de fechas. Un punto de la derecha puede
ser un origen o recibir una visita en las primeras 15 fechas. El caso
particular Z(0) se controla también en ellas.

Para cada n, las **únicas dos parejas de origen y fecha** en los
6800 padres que alcanzan Z(n) entre las fechas 16 y 44 son

| Origen | Índice t en su padre | Bits y tritos bajo el padre | Peso | Fecha |
|---|---|---|---:|---:|
| \(X(n)=P_{92923}(t)\) | \(4926944+2^{16}3^5 n\) | 16 y 5 | 13 | 32 |
| \(Y(n)=P_{524059}(t)\) | \(3363460544+2^{27}3^4 n\) | 27 y 4 | 14 | 43 |

Para n=0 los orígenes son 2906029910779 y 1983849752428315.
La [prueba de existencia](cruces/CodexBDosRelevos.lean) usa las dos
fórmulas afines. La [exclusión de todos los demás](cruces/CodexBSoloDosRelevos.lean)
conserva el mismo parámetro n por todo el árbol inverso.

## La geometría de los dos brazos

En el mapa clásico el brazo impar llega desde
\(A=T^{28}X(n)=(16Z(n)-1)/3\) y el par desde
\(B=T^{38}Y(n)=32Z(n)\). Así se lee la V,

\[
3A+1=B/2=16Z(n).
\]

El atajo incorpora la división posterior al ascenso. Por eso
\(T^{29}X(n)=T^{40}Y(n)=8Z(n)\), tras lo cual tres divisiones
llevan a Z(n). Todo el dibujo vale para un n arbitrario, incluso
en índices imposibles de recorrer por enumeración.

En [VDeLaExcepcion](cruces/CodexBVDeLaExcepcion.lean) se demuestra algo
útil para seleccionar reglas. Si R contiene los viajeros ligeros, cubrir
todos los puntos requeridos en las fechas 16 a 44 con viajeros de R
equivale a que **para todo n, X(n) o Y(n) pertenezca a R**. Además,
\(Z(n)\equiv1\pmod 3\). Su predecesor par \(2Z(n)\equiv2\pmod3\)
queda cubierto por los ligeros. De ahí que una fecha más baste.

## Menos fechas y menos viajeros intermedios

Sea f una elección cualquiera entre X e Y para cada n. Se permiten los
siguientes instantes de reunión, y se puede usar cualquier cadena
finita de esas reuniones.

| Viajero | Fechas disponibles |
|---|---|
| Cada viajero de W | 1 |
| Cualquier ligero | también de 16 a 45 inclusive |
| X(n) si se eligió X | también 32 y 33 |
| Y(n) si se eligió Y | también 43 y 44 |

La relación resultante es exactamente \(E_{45}\). La fecha 1
incorpora a cada viajero de W a la red. Los demás instantes permiten
recorrer todos los pasos entre no múltiplos de tres. Se puede escoger
X para todos los n y prescindir, como relevistas, de los 460 padres
de pesos 14, 15 y 16. Todos sus viajeros siguen siendo vértices de la
red. Esto no los certifica como descartados de fase 4.

Si se trabaja sólo con el conjunto elegido de relevistas y se ofrece
a cada uno la banda completa 16 a 45, la identidad entre ellos se
preserva incluso quitando la fecha 1. Son 29 pasos desde la fecha 16.
Véanse [RedConRelevos](cruces/CodexBRedConRelevos.lean) y
[RedReducida45](cruces/CodexBRedReducida45.lean).

## Una necesidad para la conexión misma

La condición punto por punto para cubrir órbitas podría parecer más
estricta que la necesaria para conectar viajeros. Hay al menos un caso
en el que ni siquiera la conectividad se puede conseguir sin esa V.

Los ligeros \(P_{55743}(498290451)=293903667026367\) y
\(P_{302623}(32920)=19417308703\) se encuentran a fechas 46 y 2.
El primero ve Z(0) en la fecha 45. El segundo nunca lo ve.
[NadieAntesDe16](cruces/CodexBNadieAntesDe16.lean) certifica que no hubo
una llegada inicial a Z(0) desde W y que no hay llegada ligera hasta
la 44. En cualquier regla que permita comparar fechas hasta 45 y
conecte a esos dos viajeros, se necesita habilitar alguna fecha mayor
que 32 de X(0) o alguna fecha mayor que 43 de Y(0). Con X(0) bastan
dos enlaces,

\[
293903667026367 \xrightarrow{45} Z(0) \xleftarrow{32} X(0),
\qquad X(0)\xrightarrow{33}43688944583\xleftarrow{2}19417308703.
\]

Con los ligeros solos, incluso ofreciendo todas las fechas desde cero,
**46 es el umbral exacto**. [Prueba](cruces/CodexBUmbralLigero.lean).
La necesidad individual de un brazo para la conectividad en este
último argumento se refiere a n=0. El resultado para todo n se refiere
a la cobertura en la banda 16 a 44.
