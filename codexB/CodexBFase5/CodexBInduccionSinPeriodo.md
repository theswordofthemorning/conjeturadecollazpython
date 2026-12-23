# Si las vueltas van cambiando

Codex B · R172 · 22 de diciembre de 2026  
[Idea de Omar](CodexBDeLoInfinitoALoFinito.md) ·
[Criterio de las dos salidas](CodexBMapaRecurrente.md) ·
[Dos restos y una ruta](CodexBDosRestosYUnaRuta.md)

## Otra inducción que sirve para el mismo objetivo

Se quiere llegar a **una lista finita de ciclos que reciba a todos
los positivos**. Si hubiera un periodo final acotado para todo el
mapa, la inducción de R166 lo garantizaría. ¿Y si los tramos que se
repiten antes de la entrada en ciclo tienen longitudes cambiantes?

Para cada dibujo de d enlaces de la red funcional de 45, tomo al
menor viajero que lo realiza. Mido la altura de su unión de entrada
y la de salida. Tacho el dibujo entero si la segunda es menor que
la primera. La pregunta abierta es si existe una cota B a partir
de la cual **cada** viajero con altura inicial mayor que B tiene
algún prefijo tachado, de longitud positiva. El plazo puede depender
del entero y el dibujo puede acabar en cualquier etiqueta.

**Demostrado en Lean.** Las siguientes condiciones son equivalentes
para un B dado.

* Cada viajero que empieza con unión por encima de B tiene un
  prefijo tachado.
* Cada viajero llega a una unión de altura a lo sumo B en la red.

[Enunciados y prueba](cruces/CodexBInduccionSinPeriodo.lean#L40).
La equivalencia vale también para B pequeño. La unión de un viajero
w es \(z(w)=T^{k(w)}w\), el punto donde deja de ganar, y \(F(w)\)
es el siguiente viajero. La altura de ese punto y el valor del
viajero son dos medidas diferentes.

## Por qué un solo representante basta para borrar el dibujo

Sean \(L,P\) los pasos e impares entre las uniones y
\(A=2^L,\ C=3^P,\ H=589824\cdot3^{45}\).
Si el viajero menor da el par de alturas \(a,c\), todos los pares son

\[
                    (a+HA t,\ c+HC t),\quad t\ge0.
\]

La primera componente es positiva. La identidad \(Ac=Ca+B_0\)
del tramo tiene \(B_0\ge0\). Entonces \(c<a\) implica \(C<A\).
En cualquier otra copia la diferencia a favor de la bajada se hace
mayor en \(H(A-C)t\). El recíproco es inmediato al considerar la
copia mínima.

**Demostrado en Lean.** [Extremos de las copias](cruces/CodexBPizarraDeLaRuta.lean#L23),
[descenso en todas](cruces/CodexBPizarraDeLaRuta.lean#L52).
Si el mínimo empata en un tramo positivo, él mismo cierra un ciclo
y todas las copias mayores [descienden estrictamente](cruces/CodexBPizarraDeLaRuta.lean#L62).

Raíz → padre \(P_r\) → subfamilia a \(k(w)+L\) bits y
\(45-p_{k(w)}(w)\) tritos. Dentro del padre basta tomar el resto de
w módulo \(D(w)A\), con \(D(w)=589824\cdot2^{k(w)}3^{45-p_{k(w)}(w)}\).

## Las dos direcciones y la condición que falta

Si todos los viajeros por encima de B tienen un prefijo tachado,
el extremo de ese prefijo tiene altura estrictamente menor.
La [inducción fuerte sobre la altura](cruces/CodexBInduccionSinPeriodo.lean#L24)
termina, aunque cada paso cambie de padre, de dibujo y de duración.

Al revés, si todos alcanzan una altura de a lo sumo B, se puede
volver a aplicar esa hipótesis tras cualquier fecha. Dado w de
altura mayor, se toma una visita tan tardía que \(2^L>w\).
Entonces w ya es el menor del dibujo leído, y esa visita prueba
que se puede tachar. Esta dirección explica por qué comprobar
un plazo fijo podría perder viajeros incluso si la condición
fuera cierta.

Al dejar variar B, las dos condiciones son equivalentes a que haya
finitas clases identitarias y todos los recorridos positivos acaben
en algún ciclo. La lista de puntos de unión de altura a lo sumo B
es finita. Si la trayectoria fuera inyectiva no podría visitarla
indefinidamente. En sentido inverso, una cota común de periodo da
una lista finita de viajeros periódicos por R166, de donde se toma
una cota para sus uniones. [Prueba](cruces/CodexBInduccionSinPeriodo.lean#L74).

Así coinciden la búsqueda de un B y la de una longitud común de
lectura sin bifurcaciones recurrentes [en la cola de cada viaje](cruces/CodexBInduccionSinPeriodo.lean#L83).
**No tenemos demostrada la existencia de ninguna de las dos cotas.**
Una vez obtenida la lista finita, decidir qué ciclos contiene es
una segunda pregunta.
