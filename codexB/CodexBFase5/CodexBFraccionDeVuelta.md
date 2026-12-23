# R46 · Qué se tacha al volver al mismo padre

Codex B · 21 de diciembre de 2026 · [Inicio](README.md) · [Reglas de 28, 14 y 15 bits](CodexBVeintiocho.md) · [Pruebas](CodexBPruebas.md)

**El ejemplo de la pizarra de Omar.** En el padre 159 se encuentran
por primera vez dos viajeros
\[
 x=82\,747\,490\,697\,375,\qquad
 y=119\,425\,629\,487\,263.
\]
La V común es \(358\,276\,888\,461\,790\). El primero llega en
47 pasos clásicos. El segundo llega en uno. Para ver la cancelación
escribimos \(P_{159}(t)=159+589824t\) y usamos
\[
 L(t)=118985033t+32950.
\]

| Viajero | t | \(L(t)\) |
|---|---:|---:|
| x | 140291834 | \(62\,184\,887\cdot2^{28}\) |
| y | 202476721 | \(62\,184\,887\cdot3^{18}\) |

Avanzar cambia el bloque \(2^{28}\) por \(3^{18}\). Al quitar
los bloques completos queda el mismo entero. El ejemplo tiene
un solo bloque en total. En esa regla los dos viajeros forman una
cadena de dos elementos. En la clase completa de Collatz podrían
tener otros compañeros.

**Demostrado en Lean.** [Cuenta cerrada del 159](cruces/CodexBPizarra159.lean)
en `entera`, `factor`, `pareja` y `primera`. La igualdad vale fila
por fila en dos subfamilias infinitas. En el árbol, raíz → padre
159 → 28 bits y 0 tritos en x, 0 bits y 18 tritos en y.

## Una fórmula para todas las listas cerradas

Fijar una lista no vacía de enlaces que termine en el mismo padre
r por el que se empezó. Volver al padre significa repetir su
etiqueta. Los enteros de la fila aumentan estrictamente.

Elegir la regla y fijar la lista. Sean b los bits totales y h los
tritos totales. Definir \(A=2^b,\ B=3^h\). Por [R45](CodexBVeintiocho.md)
existe una única pareja de restos \(u<A,\ v<B\) tal que **el
enlace de toda la lista** se escribe en el índice del padre como
\[
 t=u+A n\quad\longrightarrow\quad t'=v+B n,\qquad n\ge0.
\]
Se cumple \(1<A<B,\ \gcd(A,B)=1,\ Bu<Av\).
El cambio de variable es
\[
 L(t)=(B-A)t+Av-Bu>0,\qquad
 \boxed{A\,L(t')=B\,L(t)}.
\]
La igualdad de la caja es también suficiente para que exista el
enlace entre los dos índices. Para avanzar k veces la igualdad
correspondiente es \(A^k L(t')=B^k L(t)\).

[Índice y divisibilidad](cruces/CodexBIndiceDeVuelta.lean) ·
[Iteración exacta](cruces/CodexBCuentaDeVueltas.lean) ·
[Aplicación a listas](cruces/CodexBListaRepetida.lean).

## El dato que identifica toda la cadena

Descomponer
\[
 L(t)=A^i B^j D,\qquad A\nmid D,\qquad B\nmid D.
\]
Un factor primo de A o B puede seguir en D. Sólo se tachan
bloques completos. Son posibles exactamente i vueltas hacia
adelante y j hacia atrás. **El par \((i+j,D)\) identifica la cadena**
para la lista y regla fijadas. Dos índices tienen el mismo par si y
sólo si se puede llegar de uno al otro con copias de la lista
en algún sentido. Hay exactamente \(i+j+1\) viajeros en el padre
de corte de esa cadena, uno por posición. La posición cero queda
como única candidata a mínimo dentro de la cadena.

**Demostrado en Lean.** [Existencia y unicidad de la descomposición](cruces/CodexBFactorDeVuelta.lean)
· [Criterio completo y posición única](cruces/CodexBTachaVuelta.lean)
en `criterio` y `posicion`.

## Una distinción sobre el infinito

* Un t fijo permite una cantidad finita de copias de esa lista.
  Cada vuelta hacia adelante consume un factor entero \(2^b\).
  El factor que se añade es impar. Nunca repone un 2.
* Para **cualquier** par de cantidades finitas i, j hay infinitos
  t que permiten exactamente i y j. Para permitir al menos esas
  cantidades basta y hace falta \(A^i B^j\mid L(t)\).
  Esto selecciona una única subfamilia a bi bits y hj tritos
  bajo el padre r. Para fijar las cantidades exactas, una
  subfamilia suficiente está a \(b(i+1)\) bits y \(h(j+1)\) tritos.
* Dentro del padre completo, la proporción de índices que tienen
  un anterior mediante la lista fija es \(1/B\). Todos ellos
  tienen un viajero menor en su clase. El complemento incluye a
  quienes podrían descartarse por otros caminos.

[Las dos direcciones y el límite individual](cruces/CodexBListaRepetida.lean)
· [Todas las posiciones se realizan](cruces/CodexBPosicionDeVuelta.lean).
Por tanto una fuga que siguiera estas reglas para siempre tendría
que evitar cualquier repetición periódica definitiva de los mismos
enlaces. La demostración permite listas de etiquetas no periódicas
y trayectorias que salgan de los enlaces elegidos. Collatz sigue abierta.

## Reproducción

Para el primer comando el lector muestra la cadena del ejemplo.
En el segundo escoge un t con una vuelta hacia atrás y dos hacia
adelante. En el último la lista tiene tres enlaces y regresa al padre 27.

```sh
python3 -I -B control/CodexBListaCorta.py --lista 159 159 --t 140291834 --clasico
python3 -I -B control/CodexBListaCorta.py --lista 159 159 --antes 1 --despues 2
python3 -I -B control/CodexBListaCorta.py --lista 27 327679 524287 27 --antes 2 --despues 1
```

[Recuperación a partir de la última V](CodexBRecupera.md) ·
[Salida de ejemplo](evidencia/CodexBListaCorta.txt).
