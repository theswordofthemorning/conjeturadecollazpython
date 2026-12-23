# Las dos V que llegan primero

Codex B · 21 de diciembre de 2026 · [Cruces](CodexBRelaciones.md) · [Índice](README.md)

**Dos V consecutivas pueden reunirse en ocho pasos clásicos.** Si
parten juntas y dan el mismo número de pasos, es el mínimo. En la
lista de las parejas que lo logran aparece cada clase que pueda
existir, incluida la de un hipotético contraejemplo.

## Una pareja que se puede seguir a mano

La lista de vértices es \(V_n=6n+4\), con \(n=0,1,\ldots\).
El mapa clásico C divide un par por dos y envía un impar a \(3x+1\).
Contamos también los pasos después de llegar a 1.

| Paso de C | Primera V | Siguiente V |
|---:|---:|---:|
| 0 | 148 | 154 |
| 1 | 74 | 77 |
| 2 | 37 | 232 |
| 3 | 112 | 116 |
| 4 | 56 | 58 |
| 5 | 28 | 29 |
| 6 | 14 | 88 |
| 7 | 7 | 44 |
| 8 | **22** | **22** |

Uno entra en 22 por el impar 7 y el otro por el par 44. Ningún
valor anterior de una columna figura en la otra. El mismo dibujo
se repite para cada entero \(q\ge0\).

\[
 A_q=384q+148=V_{64q+24},\qquad B_q=384q+154=V_{64q+25},
 \qquad W_q=54q+22=V_{9q+3}.
\]

En el paso 7 las entradas son \(18q+7\) y \(2W_q\). En el paso 8
ambos llegan a \(W_q\). Hasta ese momento, incluso comparando pasos
distintos, la única coincidencia se da en (8,8). Demostrado en Lean
en [`seguidas` y `ocho`](cruces/CodexBOchoPasos.lean).

## Por qué ocho es el mínimo con un reloj común

La igualdad \(C^8(V_n)=C^8(V_{n+1})\) equivale a \(n\bmod64=24\).
Para verlo escribimos \(n=r+128k\). A cada V se le añaden
\(2^8\cdot3k\) unidades. Al cabo de ocho pasos el incremento es
\(6^s\cdot3k\), donde s cuenta los pasos impares de ese recorrido
de partida. Para cada resto fuera de la fórmula, el resultado mayor
de los dos cuando \(k=0\) tiene también un incremento al menos tan
grande. El núcleo de Lean revisa los 128 restos.

Una igualdad en un paso común anterior se conservaría en el octavo.
Tendría que ser una pareja de la fórmula, y en ella ya se excluyó toda
coincidencia previa. [Demostrado en Lean, `caracteriza` y `minimo`](cruces/CodexBPrimeraSeguidas.lean).
Con relojes libres, por ejemplo, 10 llega en cuatro pasos al 4 que
ya estaba al inicio de la otra trayectoria.

## Cómo encontrar en la lista a un viajero cualquiera

Todo entero positivo llega a una V al quitar los factores de dos
y dar un paso impar. Tomemos esa V, \(v=6n+4\). Multiplicarla por
cuatro conserva su clase porque dos divisiones devuelven v.
Entre nueve exponentes consecutivos hay exactamente uno tal que
\(4^e v\equiv22\pmod{54}\). Para empezar en cero basta esta tabla.

| n módulo 9 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| e | 6 | 4 | 5 | 0 | 7 | 8 | 3 | 1 | 2 |

Se calcula \(q=(4^ev-22)/54\). En la fila q el encuentro ocurre
en \(4^ev\) y tras \(2e\) mitades ambos llegan a v. Podemos repetir
con \(e+9,e+18,\ldots\), tan lejos como queramos. Sólo cuando e es
cero coincide v con el primer cruce de esos dos recorridos.

**El 27** da \(v=82=V_{13}\). La tabla da \(e=7\) y \(q=24879\).
La pareja se junta en 1343488 y catorce divisiones después pasa por 82.
[Prueba general `nueve`, `copia` y `cada`](cruces/CodexBNueveCopias.lean)
· [Ejemplo verificado](cruces/CodexBPrimeraSeguidas.lean).

## El enlace que falta

Escribimos \(x\sim y\) cuando los dos recorridos se encuentran,
admitiendo tiempos diferentes. Dentro de cada fila \(A_q\sim B_q\).
Lo decisivo es lo que ocurre al pasar **a la fila siguiente**.

* **Demostrado en Lean por el argumento anterior.** Para cualquier
  inicio b, tener \(B_q\sim A_{q+1}\) para todo \(q\ge b\) equivale
  a Collatz. Encadenar los enlaces dejaría una sola clase en toda
  la cola. Por la tabla, en esa cola ya están representados todos los
  positivos, incluido 1. [`diagonal`](cruces/CodexBNueveCopias.lean).
* **Demostrado en Lean con el resultado de densidad.** Si las únicas
  filas donde falta el enlace forman un conjunto E con
  \(\sum_{q\in E}1/(q+1)<\infty\), también se sigue Collatz.
  Vale asimismo si E es una lista más amplia de posibles excepciones.
  [`excepciones` y `equivalencia`](cruces/CodexBPuentesV.lean).

Para el segundo punto se sigue una sola clase fija. Si existe otra,
en **cualquier** progresión \(un+r,\ u>0,\ r\ge0\), las entradas o
salidas de esa clase, juntas, tienen suma armónica infinita. La
[prueba `vecinos`](cruces/CodexBFronteraProgresion.lean) combina
[la copia ordenada](CodexBRepeticionV.md) y [la variación de una clase](CodexBFronteras.md).
En efecto, se puede elegir una progresión de índices t para que
\(2ut+r\) y \(2ut+2r\) caigan juntos. El segundo se reduce a \(ut+r\).
Si los cambios de color tuvieran suma finita, desplazar índices una
distancia fija costaría una suma finita. En esa progresión podríamos
comparar entonces cada índice con sus dos hijos binarios a coste finito,
en contradicción con el resultado de variación.

Al poner \(u=384,r=148\) queda la lista de las \(A_q\) y su color
es el mismo que el de \(B_q\). El criterio admite por ejemplo índices
excepcionales \(q=2^j\). Sigue **abierto** acotar el coste de los
fallos reales. Las coincidencias dentro de una fila permiten identificar
al viajero, y por sí solas dejan libre el cambio de clase entre filas.

Estas progresiones se consideran desde la raíz. No se ha refinado
ningún padre del corte de la fase 4.
