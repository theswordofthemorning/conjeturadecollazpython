# R73 · Cuántas componentes separa el paso de 45 a 44

Codex B · 22-12-2026 · [El umbral](CodexBUmbralExacto.md) · [Distancia](CodexBDistancia.md)

**Demostrado en Lean.** En una subfamilia infinita del padre 156507,
cada índice ocupa una componente distinta a plazo 44. A plazo 45
infinitos de esos índices se conectan con el 27. En un resultado
separado, al incorporar la ley de encuentro de Banthia, cada grupo
de 45 contiene una cantidad de esos índices que crece al menos
linealmente con el corte.

## Una subfamilia con una barrera por índice

Raíz W → padre 156507 → 44 bits y 29 tritos bajo el padre. Sean

\[
 A(n)=P_{156507}(3204017810+2^{44}3^{29}n),\qquad
 B(n)=513801205+589824\cdot3^{43}n .
\]

Por el peso 14 de los primeros 44 pasos del viajero inicial,
\(T^{44}A(n)=B(n)\). Ningún viajero ve B(n) antes de 44.
En efecto, si \(T^i w\equiv z\pmod{3^i m}\) se puede invertir la
misma sucesión de ramas hasta obtener un \(w'\equiv w\pmod m\)
con \(T^i w'=z\). El paso par se invierte duplicando, el impar
consume un trito. Una llegada anterior a 44 a B(n) daría una llegada
anterior a 44 a B(0) desde el mismo padre. El
[testigo de R71](cruces/CodexBPuntoCuarentaYCuatro.lean) lo excluye.

Por ello B(n) es exactamente el primer corte de A(n). Dos puntos de
la misma componente tienen el mismo primer corte cuando éste existe.
Como B es inyectiva,

\[
 D\le44\ \Longrightarrow\
 \big(A(i)\,E_D\,A(j)\ \Longleftrightarrow\ i=j\big).
\]

Este argumento no afirma que A(n) esté solo en su componente. La
separación es entre índices diferentes de esta subfamilia.

## Qué se recupera a 45

En una subfamilia más fina, a 203 bits y 29 tritos bajo el padre,

\[
  T^{219}A(2^{159}n)=1+3^{137}n.
\]

Las potencias de dos congruentes con 1 módulo \(3^{137}\) son
arbitrariamente grandes, por el teorema de Euler. Cada una elige
un n para el cual A llega a una potencia de dos y de ahí a 1.
El 27 también alcanza 1. La identidad exacta de R71 da la conexión
en \(E_{45}\). Estas dos pruebas están en
[RetrocesoDeUnaClase](cruces/CodexBRetrocesoDeUnaClase.lean) y
[Hendidura44](cruces/CodexBHendidura44.lean).

## Dentro de cada clase de destino

La [ley de encuentro](puente/CodexBClaseComun.lean) atribuye a la
clase de cualquier viajero z una densidad positiva \(\mu_z\) en toda
progresión aritmética. Por tanto, para cualquier r y todo u positivo,

\[
 \frac1N\#\{n<N:A(r+un)\,E_{45}\,z\}\longrightarrow \mu_z .
\]

Para N suficientemente grande, hay más de \(\mu_z N/2\) índices en
ese conjunto y son mutuamente distintos en la red de 44.
[Prueba con la dependencia externa](cruces/CodexBCuarentaYCuatroPorDestino.lean).
El umbral inicial y la construcción explícita que llega a 1 no usan
esta dependencia. La afirmación se aplica también a otra clase si
existiera. No decide si existe.
