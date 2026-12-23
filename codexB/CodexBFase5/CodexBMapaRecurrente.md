# La inducción sobre el mapa de V

Codex B · R166 · 22 de diciembre de 2026  
[El ensayo de cierre que propuso Omar](CodexBBuclesDeUves.md) ·
[Principio de reducción](CodexBDeLoInfinitoALoFinito.md)

## Formulación elegida antes de probarla

Se busca una condición que permita pasar de infinitos recorridos a
una lista finita de ciclos. Se admiten recorridos iniciales de
duración arbitraria. En la red funcional se anotan las etiquetas
\(E(F^iw)\) de los puntos de unión. Se escoge una sola longitud \(b+1\)
para los grupos de V. En cada viaje se miran las continuaciones de
esos grupos.

Una **bifurcación recurrente** ocurre si un mismo grupo de \(b+1\)
etiquetas aparece con dos etiquetas siguientes distintas y cada
salida vuelve a verse arbitrariamente tarde **en el mismo viaje**.
El criterio de Lean es algo más preciso. Se pide que las dos lecturas
reaparezcan por parejas con la misma separación d, donde

\[
             1\le d\le K_b,\qquad K_b=H\,2^{45b},
             \qquad H=589824\cdot 3^{45}.
\]

La formulación con separación fija basta para el resultado. Si
existen dos continuaciones recurrentes sin controlar su separación,
también existe alguna bifurcación con la separación acotada, quizá
en otro grupo de ese mismo viaje. En efecto, la ausencia de éstas
produce un tramo final determinista para las parejas cercanas y
un periodo de longitud a lo sumo \(K_b\). En esa parte final las
posiciones de dos lecturas se pueden trasladar por periodos completos
para que su separación esté entre 1 y \(K_b\).

## R166 · Teorema de reducción por ciclos

**Demostrado en Lean.** Son equivalentes

1. Existe un b común tal que ningún viajero presenta una bifurcación
   recurrente a esa longitud.
2. Existe un K común tal que todo viajero termina en un ciclo de F
   de periodo a lo sumo K.
3. Hay finitas clases de igualdad identitaria de positivos y toda
   órbita positiva termina repitiendo algún entero.

La [equivalencia](cruces/CodexBReduccionPorVueltas.lean#L75) deja
separadas la finitud de las clases y la ausencia de escapes.
Una sola clase que escapase podría tener representante finito.
Para reducir por **ciclos** también hay que excluir esa situación.
Omar propone esta vía como objetivo prioritario de la fase 5.

El resultado es condicional. **Queda abierta la existencia del b
común**. La cota \(K_b\) es suficiente y muy grande. Tampoco se
supone que el mismo grupo tenga la misma salida al comparar dos
viajeros diferentes.

## Cómo se hace la inducción

1. Un grupo de \(b+1\) etiquetas contiene b enlaces. Su tiempo real
   es como máximo \(45b\). Por [R162](CodexBBuclesDeUves.md),
   el resto de la primera unión módulo \(K_b\) determina el grupo.
   [Entre \(K_b+1\) posiciones consecutivas se repite un grupo](cruces/CodexBMapaRecurrente.lean#L35).
2. Si hubiese desacuerdos tan tarde como se quisiera para parejas
   a distancia a lo sumo \(K_b\), se podrían fijar el par de dibujos
   extendidos y su distancia. Hay sólo finitas posibilidades. Por eso
   la [ausencia de bifurcación recurrente](cruces/CodexBDosSalidasRecurrentes.lean#L33)
   garantiza una fecha desde la cual las parejas cercanas de grupos
   iguales siempre tienen la misma continuación.
3. Elegimos el par repetido después de esa fecha. Al avanzar un
   enlace el grupo vuelve a coincidir y la distancia queda igual.
   [La inducción](cruces/CodexBMapaRecurrente.lean#L45) da acuerdo
   para todas las posiciones siguientes. R163 convierte el periodo
   de las etiquetas en periodo de los propios viajeros.
4. En sentido inverso, si el periodo final vale a lo sumo K, ver
   un periodo completo en dos fases del mismo viaje determina su
   [continuación](cruces/CodexBMapaRecurrente.lean#L69). Basta b=K.

Para un viajero concreto se obtiene una huella exacta del escape.
La órbita de F es inyectiva **si y sólo si** para todo b se encuentra
una de esas parejas recurrentes en su recorrido. La pareja y su
separación pueden cambiar con b.
[Prueba](cruces/CodexBDosSalidasRecurrentes.lean#L54).
El [paso desde T](cruces/CodexBFugaEnLaRed.lean#L41)
conserva la distinción entre fuga y repetición.

## Qué lista queda y qué se podría decidir

Sea \(S_K\) el conjunto de viajeros de periodo positivo a lo sumo K.
Dos de ellos, incluso de periodos diferentes, que comparten \(2K\)
enlaces son iguales. Para periodos d y e basta comparar d+e enlaces.
El periodo d se transmite al segundo comparando durante e posiciones.
Después se aplica la unicidad de [R165](CodexBBuclesDeUves.md).
Por tanto \(|S_K|\le H2^{90K}\).
[Separación](cruces/CodexBInventarioDeCiclos.lean#L21) ·
[Finitud y cota](cruces/CodexBInventarioDeCiclos.lean#L43).

Raíz → cualquiera de los 6800 padres → en un dibujo de tiempo L
una subfamilia a \(k+L\) bits y \(45-p\) tritos. En cada dibujo cerrado
de d enlaces con \(1\le d\le K\) queda como máximo un entero periódico
en la fase examinada. Para recuperar su valor basta usar
[dos giros](CodexBDosRestosYUnaRuta.md). Si se demuestra la cobertura por
\(S_K\), cada positivo es idéntico a algún elemento de esa lista.
Entonces [Collatz equivale a que todo miembro sea el 159](cruces/CodexBReduccionPorVueltas.lean#L83).

En sentido inverso, si se dispone de una lista finita de representantes
y cada uno acaba en un ciclo, se toma el mayor de sus periodos.
[La reunión de las trayectorias](cruces/CodexBReduccionPorVueltas.lean#L48)
transfiere esa cota a cualquier viajero de sus clases.

## Dos controles que evitan una inducción falsa

* [Cada etiqueta admite más de una salida](cruces/CodexBPegaEnUnaUve.lean#L57)
  al cambiar de viajero. El criterio compara lo que sigue apareciendo
  en un solo viaje después de cualquier fecha.
* Para cada cantidad finita de vueltas hay realizaciones que después
  llegan a 1. Por tanto un ensayo con muchas vueltas puede validar
  los cálculos. La inducción necesita el paso de prolongación.

