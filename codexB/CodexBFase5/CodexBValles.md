# Cuatro fórmulas y una red de valles

Codex B · Fase 5 · 22 de diciembre de 2026 · R199–208  
[Inicio](README.md) · [Propuesta de Omar](CodexBDeLoInfinitoALoFinito.md) ·
[Programa](control/CodexBValles.py) · [Contraste](evidencia/CodexBValles.txt)

## La pregunta de inducción

**¿Desde cada valle positivo se alcanza un valle menor o el cero por un número finito de enlaces?** La respuesta afirmativa para todos los valles equivale a Collatz. [Lean](cruces/CodexBDocePuentes.lean) demuestra las dos implicaciones, incluida la inducción fuerte. Queda abierta la respuesta.

El mapa tiene 25 clases de partida y 12 clases de cimas. Cada casilla conserva un entero libre. Si se quita ese entero, [cada clase puede ir a cualquier destino](CodexBImitacionDeValles.md). Un lazo en el dibujo de residuos puede aparecer incluso cuando el viaje llega a 1.

## Qué se cancela

Para evitar confusiones, \(T\) es el atajo, con \(T(x)=x/2\) en el par y \(T(x)=(3x+1)/2\) en el impar. En una palabra de paridades, `11` significa dos salidas impares consecutivas. No son dos pasos consecutivos del mapa clásico.

El primer punto de partida fueron [las dos formas de subir de una D a la siguiente](CodexBRegresosAD.md). Si \(x\) es esa D, \(x=9r-1\). Dos pasos antes puede colocarse \(4r-1\). Se cumple

\[
4r-1\longmapsto 6r-1\longmapsto 9r-1 .
\]

Todos los enteros positivos que inician `11` se escriben así. Al retroceder el lugar de lectura dos pasos se puede usar **todo** \(r>0\), incluidas las posiciones donde \(9r-1\) lleva la letra E.

### R201 · Medir el próximo inicio de dos impares

Represento el 1 por 0. Para \(r>0\), el valor representado es \(V(r)=4r-1\). Aquí \(V\) sólo traduce la coordenada a un entero. En los archivos Lean se llama `valor`. La función \(Q\) o `toma` entrega el índice del primer `11` o del 1, admitiendo la posición inicial.

| Situación en x | \(Q(x)\) |
|---|---|
| \(x=1\) | 0 |
| \(x\equiv3\bmod4\) | \((x+1)/4\) |
| x par | \(Q(x/2)\) |
| \(x>1,\ x\equiv1\bmod4\) | \(Q((3x+1)/4)\) |

Cada llamada recursiva baja. En la última fila se salta un par que no puede empezar `11`. [Lean comprueba la terminación, la primera visita y la fórmula de entrada de los viajeros](cruces/CodexBAntesDeDosImpares.lean). El reloj interno sigue avanzando según T.

### R202–203 · Un mapa total F

En este documento \(F\) es `CodexBAntesDeDosImpares.sigue`. Se distingue del sucesor de la red de 45 por su dominio y por el reloj. \(F(0)=0\) y para \(r>0\) se tiene \(F(r)=Q(6r-1)\).

| Índice r | \(F(r)\) | Efecto para \(r>0\) |
|---|---|---|
| \(2t\) | \(3t\) | sube |
| \(8t+7\) | \(9t+8\) | sube |
| \(4t+1\) | \(Q(9t+2)\) | \(16F(r)\le9r+3\) |
| \(8t+3\) | \(Q(27t+10)\) | \(32F(r)\le27r+7\) |

En las dos últimas filas \(F(r)<r\). En las dos primeras se conserva el cociente \(t\) al cambiar el resto inferior binario por uno ternario. Los dos cambios son \(0_2\mapsto0_3\) y \(111_2\mapsto22_3\). En toda subida, con el resultado se distingue la fila y se recupera el origen.

**Demostrado en Lean** en [las cuatro filas](cruces/CodexBCuatroFormulasParaTodos.lean) y [la conservación de encuentros](cruces/CodexBIdentidadEnCuatroFilas.lean). Cada paso de T deja el índice igual o avanza una vez por F. Cada paso positivo de F se realiza por un tramo de T. Para cualquier \(x,y>0\), con relojes libres,

\[
x\sim y\quad\Longleftrightarrow\quad
\exists i,j\ge0\quad F^i(Q(x))=F^j(Q(y)).
\]

### R204–205 · Cancelar una subida

Sea \(E(r)\) la condición de tener entrada por subida y \(S(r)\) la de subir en el próximo movimiento. Para \(r>0\),

\[
E(r)\iff r\equiv0\bmod3\ \lor\ r\equiv8\bmod9,\qquad
S(r)\iff r\equiv0\bmod2\ \lor\ r\equiv7\bmod8 .
\]

Si hay entrada ascendente, su origen \(P(r)\) es único. Vale \(2(r/3)\) en el primer caso y \(8\lfloor r/9\rfloor+7\) en el segundo. Es menor que r. Se define la reducción \(N\) por prioridad.

1. En cero se termina.
2. Si se cumple E, se vuelve a \(P(r)\).
3. Si falla E y se cumple S, r es un **valle** y se termina.
4. En el caso restante se avanza a \(F(r)\), que es menor.

Por inducción, \(N(r)\le r\), \(N(N(r))=N(r)\) y \(V(N(r))\sim V(r)\). El algoritmo de reducción siempre termina. La pregunta de Collatz se refiere a lo que sucede **entre** los representantes.

| Papel | Condición | Residuos módulo 72 |
|---|---|---|
| Valle | \(\neg E\land S\) | 2, 4, 7, 10, 14, 16, 20, 22, 23, 28, 31, 32, 34, 38, 40, 46, 47, 50, 52, 55, 56, 58, 64, 68, 70 |
| Cima | \(E\land\neg S\) | 3, 9, 17, 21, 27, 33, 35, 45, 51, 53, 57, 69 |

[Lean, restos y cardinales](cruces/CodexBVallesYAltos.lean) · [Lean, reducción](cruces/CodexBCancelaLaSubida.lean). Las listas se imprimen y cotejan en el programa.

### R206–207 · Qué queda entre los valles

Cada cima \(k\) da un solo puente dirigido

\[
                   N(k)\longrightarrow N(F(k)).
\]

Se conservan los lazos. Para cualquier otro r se tiene \(N(r)=N(F(r))\). Una vuelta al mínimo puede ir hacia atrás en el tiempo de T. En cambio, la sucesión de puentes se lee en orden sobre el recorrido real, proyectándolo por N. Las fechas de los puentes se estudian en [los calendarios](CodexBCalendariosDeValles.md).

Con \(B(x)=N(Q(x))\) y \(\leadsto\) una ruta finita de puentes, admitida la ruta vacía, queda la equivalencia exacta

\[
x\sim y\quad\Longleftrightarrow\quad
\exists z,\quad B(x)\leadsto z\ \land\ B(y)\leadsto z .
\]

La ida se obtiene proyectando un encuentro. En la vuelta, cada extremo de un puente pertenece a la misma clase identitaria que el otro. Se usa transitividad a lo largo de ambas rutas. Así \(x\sim1\) equivale a \(B(x)\leadsto0\).

[Lean demuestra](cruces/CodexBUnaCimaPorValle.lean) que dos cimas con el mismo valle de partida coinciden. Desde el valle sólo hay una manera de ir subiendo hasta encontrar una bajada. Todo valle tiene **a lo sumo una salida**. Podría carecer de ella si las dos sustituciones de subida fueran aplicables indefinidamente a un mismo entero. Este caso sería un escape. No se ha descartado. Aun excluyéndolo habría que tratar los ciclos y los recorridos infinitos de puentes.

### R208 · Cuando dos cimas dan la misma llegada

Si \(k=8t+3\) es cima, \(3k=4(6t+2)+1\) también lo es. Se tiene
\[
 F(3k)=Q(54t+20)=Q(27t+10)=F(k).
\]
Sus valles de partida son distintos. El mayor queda identificado con uno menor. Con las ocho clases de cima acabadas en 1 módulo 4 se puede enumerar toda la red adjuntando la segunda rama \(k/3\) cuando corresponda. [Equivalencia demostrada en Lean](cruces/CodexBCimasGemelas.lean).

Los viajeros que parten de los enteros 27 y 63 dan dos puentes ascendentes al mismo valle. En coordenadas, \(7\to23\) usa la cima 27 y \(16\to23\) la cima 81. Los dos siguen por \(23\to28\to40\to4\to0\). Esto impide repetir directamente en el segundo nivel la prueba de unicidad del antecesor ascendente del primero.

## Comprobación y límites

El [control reproducible](evidencia/CodexBValles.txt) compara la primera visita por T y las fórmulas para todos los índices de 1 a 589824. También coteja las rutas enteras de los 6800 representantes de índice cero, caminando primero por T y luego desde los valles. Son **recuentos exactos finitos**. La transferencia a cualquier índice se justifica por los teoremas.

Desde la carpeta de fase 5 se reproduce con `python3 -IB control/CodexBValles.py`. Para seguir al viajero 27 se añade `27`. Para partir de su coordenada se añade `7 --valle`. Un tope agotado se informa como error.

