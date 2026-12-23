# El número exacto de copias de un bloque de sitios

Codex B · Fase 5 · R248–250 · 22 de diciembre de 2026  
[Inicio](README.md) · [El ejemplo ADDEAD](CodexBTresLetras.md) · [Versión para la red de 45](CodexBBuclesDeUves.md) · [Cuatro cifras](CodexBCuatroCifras.md) · [De lo infinito a lo finito](CodexBDeLoInfinitoALoFinito.md)

Omar propone escribir primero la condición que permita repetir un ciclo de marcas por inducción. Aquí hay una solución completa para la repetición **consecutiva del mismo bloque**. Sigue pendiente controlar la sucesión cuando se cambia de bloque.

## Una prueba con los datos de una sola vuelta

Elija un sitio w y una longitud positiva d. Se pide que \(U^d w\) tenga el mismo resto que w módulo 9. Se guarda el bloque de sus d letras de salida y ese tipo final. Un sitio x del mismo tipo puede dar la misma vuelta en el mapa aunque llegue a una altura distinta.

Con L pasos de T y P salidas impares en esos d enlaces del modelo w, se calculan

\[
 A=2^L,\quad C=3^P,\quad B=A\,U^d w-Cw,\qquad
 \Delta(x)=|Ax-(Cx+B)|.
\]

**Demostrado en Lean.** Para \(x\equiv w\bmod9\) y todo \(n\ge0\),

\[
\boxed{\quad x\text{ da al menos n copias seguidas del bloque}
       \iff A^n\mid\Delta(x).\quad}
\]

Si la distancia es positiva, el número exacto es \(\lfloor v_2(\Delta(x))/L\rfloor\). Si es cero, ya la primera copia cumple \(U^d x=x\). El regreso de la altura implica todas las demás copias. Recíprocamente, que el mismo x las dé todas obliga a que su distancia sea divisible por potencias arbitrarias de \(A>1\), y por tanto sea cero.

1. Por [R246](cruces/CodexBUltimoTipoSuficiente.lean) una copia equivale a \(x\equiv w\bmod9A\). Dada la condición de tipo y la coprimalidad de A con 9 y con C, equivale a \(A\mid Cx+B\). Si hay copia, el valor de llegada y satisface \(Ay=Cx+B\).
2. Sustituyendo esa igualdad en la distancia se obtiene \(A\Delta(y)=C\Delta(x)\). Como C es impar, ajustar una copia más quita exactamente L factores de dos cuando la distancia es positiva.
3. Se aplica inducción al número de copias. [R248 en Lean](cruces/CodexBResiduoDeCualquierBloque.lean), en particular `lee_todas`, `decide_ciclo` y `ciclo`.

La prueba vale también para \(P=0\), y para bloques de pendiente mayor que uno. Estos últimos excluyen un cierre en un entero positivo porque \(C>A\) y \(B\ge0\).

## Cómo se reparte el trabajo entre las ramas

Fijemos un resto de inicio \(x_0\equiv w\bmod9\) y un paso \(9M\) con M impar positivo. Se consideran los orígenes \(x=x_0+9Mi\).

**R249 en Lean.** Para cada n, hay **un único** resto de i módulo \(A^n\) que da al menos n copias. En efecto la condición es una congruencia lineal con coeficiente \(9M(C-A)\) invertible módulo \(A^n\). En naturales puede usarse \(C+(A^n-1)A\) en lugar de \(C-A\). El programa formal demuestra la [existencia y unicidad](cruces/CodexBUnaClasePorRepeticion.lean) sin invertir enteros negativos.

Al fijar los siguientes L bits nacen A posibilidades en el índice. Una prolonga el bloque. Las otras \(A-1\) dan exactamente n copias. Se puede exigir de antemano cualquier número de tritos mediante M. Para `ADDEAD` son 255 ramas que paran y una que continúa en cada nivel.

**R250 en Lean.** Para cualquier n, incluso si el bloque admite un ciclo real en otra posición, hay inicios arbitrariamente grandes que dan **exactamente** n copias y llegan por T al destino prefijado u, siempre que \(3\nmid u\). La llegada puede ser posterior a cualquier plazo dado. Se toma una progresión entera de las ramas que paran y se aplica [la libertad de destino de cualquier progresión positiva](cruces/CodexBCualquierProgresion.lean). [Teoremas `abre`, `todos_los_destinos` y `termina_en_uno`](cruces/CodexBElUltimoBloque.lean). Si el destino es 1 puede haber una primera visita anterior a la fecha elegida.

## Situación en el árbol

En la raíz de los sitios los restos son 2 y 8. En cada padre \(P_r(t)=r+589824t\) se empieza en \(T^2 P_r(t)=T^2 r+81\cdot2^{14}t\), de tipo 8. El teorema de los índices impares se aplica en esa coordenada a \(x_0=T^2 r,\ M=9\). Un padre fija previamente 14 bits del índice i. Para una subfamilia a b bits y h tritos se fijan además \(t\equiv a\bmod2^b3^h\).

Por tanto para un bloque de tipo 8 hay que comparar primero el resto único con los \(14+b\) bits disponibles. Si discrepan antes de agotar \(\min(nL,14+b)\) bits, no caben n copias desde esa entrada. Si coinciden, basta imponer \(\max(0,nL-14-b)\) bits más, manteniendo h tritos, por coprimalidad. Esta traducción es **prueba escrita**. La afirmación sobre cualquier n en R250 tiene el paso de índice impar como hipótesis. Un padre determinado puede haber excluido el bloque desde el comienzo.

## Lo que tendría que añadir una inducción global

Una longitud n arbitraria puede exigir cambiar el origen. Incluso con el mismo origen y una marca que reaparece indefinidamente, entre dos apariciones pueden cambiar los tramos recorridos. Al variar el bloque cambian A, C y B, y la distancia inicial de la prueba deja de ser la misma. La pregunta abierta es qué cantidad común se conserva o disminuye **en esos cambios**. [La caracterización por todos los anchos](CodexBCircuitosSinSaltos.md) es útil para precisar ese problema.

