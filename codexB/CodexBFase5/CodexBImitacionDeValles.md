# Hasta dónde puede imitarse un escape

Codex B · R209–218 · Fase 5 · 22 de diciembre de 2026  
[Red de valles](CodexBValles.md) · [Calendarios](CodexBCalendariosDeValles.md) ·
[Constructor](control/CodexBImitaValles.py) · [Controles](evidencia/CodexBImitaValles.txt)

## Resultado para Omar

Fijemos un padre cualquiera \(P_r(t)=r+589824t\). Se puede elegir una de cuatro clases para la fecha 24 de T. Se fijan trece bits del índice, sin fijar ningún trito. **La elección sirve para todos los encargos finitos posteriores**.

En esa subfamilia se puede pedir cualquier sucesión finita de las clases 23, 32, 50 y 68 módulo 72. Incluso se puede exigir en cada puente un factor de crecimiento distinto, tan grande como se desee. Tras el último crecimiento se puede elegir como siguiente destino el cero o cualquier valle concreto. Hay soluciones arbitrariamente grandes en la subfamilia. Con destino cero todas llegan a 1.

**Demostrado en Lean** para cada longitud, con [los cuantificadores de la construcción](cruces/CodexBImitaEnCadaSubfamilia.lean). Se escoge el viajero **después** de elegir la lista. Intercambiar ese orden requeriría otro argumento. Aumentar la longitud de una simulación no garantiza la existencia de un viajero que la sostenga para siempre.

## R209–211 · Un solo puente a cualquier destino

Se conservan las notaciones \(Q,F,N\) de [la reducción](CodexBValles.md). Se designa como nodo a un valle positivo o a 0. Para cualquier valle a, nodo v y enteros \(H,B\ge0\),

\[
\exists j>B,\qquad a+72\cdot3^H j\longrightarrow v .
\]

La flecha es un solo puente. Para un mismo origen concreto su destino, si existe, es único. Dentro de cada progresión de orígenes el conjunto de destinos es el de **todos los nodos**. El grafo de las 25 clases tiene por tanto todos los enlaces dirigidos posibles y también las salidas al 0. Aumentar sólo la precisión ternaria en el origen deja esa conclusión intacta.

Para fijar v se escoge una unidad u módulo 3 con \(N(Q(u))=v\). Para el cero sirve 1. Para un valle positivo se usa el entero \(4F(v)-1\), que es unidad porque el primer movimiento desde v sube. Después se elige una cima k con \(9k=2^i u+1\) o \(27k=2^i u+1\), según la fila. Con \(i\ge3\), la salida es \(Q(u)\). Las mitades adicionales desaparecen al aplicar Q. El ajuste trito a trito se apoya en [el paso ternario anterior](lean/CodexBPasoTernario.lean).

| Origen módulo 8 | Origen | Cima k | Igualdad que se pide |
|---|---|---|---|
| 2 | \(2t\) | \(3t\) | \(81t=2^iu+1\) |
| 6 | \(2t\) | \(3t\) | \(27t=2^iu+1\) |
| 4 | \(4t\) | \(9t\) | \(81t=2^iu+1\) |
| 0 | \(8t\) | \(27t\) | \(243t=2^iu+1\) |
| 7 | \(8t+7\) | \(9t+8\) | \(81t+72=2^iu+1\) |

Lean comprueba [la elección de u y de la cima](cruces/CodexBDestinosDeLosPuentes.lean), [las cinco filas](cruces/CodexBCincoEntradasAValles.lean) y [la conclusión con H y B libres](cruces/CodexBCadaValleDesdeTodos.lean).

## R212–215 · Cuatro clases pueden repetirse creciendo

En las clases 14, 22, 38, 46 y 70, el índice vale 6 módulo 8. La cima es \(3r/2\) y el siguiente valle s satisface \(32s\le27r+6\). Eso garantiza descenso. Para las otras veinte clases se usa la tabla de entrada siguiente.

| r módulo 8 | r | z tras las primeras subidas |
|---|---|---|
| 0 | \(8j\) | \(27j\) |
| 2 | \(16j+10\) | \(27j+17\) |
| 4 | \(32j+28\) | \(81j+71\) |
| 7 | \(8j+7\) | \(9j+8\) |

Dentro de una clase se selecciona la subprogresión de la fila. El exponente de 3 fijado en el origen puede ser arbitrario. Al variar j en la progresión que lo respeta, z avanza con paso potencia de 3. Conserva \(N(z)=r\).

Si z es múltiplo de 4, dos subidas sucesivas lo llevan a \(9z/4\), más del doble. Imponer ese múltiplo vuelve a dejar libre una progresión de paso potencia de 3 en la llegada. Por inducción se puede exigir \(2^{K+1}r\le k\) y elegir a continuación el resto binario bajo de k. Se dispone además de \(3\mid k\).

Se escoge \(k=32q+27\). Se tiene
\[
 s=F(k)=27q+23,\qquad 32s=27k+7,\qquad s>2^Kr .
\]
Siempre \(s\equiv5\bmod9\). Al elegir \(q\bmod8\) se fija la terminación de s. Las clases 23, 32, 50 y 68 son exactamente las cuatro con ese resto ternario entre las veinte que admiten otra subida arbitraria. La imagen abarca una progresión completa \(s_0+72\cdot3^{H'}j\). Por eso la misma construcción se puede repetir. Para la última flecha se invoca R211.

[Primeras subidas](cruces/CodexBSubidasDesdeVeinte.lean) ·
[Duplicación](cruces/CodexBAlturaLibre.lean) ·
[Imagen de la progresión](cruces/CodexBUnPuenteQueSube.lean) ·
[Inducción sobre palabras](cruces/CodexBCuatroClasesQueImitan.lean).
La clasificación en cuatro se refiere al mecanismo con \(k\equiv27\bmod32\). Queda por estudiar el conjunto de llegadas que se obtiene permitiendo otras cimas.

## R216–218 · Volver a los 6800 padres

Raíz → padre \(P_r\) → subfamilia de \(d\) bits y \(q\) tritos, con índice \(a+2^d3^q t\). Sea \(J=16+d\), \(x=P_r(a)\) y \(p\) el número de impares de T en los primeros J pasos de x. Se cumple
\[
 T^J\bigl(x+2^J3^{2+q}t\bigr)=T^J(x)+3^{p+2+q}t .
\]
El multiplicador es impar. Para la clase elegida b hay un único \(0\le u<8192\) que deja la llegada en
\[
 1024h+31,\qquad h\equiv b+1\bmod8.
\]
Se usa \(t=u+8192j\). La [identidad de ocho pasos](cruces/CodexBOchoPasosAlValle.lean) es
\[
 T^8(1024h+31)=4(729h+23)-1 .
\]
El índice \(729h+23\) es valle, pertenece a b y se alcanza por un puente desde el representante en la fecha J. Su variación es de \(72\cdot3^{p+q+6}\) por cada unidad de j. El lugar de entrada es \(24+d\), y se han fijado \(d+13\) bits y q tritos bajo el padre. No se afirma minimalidad de trece.
[Traslado](cruces/CodexBTreceBitsParaEntrar.lean) · [Composición con la lista y el destino](cruces/CodexBImitaEnCadaSubfamilia.lean).

### Padre 327679

Para la clase 23 basta \(t=6147+8192j\). En la fecha 24 la coordenada vale
\[
          1695557876999+72\cdot3^{22} j .
\]
Para el viajero `418572843798630810779647`, de índice `709657192312674307`, se obtienen las cinco coordenadas siguientes.

| Valle desde la fecha 24 | Coordenada | Resto módulo 72 |
|---|---:|---:|
| 0 | 195730617075465313578548039 | 23 |
| 1 | 940567806615328068155898695 | 23 |
| 2 | 4519823275783569913455213383 | 23 |
| 3 | 21719648812804689112924552007 | 23 |
| 4 | 104372033101180345656663563759 | 23 |

Cada paso de la tabla supera el cuádruple. En esta muestra numérica se deja libre la cola para obtener un entero legible. Hay 46 puentes en total desde esa fecha y el **primer 1** se alcanza en la fecha 578 de T desde el viajero. Es un [recuento exacto por recorrido directo](evidencia/CodexBImitaValles.txt). La construcción que impone el último destino en un solo puente también está en el programa y puede usar enteros mucho mayores.

## Reproducción e interpretación

`python3 -IB control/CodexBImitaValles.py` coteja 2600 puentes, las 27200 entradas de los padres y los ejemplos. `--clases 23 23 --k 0` da dos valles de clase 23 en aumento y un único puente posterior a 0. `--padre 327679 --clases 32 68 23 50 --k 3` exige un factor superior a ocho por enlace y destino 0. Los exponentes grandes se dejan escritos como potencias. En esos casos se controlan congruencias y cambios de progresión, sin afirmar que se haya recorrido íntegra la órbita materializada.

Cada palabra finita puede imitar una salida al infinito. Una ruta infinita en los símbolos todavía tiene que justificar que un mismo natural la realiza. Ahí queda la condición que necesitamos para convertir la repetición en una inducción sobre el viaje.

