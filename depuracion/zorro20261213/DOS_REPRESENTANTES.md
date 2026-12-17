# Ratón, Leonas, Cigarras y Vicuñas · Dos lados fijos para todos los plazos

16 de diciembre de 2026 · C119, B110 y A109 · [Tres fechas](SINCRONIA_HUELLAS.md) · [Formalización](DosRepresentantes.lean) · [Control](CONTROL_SINCRONIA.md) · [Evidencia](evidencia_sincronia.txt)

## El orden de los cuantificadores

En T positivo continuado tras 1 y Red(L,H), elegir cualquier componente con algún lado. **Existen dos lados de la componente, posiblemente iguales, tales que para todo h≥H su prolongación hasta h cubre todas las hojas que aportaría prolongar la componente entera hasta h.** Se mantienen las hojas antiguas y el mismo L. Los lados 9k+2 y 81k+20 tienen 0≤k<L. Los plazos son comunes a todos. Si no hay salida, cualquier lado basta.

El [resultado anterior](ORDEN_HUELLAS.md) permitía elegir el lado después de fijar h. Ahora se elige la pareja una sola vez para todos los plazos. Se puede conservar siempre un lado con la primera salida más temprana.

## Por qué se pueden reunir dos de los tres mínimos

Basta cubrir el mínimo de cada una de las [tres fechas](SINCRONIA_HUELLAS.md). Las entradas ordinarias de cada lado son coprimas con 3. Ninguna transición de T introduce un factor 3 en tales entradas. Tras una reducción recursiva 16k+3 ↦ 6k+1 la nueva entrada es 1 módulo 3. Al final los dos tipos 16n+11 y 32n+23 tienen los siguientes restos.

| n módulo 3 | u=0 | u=1 | Consecuencia |
|---|---:|---:|---|
| 0 | 2 | 2 | Todos tienen d=0 |
| 1 | 0 | 1 | Todos tienen u=1 |
| 2 | 1 | 0 | Todos tienen u=0 |

En las dos últimas filas K−J=3u es constante, de modo que el mismo lado minimiza J y K. En la primera, escoger un lado de I mínimo. Si es de tipo 0 también minimiza K=I+3, pues los de tipo 1 necesitan I+4. Si es de tipo 1 minimiza J=I+1, pues los de tipo 0 necesitan I+3. Añadir un lado que minimice la fecha restante. El teorema [dos](DosRepresentantes.lean) prueba directamente la cobertura para todos los h y todos los terminales. La inclusión opuesta es inmediata por pertenencia.

## Uso y límite

Conservar estas parejas para todas las componentes iniciales preserva las uniones entre ellas al variar el plazo común. No preserva necesariamente qué código individual paga un contacto si se prohíbe prolongar algunos lados. Tampoco garantiza cubrir nuevos códigos al aumentar L. El argumento es de existencia. Para seleccionar la pareja a partir del grafo aún se necesita resolver o acotar las primeras salidas.

La [medición](CONTROL_SINCRONIA.md) distingue los conflictos entre las fechas de los cambios efectivos en las hojas. En 14 componentes hay que conservar dos lados. Esa necesidad se estableció por enumeración finita externa.
