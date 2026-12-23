# De 6.800 padres a seis calendarios de cobertura · R153–154

Codex B · 22 de diciembre de 2026 · [El cuarto uso propuesto](CodexBCuartoPiso.md)
· [Fechas calculadas](evidencia/CodexBFechasPorGrupo.txt)

Omar preguntó si es posible agrupar todavía más clases. Hay una
respuesta exacta al fijar la pregunta sobre el mapa que se quiere
conservar. Es distinta de la [equivalencia de viajeros](CodexBFilasDelMapa.md).

## Qué es un calendario

Es una tabla de sí o no. Cada fila fija un peso positivo \(K\) y cada
columna un plazo adicional \(L\ge0\). Dado \(M=2^d3^h q\), con
\(q>0\) coprimo con 6, y una clase \(a\bmod M\), se marca sí cuando,
a la fecha \(d+L\), desde esa clase se alcanza **cada** entero positivo
ajeno a los múltiplos de 3 con exactamente \(K\) impares.

El origen varía con el destino. El calendario abarca todas las fechas
después de consumir los \(d\) bits del prefijo, incluso \(L=0\).
En los primeros \(d\) pasos la paridad está fijada y la imagen no
puede contener a la vez 1 y 2 con peso positivo en una fecha anterior.

**Demostrado en Lean.** Con \(h,q\) fijos, dos clases tienen el mismo
calendario completo **si y sólo si** tienen el mismo peso inicial.
Se pueden comparar profundidades binarias distintas alineando \(L\).
Véase [completo](cruces/CodexBSeisCalendarios.lean#L49).

## R153 · Por qué dos clases pueden compartir todas las casillas

Sea \(p=p_d(a)\) y \(A=T^da\). Para que la respuesta sea sí se necesita
\(p<K\). La casilla queda determinada por \(r=K-p\), el plazo \(L\) y
\(C=3^{K+h}q\). Se forman las sumas

\[
 S=3^{r-1}2^{i_1}+3^{r-2}2^{i_2}+\dots+2^{i_r},
 \qquad 0\le i_1<\cdots<i_r<L.
\]

La respuesta es sí precisamente cuando esas sumas cubren todos los
residuos no divisibles por 3 módulo \(C\).
[Demostrado en Lean](cruces/CodexBGruposEnCadaFecha.lean). Se conservan
los exponentes **ordenados dentro del plazo**, a diferencia del
[criterio eventual](CodexBPesoYFecha.md).

Para una pregunta sobre un destino particular \(z\), la prueba usa

\[
             3^r A + S \equiv 2^L z \pmod C .
\]

Al pedir todos los \(z\), el sumando \(3^r A\) sólo permuta los residuos
admisibles, y el dato \(A\) desaparece. Para un \(z\) concreto el
dato puede seguir siendo decisivo, como en [las cinco ausencias](CodexBCincoAusencias.md).

### La positividad no cuesta ninguna fecha

Un riesgo aparente era que el índice reconstruido por la ecuación
fuese negativo. Se descarta exactamente. Si un patrón de paridades
satisface \(S\equiv2^Lz\bmod3^r\) con \(z>0\), al deshacer un paso
par se pasa a \(2z\). Al deshacer uno impar, la congruencia exige
\(2z\equiv1\bmod3\). Entonces \((2z-1)/3\) es un entero **positivo**.
La congruencia restante se conserva en ambos pasos. La inducción da
un origen intermedio \(u>0\) con \(3^r u+S=2^L z\).

Al incluir \(3^r A\) y el módulo completo, se obtiene
\(u\equiv A\bmod3^{p+h}q\). Como \(A\) es el representante reducido,
\(u=A+3^{p+h}q n\) con \(n\ge0\). La palabra se realiza desde \(a+Mn\).
Véanse [positividad](cruces/CodexBPalabrasPositivas.lean#L61) y
[reconstrucción](cruces/CodexBImagenEnUnaFecha.lean).

### Por qué pesos distintos no se pueden agrupar aquí

Si el peso \(K\) sirve eventualmente para un prefijo de peso \(v\),
entonces \(K-(v-p)\) sirve para otro de peso \(p<v\). Quedan los
mismos \(K-v\) impares libres y el nuevo módulo de las sumas divide al
anterior. Al tomar el menor peso admisible para \(v\), se obtiene una
fila en la que se distinguen. Véanse [recorta y separa](cruces/CodexBSeisCalendarios.lean#L20).

## R154 · El número exacto de calendarios

Raíz → 6.800 padres \(P_a\) → subfamilias a \(b\) bits y \(h'\) tritos
del índice, con refinamiento adicional módulo \(q\) si se desea.
Se consideran **todas** las casillas de esa partición a profundidad fija.
Los pesos iniciales posibles son exactamente \(11,\ldots,16+b\).
La extensión por \(b\) bits permite elegir cuántos impares se añaden,
entre 0 y \(b\). Los tritos y el factor \(q\) multiplican el número
de casillas sin añadir nuevos pesos. Por tanto hay **exactamente
\(b+6\) calendarios** en esa partición. Cambiar la profundidad ternaria
o \(q\) puede modificar el contenido de los calendarios.
[Intervalo, cantidad y distinción en Lean](cruces/CodexBCalendariosDelArbol.lean#L32).

En la raíz, para \(q=1\), el peso mínimo es \(p+1\) y la primera
fecha a ese peso es \(16+2\cdot3^{p+2}\). Se aplica el [teorema
individual](cruces/CodexBSeisCalendarios.lean#L67). Para \(q=73\),
el peso mínimo es [\(p+4\)](cruces/CodexBPesoDeCadaResiduo.lean#L91).

| \(p\) | Padres | Ejemplo | Peso mínimo \(q=1\) | Primera fecha | Peso mínimo \(q=73\) |
|---:|---:|---:|---:|---:|---:|
| 11 | 2625 | 91 | 12 | 3.188.662 | 15 |
| 12 | 2465 | 27 | 13 | 9.565.954 | 16 |
| 13 | 1250 | 639 | 14 | 28.697.830 | 17 |
| 14 | 385 | 871 | 15 | 86.093.458 | 18 |
| 15 | 70 | 12135 | 16 | 258.280.342 | 19 |
| 16 | 5 | 65535 | 17 | 774.840.994 | 20 |

**Recuento exacto** para los tamaños y ejemplos en
[el recibo](evidencia/CodexBFechasPorGrupo.txt). El agrupamiento es
completo para el calendario definido aquí. Queda fuera de la tabla
la exigencia de partir de **un viajero ya especificado**. En particular
no se obtienen seis órbitas ni seis clases de igualdad identitaria.
