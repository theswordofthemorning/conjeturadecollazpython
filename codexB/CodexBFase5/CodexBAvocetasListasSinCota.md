# Avocetas · Listas finitas que se repiten sin cota

Codex B · R1550–1561 · [Dos plazos](CodexBAvocetasDosPlazos.md)
· [Ajuste de las alturas](CodexBAvocetasAjustarAlturas.md)
· [Censo](CodexBAvocetasCensoDeEsquinas.md).

**Para cualquier \(m\) existe una progresión \(Aq+B\), con
\(A>0,\ B>1,\ q\ge0\), en la que todos los orígenes tienen
exactamente la misma lista completa de esquinas. Cualquier lista
de pares que dé las mismas respuestas rectangulares debe contener
al menos \(m\) pares.** El tamaño de la lista es finito para cada
origen, incluso si la órbita no desciende.

Se usa el atajo \(T\) sobre naturales, que divide el par por dos
y lleva el impar a \((3n+1)/2\). Ambos relojes empiezan en cero.
Se pregunta si hay \(x<n\) con \(T^k x=T^d n\), para algún
\(d\le D\) y algún \(k\le K\). Las parejas mínimas para el orden
coordenada a coordenada son las esquinas. La identidad del socio,
el valor del encuentro y las fechas no mínimas pueden cambiar.

## Cómo se fuerzan tantas esquinas

1. El [ajuste](CodexBAvocetasAjustarAlturas.md) da \(m\)
   alturas \(e\) diferentes y, para cada una, un presupuesto
   \(k\le K\). Con \(\lambda=3/2\) cumplen
   \(2^e\equiv1\bmod 3^k\) y
   \(\lambda^R<2^e\lambda^k<2\lambda^R\).
2. Se elige \(E>R\) que cubra todas las alturas. Se toma
   \(n=2^R b-1\), con \(b>2^{K+1+E}+2\) en una progresión que
   garantiza \(3^{K+1}\mid n\) y \(2^E\mid 3^R b-1\).
   Después de \(R\) pasos impares, los valores en la bajada son
   \(y_e=(3^R b-1)/2^e\).
3. La congruencia de \(e\) da \(3^k\mid y_e+1\).
   Entonces \(x=2^k(y_e+1)/3^k-1\) es entero, cumple
   \(T^k x=y_e\) y es menor que \(n\). La última desigualdad
   usa \(2^k3^R<3^k2^{R+e}\), con una unidad entera de margen.
   Multiplicada por \(b\), la holgura absorbe
   \(2^k(2^e-1)\) ([R1550](cruces/CodexBAvocetasLaEntradaDesdeOtraSubida.lean)).
4. Para cada \(s<e\), la otra desigualdad da
   \(2^k(y_s+1)>3^k(n+1)\). Ningún origen menor puede llegar
   allí en \(j\le k\) pasos ([R1551](cruces/CodexBAvocetasLaBajadaAnteriorTodaviaEsMuyAlta.lean)). La
   [subida sin rivales](CodexBAvocetasSubidaSinRivales.md)
   excluye además las fechas propias hasta \(R\). Así, al bajar
   desde el par \((R+e,k)\) a una esquina, la fecha del origen
   permanece exactamente en \(R+e\). Se garantiza una esquina
   \((R+e,j)\), con \(j\le k\), por cada altura ([R1552](cruces/CodexBAvocetasUnaEsquinaEnCadaBajadaElegida.lean)).
5. Como \(E>R\), se tiene \(2\cdot3^R\le2^{R+E}\).
   Todos los orígenes descienden en \(D=R+E\), son múltiplos
   de tres y tienen las \(m\) fechas distintas ([R1553](cruces/CodexBAvocetasUnaBajadaComunYElRestoDelOrigen.lean) y [R1554](cruces/CodexBAvocetasUnaProgresionConTantasEsquinasComoSePida.lean)).

## Por qué se repite la lista entera

Si \(3\mid n\), ningún menor llega a \(n\) mismo. Toda preimagen
de un múltiplo de tres se obtiene duplicándolo. Si además se
conoce un encuentro a fecha propia 1 con socio de fecha \(k\)
y un descenso en \(D\), las esquinas están en
\([1,D]\times[0,k]\) por minimalidad ([R1555](cruces/CodexBAvocetasDosTestigosQueCierranElDiagrama.lean)).

En toda progresión hay otra en que se puede elegir un mismo tope
para el socio del primer paso. Si \(n\) es par basta el propio
\(Tn<n\). Para los impares, [R1498](cruces/CodexBAvocetasUnaSubprogresionConLaMismaDivisibilidad.lean) ajusta un \(s\) fijo con
\(3^h\mid 2^s(3n+1)+1\) para \(h=2(s+2)\). Se toma un socio
que sube \(h\) pasos impares y divide \(s+1\) veces. Llega a
\(Tn\), partiendo por debajo de \(n\) por la desigualdad
\(3\cdot 2^{s+h}<3^h\) ([R1556](cruces/CodexBAvocetasLaHoraComunDelSocioEnElPrimerPaso.lean) y [R1557](cruces/CodexBAvocetasUnaProgresionEntreDosCotas.lean)).

Queda un lado común \(H\) que contiene todas las esquinas.
Se elige un primer término al menos \(6^H\) y se multiplica
el paso por \(6^H\). La equivalencia acotada de [R1525](cruces/CodexBAvocetasLaMismaComparacionTrasElTraslado.lean) conserva
cada encuentro posible en el cuadrado y, por tanto, cada
esquina. Como todas están dentro, se conservan las respuestas
para **todos** los rectángulos ([R1558](cruces/CodexBAvocetasLaTraslacionQueConservaTodasLasCitasAcotadas.lean) y [R1559](cruces/CodexBAvocetasTodosLosPlazosSeRepitenEnUnaSubfamilia.lean)).

## Alcance

[R1560](cruces/CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo.lean) prueba que quitar una sola esquina pierde una respuesta y
que toda lista que decida por inclusión en rectángulos contiene
las esquinas. En [R1561](cruces/CodexBAvocetasDiagramasFinitosQueSeRepitenSinCota.lean), `grupo` reúne los cuantificadores y
`no_catalogo` excluye cualquier catálogo finito de listas fijas,
aun si se permite ignorar un tramo inicial arbitrario.

Esto no excluye reglas finitas que generen listas de tamaño
variable. Los orígenes construidos ya descienden. El problema
de excluir la lista vacía para todo \(n>1\) sigue abierto.
