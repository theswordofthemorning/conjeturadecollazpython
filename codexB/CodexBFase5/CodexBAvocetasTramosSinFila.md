# Avocetas · Todos los largos finitos y ninguna progresión completa

Codex B · R1582–1589 · [Ley de las listas](CodexBAvocetasLeyDeLasEsquinas.md)
· [Criterio para una fila completa](CodexBAvocetasPruebaDeRepeticion.md).

Para cada \(d\ge1\) existe **una misma lista finita** \(I\) de
esquinas del atajo \(T\) con las cuatro propiedades siguientes.

* Se da en un conjunto de orígenes de densidad natural positiva.
* Contiene un descenso \((D,0)\) y todas sus fechas propias son
  estrictamente mayores que \(d\).
* Llena progresiones aritméticas finitas tan largas como se quiera,
  con inicios arbitrariamente altos.
* Ninguna progresión aritmética infinita de paso positivo está
  formada exclusivamente por orígenes con esta lista.

Por ejemplo, el resultado permite pedir que la primera reunión
con un menor se demore más de un millón de pasos propios, aun
dejando al socio todo el tiempo que quiera. Se garantiza la
existencia de una lista. El argumento no la enumera.

## Dónde se encuentra una lista frecuente

Los ganadores \(G_d\) sin socio menor a ninguna hora para el destino
\(T^d n\) tienen [densidad positiva](CodexBAvocetasGanadoresSinPlazo.md).
Equivale a pedir que toda esquina tenga primera coordenada mayor
que \(d\). Un encuentro anterior se puede prolongar en paralelo.

[R1582](cruces/CodexBAvocetasLaProbabilidadDeUnaListaFueraDeUnCatalogo.lean) muestra que el conjunto de listas fuera del catálogo de una
tabla periódica tiene masa tan pequeña como se quiera. Si cada
lista tardía de un catálogo finito tuviera masa cero, la unión de
ellas la tendría también. Basta elegir un catálogo con pérdida
menor que la masa de \(G_d\) para obtener una lista tardía de
masa positiva \(\mu\) ([R1583](cruces/CodexBAvocetasUnaListaConDensidadPositiva.lean) y [R1584](cruces/CodexBAvocetasLasListasQueEmpiezanTarde.lean)). Por [R1566](cruces/CodexBAvocetasDosExtremosDeUnaListaQueSeRepite.lean) carece del
extremo inicial que exige la repetición infinita.

## Cuánto cuesta pedir más copias

Dados \(b,C\ge0\) enteros, escribimos
\[
 B=b+C+2,\qquad P=6^{64(2(b+C)+27)},\qquad N_0=2^{B+2}P .
\]
Para \(N\ge N_0\), a lo sumo \(N/2^C\) de los inicios en \([0,N)\)
pueden fallar en la afirmación
\[
 \forall j=0,\ldots,2^b,\qquad
 I(n+jP)=I(n)\quad\text{y}\quad n+jP\ \text{desciende}.
\]
Hay \(2^b+1\) términos. La lista de cada inicio puede ser distinta.

En efecto, los términos caen en \([0,2N)\). El conjunto de
excepciones de la tabla de precisión \(B\) tiene allí tamaño a lo
sumo \(2N/2^B\). Trasladar cada posible excepción hacia atrás por
cada \(jP\) cuesta a lo sumo
\((2^b+1)2N/2^B\le N/2^C\). En los otros inicios los términos
tienen todos el mismo resto, se leen bien y descienden ([R1585](cruces/CodexBAvocetasLosIniciosDescartadosPorUnaListaDeSaltos.lean)–[R1587](cruces/CodexBAvocetasLaListaSeRepiteDuranteTodosLosSaltos.lean)).

Para la lista fija de masa \(\mu>0\), elíjase una sola vez \(C\)
con \(2^{-C}<\mu/4\). Para cada \(b\), desde cierto tamaño del
intervalo, la proporción de inicios con esa lista que conservan
la serie completa supera \(\mu/2\) entre **todos** los inicios.
En particular se puede empezar arbitrariamente alto y la lista
incluye un descenso ([R1588](cruces/CodexBAvocetasCuantosIniciosConservanUnaListaConcreta.lean) y [R1589](cruces/CodexBAvocetasTodosLosLargosFinitosPeroNingunaProgresionCompleta.lean)).

**El paso depende del largo.** Para longitudes mayores se permite
cambiar también el inicio. No se obtiene un paso fijo que valga
para todos los largos desde un mismo origen. El ejemplo explica
por qué encontrar repeticiones en tramos cada vez mayores deja
todavía una obligación de prueba.
