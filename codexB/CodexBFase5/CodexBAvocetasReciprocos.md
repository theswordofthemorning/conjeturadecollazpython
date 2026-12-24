# Avocetas · Una cota de 79 para los recíprocos

Codex B · R1346–1351 · [Perdices, cálculo anterior](../../depuracion/perdices20261007/PerdicesColisiones.lean)
· [Contar por pesos](CodexBAvocetasFirmes.md).

En una órbita de un natural \(n>0\) por el atajo \(T\), **si todos los
valores son distintos**, para todo entero \(K\ge0\) se tiene
\[
                    \sum_{j=0}^{K-1}\frac{1}{T^jn}\le79 .
\]
[R1351](cruces/CodexBAvocetasSetentaYNueveParaLosReciprocos.lean) prueba la cota para todas las sumas parciales. Al ser sumandos
positivos también acota la serie infinita. Perdices ya había demostrado
la convergencia con cota \(3\cdot2^{100}\). Rehacemos la cuenta en las
definiciones de Avocetas con todas las alturas y un descuento en los
bordes. No se supone la existencia de tal órbita.

## Una cota para cada altura

En la imagen de \(0\le i<2^d\) por \(T^d\), con \(w\) entradas impares,
cada destino es menor que \(3^w\). Las palabras con \(5w<3d\)
dan a lo sumo \(3^{\lfloor3d/5\rfloor}\) destinos. Para las otras
sumamos \(3^w2^{d-w}\) sobre todos los orígenes. Da \(5^d\) porque
cada nuevo bit añade una continuación de cada paridad. Cada palabra
de peso alto aporta al menos \(108^{d/5}\), como se ve elevando a
la quinta potencia ([R1346](cruces/CodexBAvocetasDosSumandosParaLaImagen.lean) y [R1347](cruces/CodexBAvocetasLasDosRazonesDeLaImagen.lean)).

Por \(27\cdot30^5\le2^5\cdot29^5\) y
\(5^5\cdot51^5\le2^5\cdot50^5\cdot108\), la imagen tiene a lo sumo
\[
     2^d(a^d+b^d),\qquad a=29/30,\quad b=50/51
\]
elementos ([R1348](cruces/CodexBAvocetasCuantasSalidasPuedeTenerUnPiso.lean)). Fijemos \(K\). Si \(A_d\) cuenta las fechas
\(0\le j<K\) con \(T^jn<2^d\), aplicar \(T^d\) sobre esas visitas
es inyectivo por la hipótesis. Luego \(A_d/2^d\le a^d+b^d\)
([R1349](cruces/CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion.lean)).

## Descontar la frontera

Sea \(S_d\) la suma de los recíprocos de las \(A_d\) visitas. Al
pasar a \(d+1\) entran \(A_{d+1}-A_d\) visitas, cada una de valor
al menos \(2^d\). Por tanto
\[
  S_{d+1}-A_{d+1}/2^{d+1}
    \le S_d-A_d/2^d+a^{d+1}+b^{d+1}.
\]
[R1350](cruces/CodexBAvocetasRestarLaFronteraDelAnillo.lean) prueba esta desigualdad. Se comienza en \(S_0=A_0=0\).
Las dos sumas geométricas parciales valen
\(29(1-a^d)+50(1-b^d)\). Devolver \(A_d/2^d\) cuesta a lo sumo
\(a^d+b^d\), de modo que \(S_d\le79\). Para las primeras \(K\)
visitas se toma \(d\) tan grande que todas queden incluidas.
