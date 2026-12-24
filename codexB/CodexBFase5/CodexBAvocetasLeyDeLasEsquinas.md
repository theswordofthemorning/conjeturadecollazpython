# Avocetas · Una ley para la lista completa

Codex B · R1575–1581 · [Los dos relojes](CodexBAvocetasDosPlazos.md)
· [El primer historial](CodexBAvocetasLeyDelPerfil.md).

Para el atajo \(T\) escribimos \(I(n)\) para el conjunto de
[esquinas](CodexBAvocetasDosPlazos.md) de los encuentros de \(n\)
con \(0\le x<n\), con tiempos propios y del socio medidos desde
cero. Se cuentan uniformemente los enteros de \([0,N)\).
El cero se incluye para hacer bloques completos. Su lista es vacía.

**Una sola tabla periódica aproxima la lista completa.** Para
\(B\ge0\) entero ponemos
\[
 H=64(2B+23),\qquad P=6^H,\qquad N_0=2^{B+2}P .
\]
Con el resto \(r=n\bmod P\) se calculan únicamente las esquinas
de \(P+r\) en el cuadrado \([0,H]^2\). Llámese \(I_B(n)\) al
resultado. Para todo \(N\ge N_0\),
\[
 2^B\#\{0\le n<N:I_B(n)\ne I(n)\}\le N.
\]
La misma caja de excepciones sirve para todos los plazos y todas
las preguntas sobre la lista. En ella se incluyen también todos
los orígenes que no hayan descendido en **esa fecha** \(H\).
El tamaño de la tabla limita el uso práctico de la cota.

## Las tres pérdidas

* Se retiran los primeros \(P\) orígenes.
* Se retiran los [orígenes en riesgo](CodexBAvocetasMargenParaTodosLosTiempos.md)
  del corte \(H\), aplicando [R1521](cruces/CodexBAvocetasUnCorteExplicitoParaCualquierPrecision.lean) con \(B+2\).
* Se retiran los orígenes con \(3H\le5w_H(n)\), donde \(w_H\)
  cuenta los pasos impares antes de \(H\).

Cada parte cuesta a lo sumo \(N/2^{B+2}\). Para la tercera,
[R1348](cruces/CodexBAvocetasCuantasSalidasPuedeTenerUnPiso.lean) y [R1490](cruces/CodexBAvocetasUnFactorTresCadaSesentaYCuatro.lean) acotan la cantidad en un bloque de \(2^H\) por
\(2^H/3^{H/64}\). La repetición de los pesos en bloques y la
inclusión del bloque final cuestan un factor de a lo sumo dos
([R1576](cruces/CodexBAvocetasLosPesosGrandesEnUnIntervaloCualquiera.lean)). Para los restantes, \(5w_H<3H\) da
\(3^{w_H}<2^H\) al elevar a la quinta potencia, pues \(27<32\).
Como \(n\ge3^H\) y el sumando afín es menor que \(3^H\), hay
descenso en \(H\) ([R1575](cruces/CodexBAvocetasElPesoNecesarioParaSeguirArriba.lean)).

Fuera de la unión, [R1536](cruces/CodexBAvocetasElDescensoYLaHoraDelPrimerSocio.lean) garantiza que todas las esquinas caben
en el cuadrado. El [período de los tiempos exactos](CodexBAvocetasTablaDelPerfil.md)
permite reemplazar a \(n\) por \(P+r\) dentro de él ([R1577](cruces/CodexBAvocetasUnSoloConjuntoDeExcepcionesParaLosDosRelojes.lean)–[R1579](cruces/CodexBAvocetasUnaTablaPeriodicaParaLasDosFechas.lean)).
Sólo se afirma que la lista de \(n\) está completa. Para el
representante de la tabla basta la pregunta acotada.

## Límite de cualquier pregunta

Para cada propiedad \(A\) de las listas finitas existe la densidad
natural
\[
 \delta(A)=\lim_{N\to\infty}\frac{\#\{0\le n<N:A(I(n))\}}{N}.
\]
La convergencia es uniforme en \(A\). El argumento de
[datos periódicos](CodexBAvocetasLeyDelPerfil.md) aplicado a la
cota anterior da un error a lo sumo \(2^{-B}\) entre \(\delta(A)\)
y la frecuencia exacta de \(A\) en **un período de la tabla de
precisión \(B+1\)** ([R1580](cruces/CodexBAvocetasLaLeyDeLaListaCompletaDeEncuentros.lean)). La lectura finita da un procedimiento
de aproximación cuando \(A\) es decidible sobre los datos finitos.

Para una familia finita de enteros \(r_i,u_i\ge0\) también existe
la ley conjunta de las listas de \(r_i+u_i n\) para el **mismo**
índice \(n\) ([R1581](cruces/CodexBAvocetasLosDiagramasDeTodaUnaFila.lean)). Esto incluye los 6800 padres de módulo
589 824, sin suponer independencia entre ellos.

La densidad cero no excluye un contraejemplo. La aplicación a
[progresiones finitas](CodexBAvocetasTramosSinFila.md) aclara
otra limitación de una lectura por frecuencias.
