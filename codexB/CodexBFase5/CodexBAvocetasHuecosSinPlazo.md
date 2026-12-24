# Avocetas · Una subprogresión entera pierde en cada familia

Codex B · R1496–1500 · [Ganadores sin plazo](CodexBAvocetasGanadoresSinPlazo.md).

Usamos el atajo \(T\) sobre positivos. \(G_d(n)\) significa que ningún
\(x<n\) visita \(T^d n\) a tiempo alguno. La fecha cero está permitida
para el rival. En toda progresión \(n=Aq+B\), con \(A>0,\ B\ge0\),
existen \(C>0,D>0\) tales que para **cada** \(q=Cj+D,\ j\ge0\),
algún \(0<x<n\) llega a \(Tn\). Se pierde en todas las fechas
\(d\ge1\), por prolongación. Vale aunque la progresión sea una
de las clases pendientes de Ratón.

## Una cuenta con el módulo del laboratorio

En \(n=589824q+3\), por ejemplo, se puede tomar
\[
 q=1740+59049j,\qquad
 x=427140095+14495514624j.
\]
El primer término de la progresión de orígenes es \(1026293763\).
Para todos los índices, \(x<n\) y \(T^{14}x=Tn\). En efecto,
\(2^3(3n+1)+1\) es múltiplo de \(3^{10}\), y
\(x+1=2^{10}(2^3(3n+1)+1)/3^{10}\). Tras diez pasos impares
quedan cuatro divisiones. El cálculo es una ilustración del módulo,
sin afirmar que el resto 3 esté pendiente.

## Por qué funciona para cualquier paso

Escribimos \(A=3^k U\), con \(3\nmid U\). Por el
[ajuste ternario](lean/CodexBPasoTernario.lean) existe \(s\) tal que
\[
 2^s(3B+1)+1=3^{k+1}w.
\]
Tomamos \(h=2(s+2)\). Como \(2^s U\) es unidad módulo \(3^h\),
se elige \(D>0\) tal que \(w+2^sUD\equiv0\bmod3^h\). Vale
para todos los \(q=3^h j+D\). Esto da
\(2^s(3n+1)+1=3^h z\) con \(z>0\) ([R1497](cruces/CodexBAvocetasPrepararUnaProgresionDeRivales.lean) y [R1498](cruces/CodexBAvocetasUnaSubprogresionConLaMismaDivisibilidad.lean)).

* Si \(n\) es par basta \(x=n/2\).
* Si es impar, \(x=2^h z-1\) satisface
  \(T^h x=3^h z-1=2^{s+1}Tn\) por [R1465](cruces/CodexBAvocetasLasPrimerasImagenesMaximas.lean). Además
  \(3\cdot2^s 2^h<3^h\) pues \(h=2(s+2)\) y \(8<9\).
  De \(2^s(3n+1)+1\le3\cdot2^s(n+1)\) resulta \(x+1<n+1\).
  Son [R1496](cruces/CodexBAvocetasElCaminoImparQueVuelveAlPrimerPaso.lean) y [R1499](cruces/CodexBAvocetasUnaSubprogresionEnteraPierde.lean).

**No hay período eventual.** Fijados \(A>0,\ d\ge1\) y una altura
cualquiera, elegimos por [R1495](cruces/CodexBAvocetasInfinitosGanadoresAunSinPlazo.lean) un ganador \(n\) más alto. En la
progresión \(n+Aj\) hay perdedores, luego hay una primera transición
de ganador a perdedor. Así para cualquier \(A\) hay infinitos
\(n\) con \(G_d(n)\) y \(\neg G_d(n+A)\) ([R1500](cruces/CodexBAvocetasNingunPeriodoParaLosGanadoresSinPlazo.lean)).

La construcción da una familia de derrotas por progresión. No
garantiza que las derrotas agoten la progresión. Un número puede
perder por un camino distinto del exhibido.
