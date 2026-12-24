# Avocetas · Un calendario para los dos lados del reloj

Codex B · [Período de los dos relojes](CodexBAvocetasPeriodoCorto.md)
· [Las pausas de la guía](cruces/CodexBAvocetasElRitmoDeLasSegundasClases.lean).

En la fecha \(d\) del viajero \(n\), un rival \(x<n\) llega en su
fecha \(k\) si \(T^k x=T^d n\) para el atajo. La pareja \((d,k)\)
es esquina si no hay encuentro en un rectángulo estrictamente menor
con ambos presupuestos a lo sumo \(d,k\). Se cuenta desde cero.

## Una orientación excluye su reflejo

Sea \(m_s\) el menor entero con \(2^s\le3^{m_s}\).
Llamamos activa a la posición \(s\) con
\(2\cdot3^{m_s}\le3\cdot2^s\). Es lo mismo que
\(R_s=2^s/3^{m_s}\ge2/3\) por [R1855](cruces/CodexBAvocetasElRelojDeLasDiferenciasAdmisibles.lean). Las primeras posiciones son

\[
 0,\ 1,\ 3,\ 6,\ 9,\ 11,\ 14,\ 17,\ 19,\ 22,\ 25,\ 28,\ 30,\ldots
\]

Bajo **acuerdo** en todos los subrectángulos hasta la esquina, [R1858](cruces/CodexBAvocetasUnSoloCalendarioParaLasDosFechasDeUnaEsquina.lean)
deduce las siguientes condiciones necesarias.

| Posición del rival | Prueba sobre el calendario |
|---|---|
| Más tarde, \(k>d\) | \(k-d\) activa |
| A la vez | \(0\) activa |
| Antes, \(0<k<d\) | \(d-k+1\) activa |
| \(k=0<d\) | No se impone esta prueba |

En efecto, en la comparación por pendientes existe un primer rival
a esa hora en el destino de fecha \(d\). De lo contrario habría un
rectángulo menor afirmativo o ninguno. Si el rival tiene reloj
positivo, el cociente de pendientes está en \([1,3/2]\) por [R1847](cruces/CodexBAvocetasElPrimerRivalDeLaComparacion.lean).
Al cancelar las potencias comunes se obtiene

* \(w_k(x)=w_d(n)+m_{k-d}\) si \(k\ge d\), por [R1856](cruces/CodexBAvocetasSiElRivalLlegaDespuesLaDiferenciaEstaActiva.lean).
* \(w_k(x)+m_{d-k}=w_d(n)+1\) y \(R_{d-k}\le1/2\) si
  \(0<k<d\), por [R1857](cruces/CodexBAvocetasSiLlegaAntesSeLeeLaDiferenciaMasUno.lean). En ese caso \(R_{d-k+1}=2R_{d-k}>2/3\).

Las identidades se aplican al testigo de la comparación.
Con ausencia de inversión de [R1619](cruces/CodexBAvocetasElEncuentroQueInvierteLasDosPendientes.lean) valen para **cada** testigo real
de la esquina. [R1859](cruces/CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir.lean) identifica la posición activa \(s+1\), para
\(s>0\), con la pausa \(m_{s+1}=m_s\). Por [R1633](cruces/CodexBAvocetasElRitmoDeLasSegundasClases.lean) las activas positivas
se separan por dos o tres. Así, si \(0<d<k\), ver \((d,k)\) impide
ver \((k,d)\) incluso en otro origen, siempre que las dos ventanas
tengan acuerdo.

## El último factor de tres

Sea \(a(g)\) la última posición activa de 0 a \(g\), y
\(b_*(g)=m_{a(g)}\). [R1860](cruces/CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos.lean) demuestra que \(g-a(g)\le2\).
Así, se requieren a lo sumo tres pruebas del calendario.
[R1861](cruces/CodexBAvocetasQuitarElUltimoTritoCuandoLaHoraNoEsPosible.lean) reemplaza el período suficiente anterior por

\[
 P_*(D,g)=2^D3^{b_*(g)}.
\]

Para la ventana rectangular con acuerdo en ambas bases, poner \(g=K\).
Para fecha fija \(d\le D\) y \(K\le d+g\) se conservan las hipótesis
de [R1852](cruces/CodexBAvocetasCuandoDesaparecenTodosLosTritos.lean). Por ejemplo, si \(g=5\), la última hora activa es 3 y
bastan dos tritos frente a los tres de la cota de [R1848](cruces/CodexBAvocetasSoloCuentanLosTritosDelRetraso.lean).
Que una posición esté permitida no garantiza por sí solo una llegada
en ella.
