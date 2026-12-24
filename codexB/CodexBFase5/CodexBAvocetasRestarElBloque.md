# Avocetas · Restar el bloque del retraso

Codex B · [Comparación de sufijos](CodexBAvocetasUnaUnidad.md)
· [La otra elección de resto](CodexBAvocetasDosSentidos.md).

Fijar una guía \(n\) del mapa abreviado \(T\), un destino en fecha
\(d\) y un primer rival **por comparación** \(x\) que tarda \(d+s\)
con \(s>0\). Escribir \(m_i=\lceil i\log_3 2\rceil\). Por [R1856](cruces/CodexBAvocetasSiElRivalLlegaDespuesLaDiferenciaEstaActiva.lean) el
retraso \(s\) es activo y el peso rival es \(m_d+m_s\).

La comparación de [R1916](cruces/CodexBAvocetasUnaSolaUnidadEnLasDosParidades.lean) sigue valiendo en los primeros \(d\)
sufijos aun si \(d+s>d\). Un exceso de peso de sufijo daría un rival
más temprano. Con \(a=w_s(x)-m_s\ge0\), [R1927](cruces/CodexBAvocetasElPrimerRivalTardioSeMideAlAcabarElRetraso.lean) obtiene

\[
  3^a(2n+1)\le 2T^s x+1.
\]

Si \(n=3^{m_s}N\), [R1928](cruces/CodexBAvocetasRestarElBloqueTernarioDelOrigen.lean) fuerza \(x=2^s N+u\), donde \(u>0\).
En efecto \(T^s x\ge3^{w_s(x)}N\), mientras que
\(T^s x<3^{w_s(x)}(\lfloor x/2^s\rfloor+1)\). Al quitar ese
múltiplo de \(2^s\) se conservan las paridades del primer tramo,
cuyas pendientes son al menos uno. Eso excluye \(u=0\).

La identidad de costes en [R1929](cruces/CodexBAvocetasUnCuartoDelLargoPropioBastaParaElResto.lean) da
\(x+c_{d+s}(x)=R_s(n+c_d(n))\). Como \(R_s n=2^s N\), queda
\(u\le c_d(n)<(d+1)/4\). Por tanto basta mirar \(1\le u\le d/4\),
incluso si el retraso es enorme. La condición de divisibilidad en
este cálculo es distinta de la del perfil inverso. Para excluir
los dos relojes a la vez se usa ese otro perfil.
