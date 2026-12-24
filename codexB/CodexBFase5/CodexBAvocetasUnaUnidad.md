# Avocetas · Comparar todos los sufijos con una sola unidad

Codex B · [Exclusión anterior por récords](CodexBAvocetasGuiaSinAdelanto.md)
· [Un adelanto](CodexBAvocetasUnSoloAdelanto.md).

Usamos el mapa abreviado \(T\) en naturales. Si \(Z(x)=2x+1\) y
\(b=x\bmod 2\), entonces \(2Z(Tx)=3^b Z(x)+1\). El uno se agrega
en ambas paridades, lo que permite leer una igualdad desde el final.

## Cuándo una llegada real fuerza ventaja de pendiente

Sean \(x<n\), \(T^k x=T^d n\), \(k\le d\). Para \(i\le k\), llamar
\(u_i\) y \(v_i\) a los pesos de los últimos \(i\) pasos del rival
y del origen, respectivamente. Escribir

\[
  A_i=3^{u_i} Z(T^{k-i}x),\qquad
  B_i=3^{v_i} Z(T^{d-i}n).
\]

Por [R1916](cruces/CodexBAvocetasUnaSolaUnidadEnLasDosParidades.lean), \(A_0=B_0\) y
\(A_{i+1}=2A_i-3^{u_i}\), \(B_{i+1}=2B_i-3^{v_i}\).

* Si \(u_i\le v_i\) para todo \(i<k\), se tiene \(A_k\ge B_k\).
  Además \(2^{d-k} Z(T^{d-k}n)\ge3^{w_{d-k}(n)}Z(n)\).
  Por tanto \(2^{d-k}3^{w_k(x)}Z(x)\ge3^{w_d(n)}Z(n)\).
  Como \(Z(x)<Z(n)\), la pendiente completa del rival supera a
  la del origen por [R1917](cruces/CodexBAvocetasSiNingunSufijoPesaMasGanaElRelojCompleto.lean).
* Si algún \(u_i>v_i\), el sufijo rival tiene al menos un factor
  tres adicional. Siempre que \(3^{w_{d-i}(n)}<3\cdot2^{d-i}\),
  la pendiente de ese sufijo supera a la del origen. Se toma la
  visita \(T^{k-i}x\) como nuevo origen del rival.

Así [R1918](cruces/CodexBAvocetasSiLosPrefijosNoTriplicanHayUnRivalDePendienteMayor.lean) da la implicación de reunión real a ganador por pendiente
cuando todos los prefijos propios tienen pendiente menor que tres.
No se exige altura mínima, separación de potencias ni una cota sobre
\(d\). La visita recortada podría ser mayor que \(n\). No se está
preservando la identidad del rival original.

## Aplicación a las guías

Si \(w_i(n)=m_i\) para \(0\le i\le d\), la pendiente de cada prefijo
es menor que tres por [R1630](cruces/CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco.lean). Por [R1919](cruces/CodexBAvocetasLaGuiaNoNecesitaUnBordeParaExcluirAlRival.lean), que no exista jamás un atajo de
la rama inversa equivale a que **en toda guía, de cualquier largo y
origen, no se llegue desde un menor al destino final en \(k\le d\)**.
Para la vuelta basta la copia grande de [R1896](cruces/CodexBAvocetasTodaLaGuiaOUnSoloAtajo.lean). También cae la
restricción de 301 993 pasos en la exclusión por un récord de [R1901](cruces/CodexBAvocetasUnSoloCertificadoImpideTodosLosAdelantosHastaUnRecord.lean).

La condición \(k\le d\) se usa al emparejar los sufijos. Quedan fuera
las llegadas desde un menor con reloj mayor que la fecha propia.
