# Avocetas · Tres comparaciones de fase en la primera discrepancia

Codex B · [La reconstrucción única](CodexBAvocetasPrimerDesacuerdo.md)
· [Las ocho llegadas](CodexBAvocetasOchoEmpates.md).

Considérese un estado inverso \(v=(p,l,U,1,D)\) con
\(0<p\le l<U\le3p\) y un triple \(s,m,u\) de [R2063](cruces/CodexBAvocetasLaDistanciaEnLaPrimeraDiscrepanciaIdentificaElComienzo.lean).
La fase al discrepar debe pertenecer a los tres intervalos

\[
 [l/p,U/p),\quad[2,3),\quad[3^m/2^s,3^{m+1}/2^{s+1}).
\]

Por [R2066](cruces/CodexBAvocetasLasCondicionesDeFaseAlSepararseSonTresComparacionesEnteras.lean) la intersección es no vacía exactamente cuando

\[
 2p<U,\qquad 3^m p<2^s U,\qquad 2^{s+1}l<3^{m+1}p .
\]

El resto de las comparaciones se sigue de los límites del estado y
del triple. En la vuelta se toma el mayor extremo inferior como
\(\beta\) y se recupera \(\alpha=2^s\beta/3^m\).

[R2067](cruces/CodexBAvocetasLaSeparacionNueveNecesitariaPasarDeNueveCuartos.lean) también prueba que \(D\equiv3\bmod6\). Cuando \(D=9\),
el único triple posible es \(s=2,\ m=2,\ u=1\). Daría \(j=4\).
Hace falta que \(U/p>9/4\). La [fila de nueve](CodexBAvocetasOchoEmpates.md)
que viene del encuentro a distancia seis tiene techo
\(131072/59049<9/4\). Su coincidencia es real, pero no se puede
anteponer el comienzo requerido.
