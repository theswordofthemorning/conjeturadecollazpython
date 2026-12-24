# Avocetas · El comienzo se lee en la primera discrepancia de paridades

Codex B · [El camino inverso](CodexBAvocetasCaminoInverso.md)
· [La prueba de fase](CodexBAvocetasClaveDelDesacuerdo.md)
· [Las ocho llegadas a igual peso](CodexBAvocetasOchoEmpates.md).

Sea \(T(2v)=v,\ T(2v+1)=3v+2\). En la primera reunión ordenada
de la franja se parte de \(n,n+j\), \(j\equiv4\bmod6\).
Escribir \(j=2^s u\) con \(u\) impar. Se cuentan los pasos desde
cero, de modo que el índice de la primera discrepancia es \(s\).

**[R2060](cruces/CodexBAvocetasElPrimerBitDistintoSeLeeEnLaDistancia.lean).** En las primeras \(s\) fechas las paridades coinciden.
Si la reunión ocurriera antes de la discrepancia, la identidad
afín mantendría una distancia positiva. Tras \(s\) pasos el vecino
lleva los mismos \(m=w_s(n)\) impares y está exactamente a

\[
 D=3^m u .
\]

La nueva distancia es impar. El orden de pesos obliga a que la guía
sea par y el vecino impar en esa posición. Por [R2061](cruces/CodexBAvocetasLaFaseYElPesoDeLaPrimeraDivergencia.lean) y [R2062](cruces/CodexBAvocetasElExponenteTernarioQuedaFijadoPorLaFechaDeDivergencia.lean),
la fase original \(\alpha\) y la normalizada \(\beta\) cumplen

\[
 1\le\alpha<3/2,\qquad 2\le\beta<3,\qquad 2^s\beta=3^m\alpha.
\]

Por tanto \(4\cdot2^s<3\cdot3^m\) y \(3^m<3\cdot2^s\), con
\(m=\lceil s\log_3 2\rceil>0\). En particular, las fechas cuyo
multiplicador \(3^m/2^s\) no excede \(4/3\) quedan excluidas.

## La reconstrucción es única

Por [R2063](cruces/CodexBAvocetasLaDistanciaEnLaPrimeraDiscrepanciaIdentificaElComienzo.lean), \(3\nmid u\), luego \(m\) es la valoración ternaria
exacta de \(D\). Para ese \(m\), las cotas anteriores permiten a lo
sumo dos valores consecutivos de \(s\). Pasar de uno al siguiente
duplica la distancia y cambia el resto cuatro a dos módulo seis.
Así, \(D\) determina **a lo sumo un** triple \((s,m,u)\) y una sola
distancia inicial \(j\), aun si se cambia el intervalo de fase.

## Un criterio que descuenta el prefijo

[R2064](cruces/CodexBAvocetasLaAperturaSePuedeBuscarEnElPrimerDesacuerdo.lean) y [R2065](cruces/CodexBAvocetasRecuperarLaReunionEnteraDesdeElPrimerDesacuerdo.lean) permiten parar el lector al llegar al primer desacuerdo.
Sea \(v\) el estado alcanzado en \(k>0\) pasos hacia atrás desde la
reunión. Se pide \(q=1\), una reconstrucción de \(D\) como la anterior
y que el intervalo del estado contenga alguna \(\beta\) admisible.

La existencia de tal estado con \(s+k<H\) equivale a `Plazos H`.
Para la vuelta se construye una guía de fase \(\alpha\) de largo
\(s+k\). En \(s\) la fase impone el peso \(m\) y la distancia \(D\).
[R2042](cruces/CodexBAvocetasLaLecturaInversaTambienCertificaEnSentidoDirecto.lean) realiza los pasos restantes. La comprobación sólo necesita
[tres comparaciones enteras](CodexBAvocetasClaveDelDesacuerdo.md)
una vez identificada la clave.
