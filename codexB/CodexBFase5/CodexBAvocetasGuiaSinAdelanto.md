# Avocetas · Cuántas guías protege un certificado inverso

Codex B · [Un adelanto basta](CodexBAvocetasUnSoloAdelanto.md)
· [Criba entera](CodexBAvocetasCribaDeLaRama.md).

En el mapa abreviado \(T\), sea \(n>1\) con \(w_i(n)=m_i\) para
cada \(0\le i\le d\). La pregunta es si existe algún \(x<n\)
con \(T^k x=T^d n\) y \(k\le d\). Fijamos el destino de la guía.

* [R1899](cruces/CodexBAvocetasElExtremoDeLaDerechaEsUnaFaseRecord.lean) obtiene una fecha récord \(D\) de dos fracciones vecinas
  que encierran \(\log_3 2\). El extremo superior \(s/D\) cumple
  \(R_i<R_D\) para \(0<i<D\), por descomposición entera de las
  diferencias de exponentes.
* [R1900](cruces/CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos.lean) da el acuerdo entre la comparación y la reunión real en la
  guía desde el mismo \(n\). Para \(d\ge13\) se aplica la banda de
  dos novenos, pues las paridades mínimas no tienen dos ceros juntos.
  Se cubre \(d\le301\,993\) sin hipótesis externa. Para quitar este
  límite se usa la hipótesis explícita de Rhin.
* [R1901](cruces/CodexBAvocetasUnSoloCertificadoImpideTodosLosAdelantosHastaUnRecord.lean) demuestra que `Dura (D-2)` excluye para **todo** \(d\le D\)
  un ganador por comparación en \(k\le d\). El empate de relojes se
  excluye por [R1895](cruces/CodexBAvocetasUnPrimerRivalDeLaGuiaNoPuedeEmpatarElReloj.lean). Un adelanto se reproduce en la guía de largo
  \(D\) y deja al menos dos pasos de ventaja, contradiciendo el
  certificado en el extremo inverso de largo \(D-1\).
* [R1902](cruces/CodexBAvocetasLaGuiaSinRivalTempranoHastaCincuentaMilQuinientosOcho.lean) comprueba en el núcleo de Lean los pares con extremo inferior
  \(79335/125743\) y extremos superiores \(31867/50508\) y
  \(111202/176251\).

La [medición a 65 536](CodexBAvocetasCribaDeLaRama.md) implica
`Dura 50506` por [R1885](cruces/CodexBAvocetasUnaSolaFronteraParaLaPruebaInversa.lean). Con ella queda excluido el rival real
para \(d\le50\,508\), **incluidas todas las copias binarias**.
La premisa numérica viene de dos cálculos externos. Los pasos
de transferencia están formalizados. El segundo récord requiere
`Dura 176249`.

La exclusión se refiere al punto \(T^d n\). Siguen siendo posibles
los encuentros con reloj rival más largo que la fecha del destino
elegido. Tampoco se han cubierto los orígenes ajenos a la guía.
