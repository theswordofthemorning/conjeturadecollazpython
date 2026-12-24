# Avocetas · La frontera exacta para dos primeros cruces

Codex B · R1709–1710 · [Dos prefijos firmes](CodexBAvocetasCrucesEnLaCola.md)
· [Plazos de retorno](CodexBAvocetasRetornos.md)
· [El plazo mínimo](CodexBAvocetasTechoDeLaPareja.md).

Sean dos ramas del atajo que se reúnen, firmes hasta incluir
sus fechas de reunión \(d,k\). Sus pesos allí son \(u,v\). Se
ordenan las ramas para que la primera pendiente sea la mayor.
\[
 \rho=\frac{3^u2^k}{3^v2^d}\ge1.
\]
Fijado \(L\ge\max(u,v)\), se recorren las copias que conservan
ambos prefijos y trasladan en \(3^Lt\) el destino común, para
\(t=0,1,2,\ldots\).

**Hay una copia cuyos primeros cruces ocurren en el mismo paso
de la cola común si y solo si \(\rho<2\).** El criterio incluye
la igualdad de pendientes y excluye la razón dos.

El largo pedido de la cola es \(h=i+1\). Por [R1691](cruces/CodexBAvocetasElUmbralExactoDeLaFaseParaCruzarEnPareja.lean) y [R1709](cruces/CodexBAvocetasMenosDelDobleEsNecesarioYSuficiente.lean), el
largo es posible exactamente cuando
\[
 v\le m_{k+i},\qquad R_{k+i}\in(\rho/2,1],
 \qquad R_j=2^j/3^{m_j},\quad m_j=\lceil j\log_3 2\rceil.
\]
La primera condición vale desde \(i=2v\) como muy tarde.
La segunda es imposible para \(\rho\ge2\). En el caso restante
la franja tiene ancho multiplicativo \(2/\rho>1\) y recibe visitas
en toda ventana de longitud \(a+b\) por [R1708](cruces/CodexBAvocetasUnPlazoFijoParaCualquierPosicionInicial.lean).

[R1710](cruces/CodexBAvocetasCuandoLaFechaDelPrimerCruceVuelveConTresPlazos.lean) deduce la equivalencia, el siguiente largo admisible por
la regla de los tres plazos y una progresión de parámetros
\(t=t_0+2^h n\), \(0\le t_0<2^h\), para cada largo admisible.
A partir de \(n=\max(d,k)+h\) se tienen además los dos primeros
descensos reales, en el mismo destino, por [R1690](cruces/CodexBAvocetasProgresionesConDosPrimerosDescensosEnElMismoDestino.lean).

La cuantificación sobre las copias es existencial. A un parámetro
fijo le corresponde como máximo una de estas fechas. Queda abierta
la cobertura de los parámetros de una familia.
