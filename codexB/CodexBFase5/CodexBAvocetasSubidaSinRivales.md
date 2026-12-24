# Avocetas · Un rectángulo entero sin rivales durante la subida

Codex B · R1537–1540 · [Dos plazos](CodexBAvocetasDosPlazos.md).

Para el atajo \(T\) sobre los naturales, elija \(R,K\ge0\) y un origen
\(n>0\) con \(2^R\mid n+1\) y \(3^K\mid n\). Entonces
\[
 \forall\,0\le d\le R,\quad \forall\,0\le j\le K,\quad
 \forall\,x<n,\qquad T^j x\ne T^d n.
\]
Los dos plazos son independientes. Se puede dar al rival un plazo
mucho mayor que al origen. Cada par de plazos da infinitos ejemplos
por el teorema chino de los restos.

## Una franja que no se puede alcanzar desde abajo

Para \(3^\ell\mid n\) y cualquier entero \(C>0\), se cumple
\[
   T^\ell[0,n)\ \cap\ [Cn,C(n+1))=\varnothing .
\]
Escribimos \(w_j(x)\) para el número de pasos impares, con
\(2^j T^j x=3^{w_j(x)}x+e_j(x)\) y \(0\le e_j(x)\le3^j-2^j\).
Para \(x=r+2^\ell q\), \(0\le r<2^\ell\), sea
\(A=3^{w_\ell(r)}\). Se tiene
\[
            T^\ell x=T^\ell r+Aq,\qquad 0\le T^\ell r<A .
\]
La cota estricta se prueba por inducción en la forma
\(z<2^j b\Rightarrow T^j z<3^{w_j(z)}b\). El primer paso
lleva a un valor menor que \(2^{j-1}3^{z\bmod2}b\) ([R1537](cruces/CodexBAvocetasElResiduoDeLaImagenSigueDebajo.lean)).

Si \(T^\ell x\) cayera en la franja, como \(A\mid n\), resultaría
\(Aq\ge Cn\) y \(T^\ell r<C\). Además \(x<n\) obliga a
\((2^\ell C)q<Cn\le Aq\), así que \(2^\ell C<A\). Luego
\(Ar\le2^\ell T^\ell r<2^\ell C<A\). Sólo queda \(r=0\), con
\(A=1\), imposible. Es [R1539](cruces/CodexBAvocetasUnaFranjaInaccesibleDesdeMenores.lean).

## Por qué ningún socio alcanza la subida

En los primeros \(d\le R\) pasos de \(n\) se alcanza el máximo
afín \(2^d(T^d n+1)=3^d(n+1)\). Si \(j\le d\), un menor no llega
a esa altura por [R1465](cruces/CodexBAvocetasLasPrimerasImagenesMaximas.lean). Si \(j=d+\ell\) y se produjera la reunión,
\(z=T^\ell x\) cumpliría \(T^d z=T^d n\). Para
\(C=3^{d-w_d(z)}\), la fórmula afín y la cota de \(e_d(z)\)
dan \(Cn\le z<C(n+1)\) ([R1538](cruces/CodexBAvocetasLaFranjaQueExigeUnaSubidaMaxima.lean)). Pero \(\ell\le K\) y por tanto
\(3^\ell\mid n\). Se contradice la exclusión anterior ([R1540](cruces/CodexBAvocetasNadieSeAdelantaDuranteLaSubida.lean)).

Este rectángulo no garantiza separación a plazos ilimitados.
Su utilidad es reservar la subida sin que una visita anterior
anule las [esquinas de la bajada](CodexBAvocetasAjustarAlturas.md).
