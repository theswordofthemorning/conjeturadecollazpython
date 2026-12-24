# Avocetas · Sólo las columnas de un resto

Codex B · 23 de diciembre de 2026 · R980–986 · [Registro](CodexBAvocetasIndice.md).

## La prueba finita de una altura

Fijar \(\ell\ge1,\ P=3^\ell\) y elegir \(0<a<P\) no divisible por
tres. La altura es \(w=\ell+t,\ t\ge0\), y \(D=3^w\). Para cada
\(j=0,\ldots,t\) se pone \(s=t-j\), se toma el único
\(0<r_s<P\) con \(2^s r_s\equiv a\bmod P\), y se generan

\[
           R=3^s(r_s+iP),\qquad 0\le i<2\cdot3^j .
\]

Las cuatro entradas son \(4(R+bD)-1,\ 0\le b\le3\). Cada una tiene
su propio reloj bajo el atajo \(T\), desde 0 hasta un plazo común \(q\).
Se comparan la primera y segunda, y la tercera y cuarta. Se puede pedir
sólo la primera pareja. La lista contiene exactamente

\[
           2\sum_{j=0}^t3^j=3^{t+1}-1
\]

columnas distintas de las \(2D\) originales. La unicidad usa que el
exponente de 3 de cada \(R\) es precisamente \(s\). [R983](cruces/CodexBAvocetasLasColumnasDeUnSoloResto.lean) y [R984](cruces/CodexBAvocetasCuantasColumnasTieneUnResto.lean)
verifican el cálculo del resto, los límites y la cuenta.

**Para cada \(\ell\) fija, Collatz equivale a que la lista pase para
\(t\) arbitrariamente grandes con algún \(q\).** Se puede fijar de
antemano el resto \(a\) o elegir cualquiera de los permitidos en cada
altura. Para \(\ell=6\) a cada lista le corresponde una fracción menor
que \(1/486\) del tablero original. Se mantiene el cuantificador sobre
\(t\), aunque cada control individual es finito.

## Por qué no puede faltar un resto

Se usan la marca de 1 y las [ternas con un bit distinto](CodexBAvocetasDistinta.md).
Si faltan esas ternas en los restos \(z\equiv a\bmod P\) a escala
positiva \(c\) fija, [R980](cruces/CodexBAvocetasUnaTernaEnCadaResto.lean) permite borrar de uno en uno los dígitos
ternarios altos de cualquier \(x\equiv a\bmod P\) sin cambiar \(h(cx)\).
La fila es constante en toda esa progresión.

Ante un fallo de Collatz cada una de las dos clases de bits tendría
representantes en \(6c(a+Pn)-1\), por la construcción de [R502](cruces/CodexBTodasLasClasesEnCadaLinea.lean).
[R981](cruces/CodexBAvocetasArbitrariamenteAltasEnCadaResto.lean) da entonces ternas de desacuerdo a denominadores arbitrariamente
altos para cualquier \(c\) positivo ya fijado. Partiendo de \(c=1\),
la propagación de R977 mantiene \(2^s z\equiv a\bmod P\) a cada altura
posterior. Un máximo finito da en [R982](cruces/CodexBAvocetasTodoRestoEnCadaAlturaGrande.lean) un umbral común a **todos** los
restos unitarios de esa longitud.

Para cada uno de esos restos, [R985](cruces/CodexBAvocetasUnTestEnUnSoloResto.lean) encuentra en la lista una primera
pareja cuyo encuentro queda excluido a cualquier plazo. En el otro
sentido, la solución del tablero completo de R927 resuelve sus listas.
[R986](cruces/CodexBAvocetasCualquierPrefijoTernario.lean) formaliza las cuatro versiones del criterio. No se ha probado que
exista un plazo adecuado a alturas arbitrarias.
