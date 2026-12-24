# Avocetas · Una lista finita de finales común a todos los plazos

Codex B · [La última bajada](CodexBAvocetasUltimaBajada.md)
· [Matriz de un reloj](CodexBAvocetasMatrizDeUnReloj.md)
· [Qué significa el plazo](CodexBAvocetasPlazosUniformes.md).

Para el mapa abreviado en naturales se fija \(E=6,F=131\). En
**todos** los relojes rivales \(H=M+1\) sirve la misma lista de
ternas \((r,b,D)\). Sólo cambian las filas de partida, las distancias
que se ensayan y cuánto se puede caminar antes de entrar en la lista.

## Qué se guarda en una ficha

Sean \(Q=3^{E+1}\) e \(y=Qb+D\). Se exige

* \(1\le r\le F,\ 0\le b<2^r,\ Q\le2D+1,\ 4D+1<(2r+1)Q\).
* Para alguna fase \(1\le\beta<2\), \(I_s(b)\le\beta<3I_s(b)\)
  para \(0\le s\le r\), con \(I_s(b)=2^s/3^{w_s(b)}\).
* \(b\) impar, \(y\) par y \(0<w_s(b)-w_s(y)\le E+1\) para
  \(1\le s\le r\), con igualdad superior en \(r\).
* \(T^s b\ne T^s y\) para \(0\le s<r\) y \(T^r b=T^r y\).

[R2025](cruces/CodexBAvocetasLosDatosDeUnFinalDeLargoAcotado.lean) extrae los datos en la última caída del exceso. Por [R2026](cruces/CodexBAvocetasCadaFinalDelCatalogoSeDecideEnUnRestoBinario.lean)
la condición de salida no cambia al sustituir \(b\) por \(b+t2^r\)
y \(y\) por \(y+Qt2^r\). La igualdad de los destinos se conserva
porque la diferencia de pesos en \(r\) compensa el factor \(Q\).
Si las visitas coincidieran antes, la diferencia de pesos ya sería
\(E+1\) en esa fecha y se podría hacer el mismo traslado allí.
Por [R2027](cruces/CodexBAvocetasSoloSeNecesitanFasesDeLosPropiosUltimosPasos.lean) basta probar como fase el máximo de \(I_0,\ldots,I_r\).
Los extremos superiores son abiertos.

## Cómo se usa

En la [matriz](CodexBAvocetasMatrizDeUnReloj.md) de \(M\) se toma
una fila activa \(u\) y un vecino \(u+j\) con \(j\equiv4\bmod6\),
\(8j\le3M\). Para algún \(i>0,\ i+r\le M\), se pide

\[
 w_i(u+j)=w_i(u)+7,\quad
 T^i u\equiv b\pmod{2^r},\quad T^i(u+j)=2187\,T^i u+D.
\]

Por [R2028](cruces/CodexBAvocetasUnaListaFinitaDeFinalesParaTodasLasReunionesOrdenadas.lean) esto basta para la reunión con pesos iguales a tiempo
\(i+r\), que persiste hasta \(M\). La necesidad se obtiene tomando
una primera reunión ordenada en la fila que realiza la fase.
[R2029](cruces/CodexBAvocetasAlcanzarUnFinalDeLaListaEquivaleALosPlazosUniformes.lean) y [R2030](cruces/CodexBAvocetasLaListaComunNoTieneMasDeCientoTreintaYUnPasos.lean) demuestran que la existencia de tal entrada equivale a
`Plazos (M+1)`. Para la suficiencia no se pide nada sobre el orden
anterior de los pesos.

Toda ficha tiene \(3^E<2^r\) por la condición de fase y el exceso
a compensar. En particular \(10\le r\le131\) y \(D\) es impar entre
1093 y 143 793. Son **cotas** en Lean, no extremos observados.
Todavía se desconoce si se alcanza la lista para algún \(M\).
Este problema de plazos es un paso de la investigación hacia la
finitud, sin equivalencia demostrada con Collatz.
