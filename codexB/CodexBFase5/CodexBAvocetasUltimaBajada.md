# Avocetas · La última bajada del exceso

Codex B · [Lectura inversa](CodexBAvocetasExcesoSinDistancia.md)
· [Lista común de finales](CodexBAvocetasFinalesFinitos.md).

Se usa \(T(2v)=v,\ T(2v+1)=3v+2\) en naturales. En una reunión
ordenada, la guía \(n\) cumple la [franja](CodexBAvocetasMayorSuma.md)
hasta \(L\), el vecino \(x=n+j\) llega a \(T^L n\) en \(L\) pasos y
el exceso \(h_i=w_i(x)-w_i(n)\) de pasos impares es no negativo
hasta \(L\), con \(h_L=0\). Se toma la **primera** reunión con pesos
iguales. Se suponen \(j>0\) y \(j\ne6\).

## Un límite que sólo se exige al final

Sea `Unica E` la propiedad de que toda reunión ordenada a distancia
positiva con exceso a lo sumo \(E\) se produce a distancia seis. Sea
`Cola E F` la propiedad de que, si \(h_s\le E\) desde \(v\) hasta
\(L-1\), entonces \(L-v<F\). El [lector inverso](CodexBAvocetasExcesoSinDistancia.md)
ya comprobado para \(E=6,F=131\) da ambas. [R2020](cruces/CodexBAvocetasElLectorInversoTambienAcotaLasColasDelEncuentro.lean) y [R2021](cruces/CodexBAvocetasLaUltimaVezQueElVecinoSuperaUnExcesoFijo.lean) usan la
lectura sólo sobre la parte final. Nada se exige al exceso anterior.

Por `Unica` existe una última posición \(i\) con \(h_i>E\). Aplicar
`Cola` desde \(i+1\). El exceso cambia en a lo sumo una unidad por
paso y empieza en cero. Por [R2022](cruces/CodexBAvocetasLaUltimaBajadaDeExcesoDeterminaLasDosParidades.lean) se obtiene

\[
 0<i<L,\quad 1\le r=L-i\le F,\quad h_i=E+1,\quad h_{i+1}=E.
\]

En ese momento \(z=T^i n\) es impar e \(y=T^i x\) es par.

## Una diferencia que ya no depende de la distancia inicial

Escribir \(Q=3^{E+1}\), \(y=Qz+D\). La desigualdad de las
visitas de [R1912](cruces/CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso.lean) da \(Q\le2D+1\). Por [R2023](cruces/CodexBAvocetasLaCuentaQueFaltaDesdeElUltimoCruce.lean) y [R2024](cruces/CodexBAvocetasUnNumeroFinitoDeDesplazamientosAlCruzarElUltimoTecho.lean), con
\(I_s(u)=2^s/3^{w_s(u)}\),

\[
 (4D+1)I_i(x)-I_i(n)
 =\sum_{s=i}^{L-1}(I_s(n)-I_s(x))<2rI_i(n).
\]

En efecto, cada término es a lo sumo la fase \(\alpha\), y el paso
impar de la guía da \(\alpha<2I_i(n)\). Como \(I_i(n)=Q I_i(x)\),

\[
 Q\le2D+1,\qquad 4D+1<(2r+1)Q .
\]

Se acotan juntos el tiempo restante y el desplazamiento \(D\).
El tiempo hasta llegar al cruce sigue libre.
