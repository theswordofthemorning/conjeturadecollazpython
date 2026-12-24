# Avocetas · Un solo origen y el último instante rival

Codex B · [Los plazos uniformes](CodexBAvocetasPlazosUniformes.md)
· [El perfil por los dos lados](CodexBAvocetasDosSentidos.md)
· [Matriz de visitas](CodexBAvocetasMatrizDeUnReloj.md).

Fijar \(H>0\). Tomar **cualquier** origen \(n\) por encima de
`borde H` que tenga el perfil inverso hasta \(H+1\) y la guía
directa hasta \(H-1\). Por [R1934](cruces/CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna.lean) estos orígenes ocupan una progresión
completa por encima de ese borde. El mapa \(T\) es el abreviado.

[R1954](cruces/CodexBAvocetasUnaSolaColumnaUnRelojExactoYUnOrigenLibreDeEleccion.lean) da la siguiente equivalencia exacta.

\[
 \operatorname{Plazos}(H)\quad\Longleftrightarrow\quad
 \exists d<H,\ \exists x<n,\qquad T^H x=T^d n .
\]

El reloj del rival se toma **exactamente en \(H\)**. Incluso se
puede exigir que \(H-d\) sea una [hora activa](CodexBAvocetasHorasActivas.md).
También equivale a pedir alguna reunión en el rectángulo \(H-1,H\).

## Por qué sirve cualquier representante

El caso finito de [R1943](cruces/CodexBAvocetasLaPreguntaDePlazoFijoEsUnaListaFinita.lean) proporciona un par \(u,u+j\) de largo
\(L<H\). Al bajar la fase al mayor \(I_i(u)\), con \(0\le i\le L\),
se sigue en la franja. Como \(1\le I_i(u)<3/2\), el peso \(w_i(u)\)
es \(f_i=\lfloor i\log_3 2\rfloor\). La fase es así
\(\alpha=2^i/3^{f_i}\) y \(i+1\) es activa por [R1952](cruces/CodexBAvocetasEnElMayorInversoEmpiezaLaGuiaDirecta.lean).

Poner \(d=H-1-i\). En el perfil inverso de \(n\) hay un \(z\)
con \(T^i z=n\), \(z\equiv1\bmod3\). Continuar \(d\) pasos por
la guía de \(n\). Por [R1931](cruces/CodexBAvocetasProlongarLaRamaInversaConLaGuiaDirecta.lean) los \(H-1\) pasos completos tienen la
fase \(\alpha\). [R1953](cruces/CodexBAvocetasUnaDistanciaProduceUnEncuentroEnElUltimoPasoDelRival.lean) traslada la pareja a \(z,z+j\) en \(L\) pasos
y prolonga la reunión con pesos iguales hasta \(H-1\). Como
\(z+j\equiv2\bmod3\), se puede anteponer un paso impar al rival.
La ventaja en pendiente es estricta y el borde garantiza un menor.
La ida queda probada en un destino anterior en exactamente \(i+1\)
pasos al reloj rival.

La vuelta usa [R1933](cruces/CodexBAvocetasLaMismaPruebaProtegeElRectanguloDeLosDosRelojes.lean) y [R1939](cruces/CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes.lean). Basta cualquier encuentro real en ese
rectángulo para forzar la condición finita y, por ella, plazos propios
uniformes para todos los presupuestos fijos.

El examen sigue siendo uno por cada \(H\). Al cambiar \(H\) también
puede cambiar el origen.
