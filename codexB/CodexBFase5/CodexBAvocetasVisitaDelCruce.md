# Avocetas · El tiempo hasta la ficha y la altura al entrar

Codex B · [Lista del lector](CodexBAvocetasCuentaDelLector.md)
· [Las dos fronteras de tiempo](CodexBAvocetasSumasLargas.md)
· [Cita sin cola común](CodexBAvocetasFichaDelRival.md).

El mapa \(T\) divide por dos una vez en cada paso, después de aplicar
\(3x+1\) si la entrada es impar. Sea \(T^k x=T^d n\) con \(x<n\)
y \(n\) una guía de peso mínimo hasta \(d\). Se supone \(k\le d\),
\(d>0\) y \(T^{k-1}x\ne T^{d-1}n\). Por [R2059](cruces/CodexBAvocetasElTiempoYLaAlturaDeLaUltimaVisitaGrande.lean) hay un \(r<k\)
y un desplazamiento \(D\) tales que

\[
  10\le r\le131,\quad T^{k-r}x=2187\,T^{d-r}n+D,\quad
  3767\le D\le80989,\quad 2\nmid D,\quad 3\nmid D.
\]

Se mantienen la ficha correspondiente y las cotas de tiempo siguientes.

| Alcance | Pasos adicionales del lector \(i\) | Fecha de la visita \(k-r\) |
|---|---:|---:|
| Lean sin censos externos | \(\ge107\,882\) | \(\ge107\,883\) |
| Con [dos millones de distancias](CodexBAvocetasFasesPorDistancia.md) | \(\ge52\,733\,276\) | \(\ge52\,733\,277\) |

La segunda columna se lee hacia atrás desde una entrada de la lista,
la última hacia delante desde el propio rival. Para \(k>d\) valen
las mismas cotas si existe \(K\ge k\) con \(n>\mathrm{borde}(K)\)
y perfil inverso hasta \(K+1\). En la igualdad se usa la visita
alineada \(z\ge n\), que sigue siendo \(T^{d-r}n\) cuando \(r\le d\).

## Justificación

[R2054](cruces/CodexBAvocetasComprobarUnaCondicionEnTodosLosPuntosSinImprimirlos.lean) y [R2055](cruces/CodexBAvocetasLosLimitesDeLosDesplazamientosDeLasEntradas.lean) comprueban las dos cotas de \(D\) en el núcleo
para cada punto. [R2057](cruces/CodexBAvocetasElEstadoDeLaListaYLaVisitaEnElMismoCorte.lean) identifica el desplazamiento de la ficha
con el del estado inverso en el cruce de la pareja real.
Por [R2056](cruces/CodexBAvocetasLaDuracionPendienteDesdeCualquieraDeLosPuntos.lean), si se descarta el plazo \(H\), cada continuación que
abre requiere \(i+r\ge H\). Para la visita del propio rival se
tiene además \(k>H\) por [R2058](cruces/CodexBAvocetasLaCitaEntraEnLaListaDespuesDeLosDosHorizontesReducidos.lean). En ambos casos se resta el límite
\(r\le131\). Los dos horizontes de [R2019](cruces/CodexBAvocetasLaFronteraExactaDeLaSumaYLaProteccionDeLosRelojes.lean) se mantienen separados
porque sólo el segundo usa un censo externo.
