# Avocetas · Cuánto sobrevive al quitar el plazo del socio

Codex B · R1484–1495 · [Primeros índices](CodexBAvocetasLosDosPrimeros.md)
· [Recuento finito](CodexBAvocetasCensoDeCierres.md).

Sea \(T(n)=n/2\) si \(n\) es par y \(T(n)=(3n+1)/2\) si es impar.
Fijamos \(d\ge1\), sin suponer Collatz. En \(1\le n<N\) contamos

* \(V\), los orígenes para los que ningún \(x<n\) alcanza \(T^d n\)
  en los tiempos \(0,\ldots,d\).
* \(G\), los que siguen ganando aunque el socio pueda llegar
  **a cualquier hora** al mismo destino.

Con \(H=64(d+8)\) y \(h=H-d\), para todo \(N\ge2^H\) vale
\[
 \boxed{\quad \frac{N}{2^{d+2}h}<G\le V\le 2hG.\quad}
\]
Por tanto en cada fecha fija los ganadores sin plazo tienen densidad
inferior positiva. No hace falta decidir la lista completa para
contarlos por debajo. La constante es explícita y muy conservadora.

## Por qué no importa que la espera sea arbitraria

Si \(X,Z\) son finitos y cada punto de \(Z\) se visita desde algún
origen de \(X\), a cualquier hora, para todo \(h\ge0\) se cumple
\[
 |Z|\le |T^h Z|+h|X|.
\]
En efecto, cortamos todas las trayectorias de \(X\) a un tiempo
finito que recoja esas visitas. Sea \(U\) la unión hasta ese corte.
Cada punto de \(U\) procede de \(T^h U\) o de los primeros \(h\)
pasos. Al pasar de \(U\) a \(Z\) la imagen puede perder a lo sumo
\(|U\setminus Z|\) puntos. Esto prueba la desigualdad ([R1484](cruces/CodexBAvocetasLaPerdidaDeUnaImagenFinita.lean)–[R1486](cruces/CodexBAvocetasCuantoPuedeCubrirUnaFamilia.lean)).
No hemos calculado el corte común ni hemos supuesto que las
trayectorias sean finitas.

Tomamos los \(V\) destinos de los ganadores en plazo. Son distintos,
pues dos ganadores no pueden empatar. Para cada uno elegimos el
menor origen \(x\) que lo visita alguna vez. Si \(x=n\), ya gana
sin plazo. Si \(x<n\), llega después de \(d\) y ningún origen menor
puede visitar \(T^d x\), pues podría prolongar su trayecto hasta el
destino. Así los \(G\) ganadores sin plazo cubren los \(V\) destinos.
Por [R1487](cruces/CodexBAvocetasDosListasParaElMismoDestino.lean) y [R1488](cruces/CodexBAvocetasLaComparacionSinRelojParaElSocio.lean),
\[
 V\le |T^{d+h}[0,N)|+hG.
\]

## Cómo escoger una sola fecha posterior

En un bloque de longitud \(2^H\) cada peso aporta una traslación
de la imagen del primer bloque. Hay a lo sumo \(H+1\) pesos.
Por las dos estimaciones de [R1347](cruces/CodexBAvocetasLasDosRazonesDeLaImagen.lean) y [R1348](cruces/CodexBAvocetasCuantasSalidasPuedeTenerUnPiso.lean), cada grupo de 64 pasos
permite ganar un factor tres en las dos cotas del primer bloque.
En particular, si \(I_H=|T^H[0,2^H)|\), [R1489](cruces/CodexBAvocetasLaImagenDeBloquesEnteros.lean)–[R1491](cruces/CodexBAvocetasUnCortePosteriorQueSirveSiempre.lean) dan
\[
 3^{d+8}I_H\le2\cdot2^H,\qquad
 4\cdot 2^d(H+1)I_H\le 2^H.
\]
Para \(M=\lfloor N/2^H\rfloor\ge1\) bastan \(2M\) bloques.
Los \(M2^{H-d}\) extremos positivos de la forma \(2^d j-1\)
en los bloques completos ganan en plazo por [R1465](cruces/CodexBAvocetasLasPrimerasImagenesMaximas.lean). Por tanto
\[
 2|T^H[0,N)|\le M2^{H-d}\le V,\qquad
 N<2M2^H\le2^{d+1}V
\]
([R1492](cruces/CodexBAvocetasColumnasGarantizadasEnCadaBloque.lean) y [R1493](cruces/CodexBAvocetasMenosDeLaMitadEnLaImagenPosterior.lean)). La sustitución da la caja ([R1494](cruces/CodexBAvocetasElCosteDeRetirarElPlazo.lean)) e infinitos
ganadores por fecha ([R1495](cruces/CodexBAvocetasInfinitosGanadoresAunSinPlazo.lean)).

**Qué queda abierto.** Se ha probado que para cada fecha hay
orígenes arbitrariamente altos que ganan. Un contraejemplo mínimo
requeriría el mismo origen \(n>1\) ganando en todas las fechas.
Tampoco se afirma que \(G/N\) tenga límite ni que la desigualdad
sea ajustada a la escala de los datos.
