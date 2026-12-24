# Avocetas · La ficha del propio rival

Codex B · [Finales finitos](CodexBAvocetasFinalesFinitos.md)
· [La excursión](CodexBAvocetasAlturaYDuracion.md)
· [Recuento de las fichas](CodexBAvocetasRecuentoFinales.md).

En el mapa abreviado \(T\), sea \(n\) una guía de peso mínimo
hasta \(d\). Tómese **cualquier** \(x<n\) que llegue en \(k\)
pasos a \(T^d n\), con \(k\le d\). Supóngase \(d>0\) y que las
visitas inmediatamente anteriores son distintas. Por [R2035](cruces/CodexBAvocetasLaUltimaExcursionAntesDeUnaCitaSinColaComun.lean) hay
\(10\le r\le131,\ r<k\), y un desplazamiento impar \(D\), con
\(1093\le D\le143793\) y \(3\nmid D\), tales que

\[
 T^{k-r}x=2187\,T^{d-r}n+D .
\]

Además \((r,T^{d-r}n\bmod 2^r,D)\) pertenece a la lista de [R2028](cruces/CodexBAvocetasUnaListaFinitaDeFinalesParaTodasLasReunionesOrdenadas.lean).
Se sitúa así la excursión de [R2000](cruces/CodexBAvocetasLaAlturaYLaDuracionDeLaExcursionQueHariaFalta.lean) en los últimos 131 pasos de
una primera cita. La afirmación no depende de que el rival sea el
más rápido de todos los que salen de abajo.

## Qué ocurre con una parte final común y con los retrasos

Si las dos visitas anteriores ya coincidían, [R2031](cruces/CodexBAvocetasLosPasosComunesTrasUnaReunionAlineada.lean) y [R2032](cruces/CodexBAvocetasElMismoRivalPasaPorUnaFichaDeLaLista.lean)
conservan la posición de la reunión al apartar los pasos comunes.
En la referencia alineada de [R1996](cruces/CodexBAvocetasUnRivalConCualquieraDeLosDosRelojesSePuedeAlinear.lean) se apartan \(p\) pasos y se
entra en la ficha \(p+r\) pasos antes del destino original.
Las últimas \(\min(p,d)\) fechas anteriores son compartidas. Si
\(p+r\le d\) el referente del cruce es \(T^{d-p-r}n\).
En otro caso se garantiza una visita de referencia \(z\ge n\)
en la prolongación inversa.

Por [R2033](cruces/CodexBAvocetasAntesDeUnaPrimeraCitaElRivalEntraEnLaListaComun.lean) y [R2035](cruces/CodexBAvocetasLaUltimaExcursionAntesDeUnaCitaSinColaComun.lean) esto también funciona para \(k>d\) bajo la
hipótesis adicional de un \(H\ge k\) con \(n>\mathrm{borde}(H)\)
y el perfil inverso de largo \(H+1\). La condición sobre las visitas
anteriores con \(d>0\) fuerza \(p=0\).

## Descarte común

Una visita múltiplo de tres sólo puede venir de un paso par.
Por inducción todos los pasos anteriores serían pares y la visita
no podría superar a su origen. En la ficha el valor del rival es
\(2187z+D>x\), de modo que \(3\nmid D\). En la matriz de plazos
también se descarta \(3\mid D\) porque el vecino ya lleva siete
impares más. [R2034](cruces/CodexBAvocetasElDesplazamientoDeUnRivalRealNuncaEsMultiploDeTres.lean) y [R2036](cruces/CodexBAvocetasLaListaSePuedeRecortarAntesDeBuscarLasEntradas.lean) prueban ambas aplicaciones.
