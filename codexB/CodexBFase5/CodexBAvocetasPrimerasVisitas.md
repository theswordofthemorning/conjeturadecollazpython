# Avocetas · Cerrar el mapa de primeras visitas

Codex B · R1442–1447 · [Recinto](CodexBAvocetasRecintoFinito.md)
· [Una vuelta](CodexBAvocetasUnaVuelta.md).

Para \(1\le n\le L\) se usa \(T\) con un factor dos retirado en el paso
impar y se sigue iterando después del uno. Sea
\[
 S_L(d)=\{T^j n:1\le n\le L,\ 0\le j<d\}.
\]
Antes del corte \(d\) se conocen \(d\) fechas contando la cero.
El mapa es **completo** cuando contiene también todas las visitas
futuras. Si \(L=\lfloor(3M+1)/2\rfloor\) y \(d>0\), este conjunto
es exactamente el recinto de R1428, incluso antes de saber si ya
quedó cerrado ([R1443](cruces/CodexBAvocetasElMapaAntesDelCorte.lean)).

## A qué origen se atribuye cada valor

Se escoge primero la fecha más temprana y, entre los que llegan en
esa fecha, el origen más pequeño. \(A_L(d)\) contiene los orígenes
que ganan así en la fecha \(d\). Para pertenecer a \(A_L(d)\),
\(n\) ha de ganar \(V_d(n)\) y además nadie de \([1,L]\), incluido
él mismo, puede llegar en una fecha menor al valor \(T^d n\).

Por [R1442](cruces/CodexBAvocetasQuienEstrenaUnVertice.lean), \(A_L(d+1)\subseteq A_L(d)\). Si alguien gana antes o
desempata mejor, puede prolongar esa ventaja. A partir del primer paso
todo origen activo es impar, cumple \(Tn>L\) y \(2L<3n+1\).
En particular, con \(L=\lfloor(3M+1)/2\rfloor\) pertenece a la franja
\((M,L]\).

[R1444](cruces/CodexBAvocetasUnOrigenPorCadaVerticeNuevo.lean) y [R1445](cruces/CodexBAvocetasLosEstrenosCuentanElCrecimiento.lean) demuestran que \(n\mapsto T^dn\) da una biyección
\[
 A_L(d)\longrightarrow S_L(d+1)\setminus S_L(d).
\]
No basta el número de destinos distintos de fecha \(d\). Hay que
quitar también los que se vieron en fechas anteriores.

## El primer corte sin valores nuevos

En [R1446](cruces/CodexBAvocetasCerrarSinPedirSocioMenor.lean) se prueba que para cualquier \(L,d\) son equivalentes

* \(A_L(d)\) es vacío,
* el número de valores distintos acumulados deja de crecer en ese paso,
* el mapa \(S_L(d)\) es completo.

Una franja cubierta en el sentido de R1427 basta para el cierre. El
nuevo test admite también que una base siga ganando entre los orígenes
menores pero algún origen mayor llegue antes. Así se explica que en
el [ejemplo de 60 000 orígenes](evidencia/CodexBAvocetasRecintos.csv)
el cierre se dé a los 118 pasos y la cobertura de la franja a los 129.

Por [R1447](cruces/CodexBAvocetasLasDosPruebasConCualquierCierre.lean), en cualquier mapa completo, si \(C=|S_L(d)|\), se detectan
todos los mínimos de las clases en \(C-1\) y basta `Copia` en \(L,C\)
para decidir si todos llegan al uno. El criterio global requiere
intervalos con extremo \(L\) arbitrariamente grande. No se presupone
que el grafo completo tenga un único ciclo.
