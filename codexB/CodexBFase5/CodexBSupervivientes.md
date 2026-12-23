# R81 · Qué permiten tachar los encuentros a 44 que las 39 plantillas conservaban

Codex B · 22-12-2026 · [Las 39 plantillas](CodexBPatrones.md) · [Crecimiento](CodexBExpansion.md)

**Demostrado en Lean.** Sea x cualquier viajero de cualquiera de
los 6800 padres. En el grupo de x de la red de 44 hay **infinitos
mínimos distintos de la red de 14 y 28**. A lo sumo uno sigue siendo
mínimo al considerar la red de 44. Por tanto, en cada grupo hay
infinitos viajeros que las 39 plantillas conservarían y la red de
44 permite tachar. El enunciado incluye cada grupo que pudiera
contener un contraejemplo a Collatz.

Aquí el mínimo de un grupo es el menor viajero de W que contiene.
El criterio del menor contraejemplo permite tachar al mayor en una
reunión con un positivo menor. Una tachadura por sí sola no prueba
que el viajero llegue a 1.

## Por qué hacía falta otra prueba

Que un grupo nuevo sea infinito podría explicarse por un único grupo
antiguo infinito. Hay que contar cuántos grupos antiguos distintos
entran en la misma franja de valores.

1. Un enlace antiguo \(T^d w=3y+1\), para \(d=14,28\), da la reunión
   \(T^{d+1}w=T y\). Así, cada grupo antiguo está contenido en uno
   de la red de 44.
2. Todos los miembros de un mismo grupo antiguo que son a lo sumo K
   tienen un punto común de su propia red que es a lo sumo \(2^{28}K\).
   Para dos rutas se quita la cola compartida. Si las últimas piezas
   tienen longitudes distintas, la [bifurcación inversa](cruces/CodexBBifurcacionInversa.lean)
   obliga a que una sea la primera pieza de su ruta. El extremo queda
   acotado por un paso de 28 desde un viajero de tamaño a lo sumo K.
   Se fija luego un viajero de referencia y se elige el mayor de los
   encuentros acotados que alcanza. Por el orden de sus salidas, todos
   los demás de tamaño a lo sumo K llegan a él.
3. Para ese punto común c y una duración n en unidades de 14 hay a lo
   sumo un origen w. Además
   \(19683^n(w+1)\le16384^n(c+1)\) y \(19683^4>2\cdot16384^4\).

[Primeros dos pasos](cruces/CodexBPuntoComunDeLasUves.lean),
`dentro`, `existe`, `final_comun` y `unico`.
[Conteo por duración](cruces/CodexBUnaUvePorFecha.lean), `altura`,
`franja` y `reduccion`.

En \(N<2^a w,\ w\le2^b N\), se cumple
\(c+1<2^{28+b+a}(w+1)\). Se deduce \(n<4(28+b+a)\). **Un grupo
antiguo puede aportar a lo sumo 460 viajeros** a la franja de R80
con \(a=43,\ b=44\). Esto vale aunque tenga infinitos viajeros
fuera de la franja.

## Cuántos candidatos se eliminan

Sea \(z=T^{16}x\). Sea D la cantidad de viajeros hasta \(2^{44}N\)
inclusive en el grupo de x que son mínimos antiguos y dejan de ser
mínimos a 44. Para todo \(N\ge z\),

\[
 N^3\le \big(103040000(D+1)\big)^4 z^3 .
\]

En efecto, cada uno de los grupos antiguos en la franja aporta un
mínimo menor o igual al techo de la franja, aunque dicho mínimo
pueda estar por debajo de la franja. El factor 103040000 es
\(460\cdot224000\), y se suma uno por el posible mínimo nuevo.
[Prueba](cruces/CodexBSupervivientesDelMismoGrupo.lean), `uno_solo`,
`cantidad`, `tachados` y `arbitrarios`.

La variante `por_radio` usa los vecinos a n enlaces y cuenta
mínimos por debajo de \(2^{44(n+1)}x\). El límite se aplica al
valor del mínimo. No se promete que se lo vea dentro de esos n
enlaces.

## Límite de la mejora

Hay [linealmente muchos grupos a 44](CodexBSaltoDeComponentes.md).
Quitar infinitos candidatos de cada grupo deja todavía un mínimo
por grupo. El paso a 45 es distinto, pues allí ya se recupera la
relación completa de encuentro. No se sabe si tiene una sola clase.
