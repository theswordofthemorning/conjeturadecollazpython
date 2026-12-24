# Avocetas · Qué excepciones se repiten

Codex B · R1418–1426 · [Período del socio](CodexBAvocetasPeriodoDelSocio.md)
· [Ramas de ceros](CodexBAvocetasRamasDeCeros.md).

En los enteros positivos, \(T\) divide por dos al par y lleva al impar a
\((3n+1)/2\). La órbita continúa al pasar por el uno. Llamemos \(V_d(n)\)
a que ningún \(x<n\) llegue a \(T^d n\) en \(k\le d\) pasos de \(T\).
La fecha cero cuenta. Una copia alta de \(n\) en ese corte es
\(n+2^d b\), con \(b\ge1\). Al aumentar \(d\), cambia la copia.

## Dos respuestas que terminan por fijarse

* La base \(n\) termina respondiendo según `Fondo`, esto es,
  \(V_d(n)\) para todo \(d\). Una pérdida se conserva al prolongar.
* **Todas** las copias altas terminan respondiendo según `Permanente`,
  esto es, `Elegida` en todo corte. Esa prueba compara primero los
  multiplicadores de los caminos que alcanzan el destino y desempata
  por origen. Si la rama permanece, cada copia alta gana desde el
  principio. Si falla en \(j\), basta \(d\ge 2j\) para que pierdan todas.
  En efecto, el cociente al proyectar al piso \(j\) es por lo menos
  \(2^{d-j}>j\), suficiente para que rija la comparación de pendientes.

[R1418](cruces/CodexBAvocetasUnaColumnaDesdeSuPrimeraPerdida.lean) y [R1419](cruces/CodexBAvocetasLaRespuestaFinalDeTodasLasCopias.lean) dan estas afirmaciones, con estabilización simultánea
sobre cualquier conjunto acotado de bases. No se ha calculado en general
la fecha a partir de la cual eso sucede.

Una **excepción persistente** es una base que gana mientras pierden todas
sus copias altas en cada fecha suficientemente grande. Por [R1425](cruces/CodexBAvocetasLaExcepcionQueNoSeVa.lean)
equivale a `Fondo` y ausencia de `Permanente`. Incluso basta encontrar
fechas arbitrariamente altas con la base ganadora y la primera copia
perdedora. Una sola discrepancia a fecha fija no da esa conclusión.

## Qué ocurre en una clase

Dos orígenes son de la misma clase cuando sus trayectorias se juntan,
con fechas posiblemente distintas. Sea
\[
 A(n)=\{x:\exists k\le d,\ T^k x=T^d n\},\qquad a(n)=\min A(n).
\]
La relación es transitiva. Por [R1420](cruces/CodexBAvocetasElMinimoEnteroDeLasLlegadas.lean), \(a(n)\) siempre es de fondo,
y \(n\) lo es exactamente cuando coincide con \(a(n)\). Una base de
fondo mayor que uno jamás llega al uno. El cero no se junta con un
positivo.

Si la trayectoria se repite, se puede esperar vueltas completas.
Así \(A(n)\) coincide con toda la clase y su mínimo es su única base
de fondo. La repetición también elimina la rama `Permanente`.
Por tanto **cada clase cíclica tiene exactamente una excepción
persistente**, la de menor origen de toda su cuenca. Puede estar
antes del ciclo. La clase del uno aporta el uno. Existe un ciclo
positivo distinto del habitual si y sólo si existe tal excepción
mayor que uno **con repetición**. Véanse [R1421](cruces/CodexBAvocetasCuandoUnaLlegadaSeAdelanta.lean), [R1422](cruces/CodexBAvocetasUnOrigenPermanentePorCuencaCiclica.lean) y [R1426](cruces/CodexBAvocetasUnaSolaColumnaPorCadaCiclo.lean).

Si hay fuga, la trayectoria es inyectiva. Para una base de fondo \(x\)
de esa clase, [R1423](cruces/CodexBAvocetasElSiguienteDeUnaClase.lean) da el sucesor exacto entre las bases de fondo
de la misma clase,
\[
 x < a(Tx)\le Tx\le (3x+1)/2.
\]
En efecto, \(A(Tx)\) pide llegada estrictamente adelantada respecto
a \(x\). La propia base no la consigue sin repetición. Cualquier
base de fondo mayor de esa clase tiene que conseguirla, pues en el
orden temporal opuesto perdería ante \(x\). El mínimo hace el resto.
En una clase repetitiva, en cambio, \(a(Tx)=x\).

Si escapa \(n\), para cada \(M\ge n\) tomamos la última base de fondo
de la clase que no exceda \(M\). Existe por \(a(n)\le n\). Su sucesora
obliga a que
\[
 (M,\lfloor(3M+1)/2\rfloor]
\]
contenga una base de **esa misma clase** que gana a todas las fechas
([R1424](cruces/CodexBAvocetasUnaFugaTocariaCadaIntervalo.lean)). Esto separa las dos preguntas. La ausencia de ganadores en
una sola franja ya impide la fuga desde su base. Dentro de una clase
que se fuga no hemos excluido excepciones persistentes.

El [recinto finito](CodexBAvocetasRecintoFinito.md) permite
reconocer las excepciones a plazo explícito cuando se cubre una franja.
