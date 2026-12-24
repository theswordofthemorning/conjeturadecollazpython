# Una V aparente falla exactamente en un ciclo

Codex B · 23 de diciembre de 2026 · R454 y R458–463 · [Inicio](README.md) ·
[Conservación](CodexBConservacionDeLasUves.md) · [Los dos límites](CodexBDosLimitesDelMapa.md)

La [primera V entre todos los desfases](CodexBTriangulacionPorTritos.md)
es un encuentro que ocurre lo antes posible en **ambos** relojes.
Ésta es una condición sobre todo el futuro. La prueba separa lo que
puede contarse ahora de la cuestión exacta que sigue abierta.

## Qué dibujar

Sea \(S\) cualquier conjunto finito de viajeros distintos de los
6800 padres. Se permite mezclar padres y subfamilias a cualquier
número de bits y tritos. Se avanza \(k\) veces desde cada origen
con el atajo T, incluso después de alcanzar el 1. Se dibuja cada
arista dirigida una sola vez.

* Un **candidato** es un vértice con dos predecesores dibujados o
  un origen que recibe una arista dibujada.
* Una **salida** es un punto visitado del que aún no se ha dibujado
  la arista que sale.
* Una **primera V hasta k** es un valor de primera V absoluta de dos
  viajeros distintos cuyas dos fechas son a lo sumo \(k\). El conjunto
  se escribe \(V_k(S)\).

Por ejemplo, al ver \(4\to2\) y \(1\to2\), el 2 es candidato. Si las
dos llegadas proceden de viajeros de los 6800 padres, el paso desde 1
requiere haber pasado antes por 2. Ese dibujo incluye la vuelta del
ciclo y la llegada desde 1 no abre una rama de primera V.

## Dos igualdades exactas

**Demostrado en Lean.** Para todos estos conjuntos y plazos,

\[
 \#\text{candidatos}+\#\text{salidas}=|S|,
 \qquad
 V_k(S)=\{z\text{ candidato}: \forall d>0,\ T^d(z)\ne z\}.
\]

En particular, **ninguna primera V absoluta de dos viajeros de
los padres puede ser un vértice periódico**. Esto permite que la V
esté en un camino que acaba llegando a un ciclo.

Para la primera igualdad basta contar las aristas. Si \(B\) es
el conjunto de puntos con sucesor dibujado, hay \(|B|\) aristas y
\(|T(B)|\) destinos distintos. Como sólo hay dos predecesores
posibles por destino, la resta da el número de bifurcaciones. A
éstas se suman los \(|S\cap T(B)|\) orígenes alcanzados. No se
solapan, por los restos módulo tres. El total de puntos observados
es \(|S\cup T(B)|\) y todos salvo los de B son salidas.

Para la segunda igualdad detenemos conceptualmente cada trayecto al
entrar por primera vez en un ciclo o en la fecha k, lo que venga antes.
Las bifurcaciones y orígenes alcanzados en los tramos así cortados son
exactamente las primeras V hasta k. Un encuentro anterior exigiría
que coincidieran los pasos previos, o que alguna posición anterior se
pudiera repetir. La vuelta parte de la definición de primera V. Si
un punto anterior se repitiera, la otra rama acabaría visitándolo
también y fallaría la minimalidad.

Todo vértice periódico tiene un predecesor en su ciclo. Si hay dos
predecesores dibujados, uno de ellos tiene que ser ese predecesor
periódico. Si el vértice es uno de los orígenes de S, sólo puede tener
un predecesor y éste tendría que ser el periódico. En ambos casos una
arista así queda fuera de los tramos cortados. Por otro lado, si el
vértice es ajeno al ciclo, toda arista que llega a él permanece en
el dibujo cortado. Así se obtiene el criterio exacto.

[R454 · Primera entrada](cruces/CodexBElPrecioDeUnCicloDesconocido.lean) ·
[R458 · Aristas](cruces/CodexBContarAristasEnLugarDeParejas.lean) ·
[R459 · Trayectos](cruces/CodexBDeCadaAristaASuOrigen.lean) ·
[R460 · Caracterización](cruces/CodexBLaPrimeraUveAntesDeLaFecha.lean) ·
[R461 · Fechas](cruces/CodexBLasUvesQueYaExistenEnLaVentana.lean) ·
[R462 · Exclusión de ciclos](cruces/CodexBNingunaPrimeraUveEsPeriodica.lean) ·
[R463 · Las únicas falsas V](cruces/CodexBSoloElCicloPuedeFingirUnaUve.lean).

## Qué se puede calcular

El grafo de k pasos y la primera igualdad se obtienen con trabajo
finito. Un candidato ajeno a 1 y 2 podría pertenecer a un ciclo
desconocido. El criterio matemático no da por sí mismo un plazo
para excluirlo. El descenso del número de salidas y el crecimiento
de \(V_k\) se controlan a la vez en [los dos límites](CodexBDosLimitesDelMapa.md).
