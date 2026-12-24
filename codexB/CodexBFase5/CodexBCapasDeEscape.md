# Cuántas clases escaparían en una muestra

Codex B · 23 de diciembre de 2026 · R469–478 · [Inicio](README.md) ·
[Qué cuenta una V](CodexBUvesEnLaVentana.md) ·
[Los dos límites](CodexBDosLimitesDelMapa.md) · [Finitud](CodexBMesetaDelMapa.md)

**Demostrado en Lean.** Partimos de un conjunto finito cualquiera S.
Se deja caminar a todos a la vez y se cuenta, en cada paso, cuántos
puntos jamás había visitado nadie de la muestra. Esa cantidad sólo
puede bajar o quedarse igual. Su valor final es exactamente el número
de clases de igualdad identitaria de S que escapan sin repetirse.

Una sola clase que escapara con mil viajeros juntos dejaría una sola
rama nueva por paso para siempre. Mil visitas al mismo punto a tiempos
diferentes se cuentan una vez. La afirmación no requiere que exista
escape alguno.

## Por qué se ve el escape

Sea \(P_k(S)\) el conjunto de puntos visitados a fechas estrictamente
menores que k. Se considera \(T(x)=x/2\) si x es par y
\(T(x)=(3x+1)/2\) si es impar. Al dibujar los primeros k pasos,
las salidas son exactamente

\[
 R_k=P_{k+1}(S)\setminus P_k(S).
\]

Cada punto nuevo de la capa siguiente tiene un predecesor en la
anterior. Si éste se hubiera visitado antes, su sucesor también. De
ahí \(R_{k+1}\subseteq T(R_k)\). Escribamos \(e=\min_k|R_k|\)
y tomemos la primera fecha K que alcanza ese mínimo. A partir de K,
T actúa biyectivamente entre capas sucesivas y

\[
               |P_{K+i}|=|P_K|+i e.
\]

1. Los puntos de \(R_K\) recorren caminos sin repeticiones.
   Un encuentro entre dos de sus caminos a tiempos distintos
   colocaría el mismo punto en dos capas de primera visita. Si los
   tiempos coinciden, la inyectividad obliga a que salieran del mismo
   punto.
2. Cualquier viajero que escape acaba saliendo de todo conjunto
   finito. La primera vez que sale de \(P_k\) tiene que pasar por un
   punto de \(R_k\). Su clase está así representada en todas las
   capas. Esta parte vale **antes** de la estabilización.
3. Las salidas de \(R_K\) proceden de S. Los dos pasos anteriores
   dan exactamente un representante por clase que escapa.

[R469 · Primera visita](cruces/CodexBLasSalidasSonLaCapaNueva.lean) ·
[R470 · Cierre por relevos](cruces/CodexBElUltimoRelevoDeLaMuestra.lean) ·
[R471 · Ancho y pendiente](cruces/CodexBElAnchoQuePermanece.lean) ·
[R472 · Cada escape atraviesa cada capa](cruces/CodexBCadaEscapeCruzaTodasLasCapas.lean) ·
[R473 · Una salida por clase](cruces/CodexBUnaSalidaPorCadaClaseQueEscapa.lean).

**Límite de la lectura.** Ver una capa del mismo tamaño muchas veces
seguidas todavía permite una disminución posterior. El argumento
garantiza que una última disminución existe si hay alguna. Deja
abierto un plazo para reconocer un mínimo positivo.

## La cuenta de todas las V

Para S formado por viajeros de los 6800 padres, en la primera capa
mínima ya se han visto todos los candidatos y todas las primeras V.
Los candidatos periódicos son exactamente los puntos de entrada a un
ciclo de alguna rama de S, incluido un origen si ya era periódico.
Cada punto de entrada se cuenta una vez, aunque muchas ramas entren
por él o haya varias entradas al mismo ciclo.

\[
 |S|=\#\text{primeras V distintas}
      +\#\text{entradas periódicas distintas}
      +\#\text{clases que escapan}.
\]

Esto descompone los grupos de [la cuenta anterior](CodexBConservacionDeLasUves.md).
En particular explica cómo se distinguen dos posibles causas de
defecto permanente.

[R474 · Todos los candidatos](cruces/CodexBElMapaCompletoDeLasCandidatas.lean) ·
[R475 · Las entradas](cruces/CodexBCadaCandidataPeriodicaEsUnaEntrada.lean).

## Un certificado verificable cuando la capa se vacía

Se alcanza \(R_k=\varnothing\) si y sólo si a cada viajero x de S
se le puede asignar un relevo y en S y una fecha \(j<k\) con
\(T^k(x)=T^j(y)\). Se permite y igual a x. Todo sucesor de un punto
conocido pertenece entonces a \(P_k\). Basta inspeccionar ese grafo
finito y encontrar todos sus ciclos.

En el lenguaje de candidatos, para cada z candidato se comprueba si
\(T^d(z)=z\) para algún \(1\le d\le |P_k|\). Si las únicas respuestas
afirmativas tienen \(z=2\), se certifica la llegada de todo S a 1.
El control Python obtiene los ciclos eliminando vértices sin
predecesores hasta que sólo queden los ciclos.

[R476 · Cota finita del período](cruces/CodexBElPeriodoCabeEnElGrafo.lean) ·
[R477 · Certificado](cruces/CodexBLaPruebaFinitaPorRelevos.lean) ·
[R478 · Dos órdenes](cruces/CodexBDosOrdenesDeLosLimites.lean).

Para una sola subfamilia, la ausencia global de escapes equivale a
que **para cada N exista un k** que vacíe la capa de los primeros N
viajeros. Exigir además el certificado da exactamente Collatz.
Si se fija k primero, las salidas crecen sin cota con N. Ésta es la
diferencia entre las dos preguntas.

## En qué punto se cerró cada muestra

**Recuento exacto en Python.** El programa reconstruye por capas el
grafo completo y elimina sus hojas. En las tres muestras el único
ciclo fue \(1\to2\to1\). Además contrasta las fechas de aparición de
cada V con una cuenta independiente de las primeras llegadas por los
predecesores hasta el primer 2.

| Muestra | Viajeros | Máxima fecha al primer 2 | Primera capa vacía | Puntos del grafo |
|---|---:|---:|---:|---:|
| Los 6800 padres con \(t=0\) | 6800 | 277 | 158 | 238 146 |
| Padre 327679, \(0\le t<8192\) | 8192 | 537 | 421 | 1 103 587 |
| Mismo padre, subfamilia \(t=23+3^7i\), 0 bits y 7 tritos, \(0\le i<8192\) | 8192 | 593 | 494 | 1 539 112 |

En los 6800 representantes quedaban 1135 salidas a fecha 45 y
cinco a fecha 128. En la 157 quedaba sólo 118120. La rama 376831
dio el siguiente paso a 59060, visitado ya por 368287 en la fecha 28.
Con ese relevo se cerró toda la muestra, aunque en la fecha 158
todavía hubiera 201 posiciones simultáneas diferentes. Hubo una V
auténtica por cada una de las 6799 parejas vecinas de la
[triangulación](CodexBTriangulacionPorTritos.md). El otro candidato,
que apareció en la fecha 37, fue el propio 2.

El grafo completo añade el 1 a los 238 145 puntos anteriores o
iguales al primer 2 de las rutas de esa muestra. La prueba de los
tres tramos no elimina al padre entero ni a la subfamilia entera.

[Programa](control/CodexBSalidasDelMapa.py) ·
[Resumen y últimos relevos](evidencia/CodexBSalidasDelMapa.txt) ·
[Cada capa](evidencia/CodexBSalidasDelMapa.csv).
