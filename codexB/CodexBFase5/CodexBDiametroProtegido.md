# R95–96 · Un rodeo por el padre 639 y el mapa completo de los pasos

Codex B · 22-12-2026 · [El cruce](CodexBVeintiochoYUno.md) · [Seis tablas](CodexBSeisTablas.md)

Un viajero está **protegido** aquí si está aislado en la red de
[39 plantillas](CodexBPatrones.md) y es mínimo en la
[ventana de 16](CodexBVeintePatrones.md). Un paso lleva de Y a
un viajero menor X mediante el cruce de 28 y 1 de R90. Los dos
extremos deben estar protegidos. Preguntamos por la existencia de
un paso para cierto par de padres. Se elige el viajero de partida.

**Demostrado en Lean.** Entre dos padres siempre bastan dos pasos
protegidos. A veces hacen falta los dos. Se puede usar siempre el
mismo padre intermedio, por ejemplo 639. El paso intermedio también
corresponde a un entero positivo concreto y estrictamente menor.

## Por qué esta vez se necesita un rodeo

Tomemos 91 y 2715. Los dos padres admiten el cruce directo de R90
si se prescinde de la protección. El peso y la columna sólo permiten
el sufijo 927. De ahí se obtiene, para toda posible llegada X,
\(X=P_{2715}(587+3^8 n)\). En esa subfamilia de 8 tritos
\[
 T^5X=T^{16}P_{136863}(183+2^{11}n).
\]
El viajero de la derecha es menor. La ventana de 16 ya tachaba al
segundo. Eso imposibilita el paso directo entre protegidos.

En cambio se puede ir de 91 a 639 y de 639 a 2715 sin que las
reglas anteriores detecten a ninguno de los tres. Una ejecución
entera, con la misma fila en ambos pasos, es

| Padre | Viajero |
|---:|---:|
|91|975577649936984398291009627|
|639|938670759886645562378748543|
|2715|903160087280685226982967963|

El primero llega en 55 pasos al punto que el último alcanza en uno.
La construcción de [UnaFlechaImposible](cruces/CodexBUnaFlechaImposible.lean)
prueba la obstrucción universal. El [ejemplo calculado](evidencia/CodexBDiametroProtegido.txt)
usa los sufijos del cuadro definitivo, que también sirven para
intercalar 639.

## Una lista entera con protección

En un cruce que sale de Y, R92 asegura que Y no tiene salida antigua.
Se elige la llegada X para que no tenga entrada antigua ni vecino
menor en la ventana de 16. Si X vuelve a cruzar, está aislado
automáticamente. Si X es el último, se impone que \(T^{16}X\) sea
múltiplo de 4096. Eso excluye a la vez las salidas antiguas y un
nuevo cruce. Los primeros tres tritos del índice inicial se eligen
como en R92.

Sea \(r_0,\ldots,r_m\) la lista solicitada y sea L el número de
pasos tras insertar los intermedios necesarios. Hay una subfamilia
entera en la que se realiza exactamente esa lista ampliada, la
cadena se detiene en el último y **todos** los viajeros quedan
protegidos. Raíz → padre inicial → \(27L+12\) bits y 3 tritos.
Raíz → padre final → 12 bits y \(17L+3\) tritos. La reunión es en
las fechas \(27L+1\) y 1. Para la variante que siempre intercala 639
se tiene \(L=2m\). No es preciso que los pasos elegidos sean entre
padres distintos.

El [certificado de 639](cruces/CodexBPorSeiscientosTreintaYNueve.lean)
se apoya en [la excepción ternaria](cruces/CodexBUnaExcepcionTernaria.lean)
y [la salida de peso once](cruces/CodexBReservaDeOnce.lean).
[ListaProtegida](cruces/CodexBListaProtegida.lean) compone las reservas
y da la parada exacta. [DiametroProtegido](cruces/CodexBDiametroProtegido.lean)
prueba `lista`, `cita` y `minimo`.

## El criterio de cinco niveles

Para salir del padre r importa su bloqueo B. Para llegar al padre s
importa su entrada E. El paso directo es posible **si y sólo si**
\(B(r)\le E(s)\). Por tanto se intercala 639 sólo donde falla esa
desigualdad. Para una lista con los padres requeridos en ese orden,
cada par consecutivo que falla obliga a insertar al menos un
intermedio. Esta receta usa exactamente ese número.

* \(E(s)=4\) salvo en la columna \(s\bmod9=6\), donde se usa
  \(\min(4,\nu_2(s+1)-2)\).
* \(B(r)=0\) para pesos distintos de 11. Para peso 11 se pone
  \(g=T^{16}r\) y se lee la primera fila aplicable.

| Condición sobre g | B |
|---|---:|
| Residuo 4 o 7 módulo 9 |4|
| Residuo 5, 11, 14 o 20 módulo 27 |3|
| Residuo 8, 17, 62 o 71 módulo 81 |2|
| Residuo 10, 19, 37, 46 o 73 módulo 81 |1|
| Demás casos |0|

Las categorías son de los padres. Por ejemplo 91 tiene B igual a
2 y 2715 tiene E igual a 0. En cambio 639 tiene B igual a 0 y E
igual a 4.

### Una elección común a cada casilla admisible

La tabla da el sufijo \(T^{16}Y\bmod2048\) según el peso inicial y
el resto módulo 9 del padre final. En la casilla 11 y 6 hay que
aplicar la prueba anterior. En las otras 29 se puede ir directamente.

| Peso | 0 | 1 | 3 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|
|11|303|1823|235|927|297|
|12|683|1223|25|583|59|
|13|2|28|74|385|179|
|14|8|1459|917|1154|532|
|15|32|280|725|1416|1621|
|16|128|908|168|208|853|

Para los pesos 12 a 16 las llegadas de la tabla caen en 159
residuos de X módulo 2187 que evitan ambas reglas anteriores.
Para el peso 11 y las columnas 0, 1, 3, 7 se controla el residuo
módulo \(3^9\). En las columnas 1 y 6 una posible entrada larga
desde un viajero U obligaría a
\(2T^{16}Y=3T^{16}U+1\), imposible por los residuos de W con peso
inicial 11. Las tablas auxiliares son certificados finitos
verificados sobre la lista completa.

La casilla restante es la única en que el paso protegido puede
fallar. En ella, escribir \(T^{16}Y=927+2048j\) obliga a
\(X=330+729j\), pues \(T^{11}(927)=991\) con peso 7.
Los cuatro tritos bajos de g fijan j módulo 81. Si \(B>E\), un
vecino menor llega en 16 al valor de X en la fecha \(B+3\).
Bastan 51 padres testigo. Si \(B\le E\), el examen inverso de
todas las entradas a 16 excluye un vecino menor.

**Demostrado en Lean.** La [suficiencia](cruces/CodexBEnlaceDeLosNiveles.lean)
es para una subfamilia completa. La [necesidad](cruces/CodexBObstaculoDeLosNiveles.lean)
ya vale para un solo cruce con X mínimo en la ventana de 16.
[El criterio para listas](cruces/CodexBListasDeCincoNiveles.lean)
dice algo más que la simple compatibilidad de etiquetas. La existencia
de un único ejemplo protegido equivale a la existencia de toda la
subfamilia con parada exacta. Una cadena de etiquetas compatible
puede ser tan larga como se desee. La cadena real de cualquier
viajero fijo termina por descenso estricto.

* [Definiciones](cruces/CodexBCincoNiveles.lean) ·
  [sufijos](cruces/CodexBSufijosProtegidos.lean) ·
  [separación en peso once](cruces/CodexBSeparacionDeOnce.lean) ·
  [exclusión de entradas](cruces/CodexBEntradasDeLosNiveles.lean).
* [Lectura de 16](cruces/CodexBLecturaDeLosNiveles.lean) ·
  [garantía](cruces/CodexBDestinoDeLosNiveles.lean) ·
  [testigos](cruces/CodexBTablaDeLosObstaculos.lean).

## El cuadro de los padres

Fila de bloqueo B y columna de entrada E del **mismo** padre. Se
cuentan los padres con esa pareja de etiquetas.

| B \ E | 0 | 1 | 2 | 3 | 4 | Total |
|---:|---:|---:|---:|---:|---:|---:|
|0|178|178|176|140|4098|4770|
|1|12|12|12|9|235|280|
|2|17|17|17|13|326|390|
|3|31|31|31|24|628|745|
|4|26|26|26|20|517|615|
|Total|264|264|262|206|5804|6800|

**Recuento exacto demostrado en Lean.** Sobre los \(6800^2\) pares ordenados, se puede
ir directamente en 44 759 070. En los 1 480 930 restantes se necesita
un rodeo. Los 4098 padres con B igual a 0 y E igual a 4 pueden hacer
el papel del 639 en cualquier lista. Estos son recuentos de pares
que admiten una construcción y no proporciones de viajeros.

**Mínimo de tipos.** Si se usa una sola etiqueta para un padre tanto
al salir como al llegar, se necesitan exactamente **25 etiquetas**.
Todas las casillas están ocupadas. Dos niveles diferentes de salida
se distinguen eligiendo una entrada entre ambos. Dos niveles de
entrada distintos se separan de modo análogo por una salida. Por eso
cualquier etiqueta que decida la existencia de todos los pasos
directos tiene que distinguir los 25 pares. Este mínimo clasifica
esa relación concreta. Las seis tablas contestan la pregunta sobre
el índice de un viajero y las 39 la de la red de uves antigua.

[Tabla comprobada](cruces/CodexBTableroProtegido.lean) ·
[Recuento de pares e intermedios](cruces/CodexBCuentaDeRodeos.lean) ·
[Prueba del mínimo de 25](cruces/CodexBVeinticincoTipos.lean).

### Cómo obtener una ruta o un testigo

```sh
python3 -IB control/CodexBDiametroProtegido.py --par 91 2715
python3 -IB control/CodexBDiametroProtegido.py --lista 91 2715
python3 -IB control/CodexBDiametroProtegido.py --lista 327679 111 65535 327679 --fila 2
python3 -IB control/CodexBDiametroProtegido.py --lista 327679 111 --por639
python3 -IB control/CodexBDiametroProtegido.py --tabla
```

[El control](control/CodexBDiametroProtegido.py) verifica las
136 000 combinaciones de padre y tipo de destino, la proyección
de las entradas antiguas a 17 tritos y las llegadas a 16.
Contrasta además 6800 recorridos de ida y vuelta. La opción
`--tabla` devuelve un CSV en la salida estándar.

**Muro que permanece.** Una ruta existe para una subfamilia elegida.
Si ya se fijó el entero de partida, el compañero y su etiqueta están
determinados. Hay que justificar por separado por qué un hipotético
menor contraejemplo tendría que caer en una de las subfamilias que
se pueden tachar.
