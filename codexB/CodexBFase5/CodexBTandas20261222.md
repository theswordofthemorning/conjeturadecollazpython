# Tandas del 22 de diciembre y relevo de Codex B

Fase 5 · 22 y 23 de diciembre de 2026 · Hora de Santiago (UTC−3)

[Notas por tanda](CodexBNotas.md) · [Relaciones](CodexBRelaciones.md) · [Recibo de Lean](evidencia/CodexBCrucesFase5.txt)

**La sesión llegó a R628.** El 22 a las 22:05 Omar pidió continuar
después de la tanda grande. Esa revisión, correspondiente a R223,
terminó a las 23:34:11 con 888 módulos propios y 37 auxiliares.
El 23 a las 05:20 quedó la última nota de B, hasta R613. Después
se escribieron y verificaron 15 módulos más. El último control
devolvió `OK` a las 05:37:47. El límite de uso interrumpió la sesión
a las 05:37:50, antes de trasladar el último recibo a esta carpeta.

## Qué buscaba B

Omar pidió incorporar la posición de las V a la red de 45 y usar
la [igualdad identitaria](CodexBDeLoInfinitoALoFinito.md) para reducir
infinitos casos a una lista finita. Dos positivos tienen la misma
clase si sus trayectorias se encuentran, aunque lleguen a horas
distintas. Una V señala la confluencia de dos ramas.

El [plan inicial](CodexBPlanDeAtaque.md) buscaba qué impedía
encontrar un compañero menor. La cartografía permitió preguntar algo
más preciso. Si hubiera otra clase, ¿dónde tendría que aparecer su
huella y qué impediría confundirla con una espera muy larga?

Usamos el atajo \(T(x)=x/2\) en pares y \(T(x)=(3x+1)/2\) en
impares positivos. Un paso impar cuenta una vez en T. El mapa
clásico cuenta por separado la multiplicación con suma y la división.

## Cómo cambió la búsqueda

Las horas de esta tabla son las de las [notas de B](CodexBNotas.md).
Varias tandas se anotaron juntas. Los controles de Lean tienen sus
propias horas.

| Día y hora | Trabajo | Qué cambió |
|---|---|---|
| 22, 00:33–09:41 | [Muros](CodexBMuros.md), 39 plantillas y [R71–72](cruces/CodexBUmbralExacto.lean) | Encadenar encuentros de hasta 45 pasos por lado recupera la relación de encuentro entre viajeros de los padres. Con 44 se pierden parejas. La longitud de la cadena queda libre. |
| 22, 10:52–14:43 | Coordenadas de las V y [R124–126](CodexBDeLoInfinitoALoFinito.md) | Cada viajero se identifica con información finita. Falta un radio común que permita elegir un representante de cada clase. |
| 22, 16:55–21:28 | [Repeticiones](CodexBMezclaDeUves.md), [valles](CodexBValles.md) y [triangulación](CodexBTriangulacion.md) hasta R290 | Se pueden imitar repeticiones finitas antes de llegar a 1. En la [muestra de los 6800 padres con \(t=0\)](evidencia/CodexBTriangulacion.txt), 20 cifras distinguen 146314 sitios y 19 fallan. Sigue faltando una señal de que ya aparecieron todos los encuentros. |
| 22, 22:08–23:59 | R291–379, [franjas](CodexBHuellaEnUnaFranja.md) y [cambios de pareja](CodexBCambiosDePareja.md) | Una segunda clase dejaría huellas en franjas altas. Se distinguieron primeras parejas de coincidencias aparentes. |
| 23, 00:48–01:54 | R380–478, [fracción del mapa](CodexBFraccionDelMapa.md), [meseta](CodexBMesetaDelMapa.md) y [escapes](CodexBCapasDeEscape.md) | En una subfamilia basta acotar para todo N la diferencia entre el número de viajeros y el de primeras V distintas, con tiempo ilimitado, para obtener finitos representantes. |
| 23, 02:28–03:37 | R479–554, [fila de los dieciocho](CodexBPrimeraUveDeCadaClase.md), [dos prefijos](CodexBDosPrefijos.md) y [frente](CodexBFrenteTernario.md) | Cada clase aparece en \(18n+8\). Un corte después del cual ninguna clase se estrenara daría la lista finita. Falta probar ese corte. |
| 23, 04:14–05:02 | R555–602, [vecino de una V](CodexBUnVecinoBajoLaUve.md) y [tiempo necesario](CodexBCuantosPasosExigeLaUve.md) | Se precisó un criterio equivalente a Collatz. Para ciertas V de récord, incluso si hay encuentro, la espera exigida crece con el tamaño de la V. |
| 23, 05:20 | [R603–613](CodexBElegirElTiempoDeUnaRacha.md) | Bajo un prefijo binario fijo se puede elegir una racha y aproximar con error acotado su primera llegada común a 1. |

## Lo que faltaba anotar

**Último plan comunicado por B, 05:34.** Comprobar con ejemplos la
fórmula de los dos tiempos y llevarla a los padres. El traslado ya
aparece en las fuentes de las 05:35–05:36.

* [R618](cruces/CodexBElPesoEnteroYDosFechasVecinas.lean#L65) permite
  elegir una fecha con error de un paso o, por separado, el número
  exacto de impares en una franja binaria, dentro de los intervalos
  del teorema. [R619](cruces/CodexBUnPasoDeErrorSeAbsorbeEnLaEscala.lean#L43)
  obtiene la fecha exacta permitiendo dos franjas sucesivas.
* [R622](cruces/CodexBUnDestinoExactoEnSieteTercios.lean#L33) da
  un camino inverso con w impares hacia cualquier destino positivo
  ajeno a los múltiplos de tres si \(3d\ge7w+105\).
  [R623](cruces/CodexBElMismoMargenParaBloquesEnteros.lean#L62)
  construye bloques de orígenes consecutivos y
  [R624](cruces/CodexBLaColaDePotenciasDeDos.lean#L37) reserva
  divisiones finales para asegurar la primera llegada.
* [R625](cruces/CodexBDosRelojesExactosYLaPosicionDeLaRacha.lean#L50)
  permite fijar ambas cantidades a la vez al dejar libre la franja.
  Para cada longitud \(L+1\) existen \(W,C\) tales que para todo
  \(w\ge W\) y \(d\ge\lceil 7w/3\rceil+C\) hay \(L+1\) positivos
  consecutivos que llegan por primera vez a 1 en d pasos de T con
  exactamente w entradas impares. Cada miembro z satisface
  \(0\le 2^d-3^wz\le 2^{\lceil 7w/3\rceil+C}\).
* [R626](cruces/CodexBElUmbralLinealDeLasRachasDeGarner.lean#L65)
  traduce el tiempo al mapa clásico, con \(d+w\) pasos y d divisiones.
  [R627](cruces/CodexBFilasCompletasALaFechaElegida.lean#L55) permite
  pedir filas enteras consecutivas de cualquier módulo fijo, ajustando
  las constantes. Para 589824 cubre simultáneamente los residuos de los
  6800 padres en esas filas.
* [R628](cruces/CodexBElNuevoPlazoUniversalPorPadre.lean#L68) trata
  otra pregunta. Para cada residuo módulo 589824 y cada destino
  \(y>0\) no divisible por tres hay un origen de ese residuo que alcanza \(y\)
  con \(18+n\) impares en cualquier fecha de T al menos
  \(238977+\min(4n,\lceil 7n/3\rceil+35)\). El origen puede variar.
  Es una cota suficiente de llegada, sin exigir que sea la primera.

**Ejemplo del relevo.** Por iteración directa, 28, 29 y 30 llegan por
primera vez a 1 en 13 pasos de T con cinco impares. El recuento
independiente en el mapa clásico da 18 pasos y 13 divisiones para los
tres. Es una ilustración de los dos relojes. Las constantes de R625
no se estiman con esta muestra.

## Qué queda abierto

[R581](CodexBUnVecinoBajoLaUve.md) pide un radio fijo R para que,
para **cada** \(y\) suficientemente grande que llegue a 1 y sea 2 u 8
módulo 9, algún positivo a distancia a lo sumo R de
\(\lfloor y/9\rfloor\) también llegue a 1. Se probó la equivalencia
con Collatz. La existencia de ese radio sigue abierta.

**Pregunta para el relevo.** ¿Puede la localización de R625–627
garantizar un vecino en los intervalos que prescribe R581? Hoy se
pueden elegir los tiempos y obtener alguna racha. La posición de
esa racha depende de las elecciones. Una precisión relativa creciente
todavía permite un error absoluto grande al variar w. La aplicación
a R581 sigue pendiente.

## Comprobaciones

En el taller local, cada número k identifica el archivo
`~/trabajoB/CodexBFase5/cruces/pase<k>a/recibo.txt`. Hay ocho recibos
del 22 y 22 incrementales del 23 hasta la interrupción. Los números
identifican controles acumulados. Un módulo puede contener varios teoremas.

| Hora de Santiago | Cortes con recibo, en orden |
|---|---|
| 22, 00:08–23:34 | 54, 59, 66, 74, 88, 112, 149, 223 |
| 23, 01:37–02:56 | 430, 468, 499, 521, 530 |
| 23, 03:17–03:54 | 541, 548, 552, 554, 561, 565 |
| 23, 04:03–04:51 | 571, 581, 590, 594, 598 |
| 23, 05:00–05:37 | 602, 605, 613, 618, 625, 628 |

El [recibo final](evidencia/CodexBCrucesFase5.txt) conserva los
1326 registros de módulos del corte R613 y agrega 15 propios con
52 consultas. En total son 1295 propios, 46 auxiliares y 5812 consultas
de axiomas de módulos propios. Durante el relevo se cotejaron todas
las fuentes y se recompilaron sólo R614–628 con Lean 4.35.0-rc2 y
LeanChecker. Las 52 consultas reprodujeron el registro, sin `sorryAx`.
[Cómo cotejar el recibo](CodexBPruebas.md#cruces-de-fase-5-y-artículo-i).
