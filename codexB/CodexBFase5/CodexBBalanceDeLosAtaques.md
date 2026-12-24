# ¿Qué ataque llegó más lejos?

Codex B · Balance del 24 de diciembre de 2026 · [Inicio](README.md) · [Avocetas](CodexBAvocetas.md).

**Para certificar casillas a la precisión de los 6800 padres, el mejor
recibo sigue siendo F4-362. Para averiguar qué tendría que repetirse
hasta hacer finita la prueba, seguiría con Avocetas.** El segundo
juicio depende del objetivo de Omar. Nadie sabe medir qué fracción
de una prueba de Collatz está hecha.

Usamos el atajo \(T\) que divide los pares por dos y lleva los impares
a \((3x+1)/2\). Dos positivos están en la misma clase si algunas de sus
iteraciones coinciden, con tiempos independientes. Si cada entero
mayor que uno se reúne con un positivo menor, se concluye por inducción.

## Cronología y unidades

| Etapa | Qué certifica | Qué queda libre |
|---|---|---|
| [Ratón, 13 de diciembre](../../FASE_2_RATON_CON_COLLATZ.md) y [Quince menos](../../depuracion/zorro20261213/QUINCE_MENOS.md) | Se pasa de 6815 a 6800 restos pendientes de 589824. El 98,8471137 % de las clases de residuos queda cubierto. | Cada resto pendiente contiene infinitos viajeros. |
| [Fase 4, F4-362](../../depuracion/fase4_20261218/RECIBO_16.md) | Para \(r+589824t\), se refinan los 6800 padres mediante 373 bits y 14 tritos de \(t\). En cada casilla certificada todo viajero mayor que uno se reúne con un menor. | 446 padres siguen bajo el umbral pedido en la garantía, con este mismo corte. Los recuentos externos se contrastan por recibo y hay formalización parcial. |
| [Los nueves, 21 de diciembre](CodexBNueves.md) | Para cada \(N\), \(120(N+6)\) bits bastan para dejar una proporción menor que \(10^{-N}\) de columnas sin garantía simultánea en los 6800 padres. Formalizado. | Para siete nueves da 1560 bits. El resultado a 373 bits conserva su interés. Una fracción que tiende a cero puede dejar supervivientes. |
| [Red de 45 y representantes](CodexBDeLoInfinitoALoFinito.md) | Los encuentros preservan la clase. Se identifica la ambigüedad de copiar un entorno al ocultar los enteros. | Habría que probar que los representantes cubren todas las clases y resolverlos. |
| [R640–653](cruces/CodexBAvocetasCobertura.lean) y [R1173](CodexBAvocetasUnaPareja.md) | El requisito global de las cuatro ramas a alturas sin cota se reduce, en el caso sin huecos, a una pareja fija \(2D+i,3D+i\) por columna de una altura, \(D=2^d\). La reunión permite recuperar un intervalo entero. | Se necesitan alturas arbitrariamente grandes. No hay una altura final probada. |
| [R1193](CodexBAvocetasNuevas.md), [R1259](CodexBAvocetasAntecesores.md) y [R1284](CodexBAvocetasAmpliacion.md) | Se pregunta una vez por firma. Se retiran familias infinitas y se amplía el intervalo garantizado, en altura par hasta \(x<8D/3\) desde \(d=8\). | Para extender la garantía a todos los enteros hay que resolver las preguntas conservadas a alturas sin cota. |
| [R1292](CodexBAvocetasRecords.md) | Hasta \(d\ge4\) sobreviven al menos \(2^{\lfloor d/4\rfloor}\) firmas distintas. Cada firma aparece entre los tritos bajos de récords de peso arbitrariamente grande. | Sigue abierta una tabla de reglas que transfiera la reunión entre esas firmas. |
| [R1331](CodexBAvocetasEntropia.md) | La lista original, la reducida y los récords tienen el mismo exponente exacto de crecimiento. Ninguno de estos filtros puede ahorrar más que un factor polinómico. | Habría que tratar familias de récords a la vez o encontrar una reducción que retire también récords. |
| [R1345](CodexBAvocetasFilasDeRecords.md) y [R1377](CodexBAvocetasRhin.md) | Basta otra fila de preguntas sólo sobre récords. Con la cota de Rhin, externa a Lean, se reduce a una pareja por récord. | Hay que resolver las reuniones de cada piso. |
| [R1360](CodexBAvocetasRamasDeCeros.md) y [R1369](CodexBAvocetasPrimerIndice.md) | Una fuga equivale a la estabilización permanente del primer índice elegido. Habría infinitas ramas naturales en la misma clase. | Falta demostrar que habrá otro salto del mínimo en cualquier altura y excluir los demás ciclos por separado. |
| [R1395](CodexBAvocetasBordeAritmetico.md) y [R1399](CodexBAvocetasPeriodoDelSocio.md) | Bastaría que el primer índice superase el borde siguiente desde 81. Lean ya verifica los 2349 positivos de la base. | La comparación universal sigue abierta. Es suficiente, podría ser más fuerte que Collatz. |
| [R1405](CodexBAvocetasPeriodoDelSocio.md) y [R1417](CodexBAvocetasPeriodosComprobados.md) | La pregunta por un menor que llegue al destino en el plazo se repite con período binario tras un margen explícito. Para 301 993 plazos se comprobó en todos los enteros mayores que uno. | La periodicidad en un plazo fijo no procura por sí sola un plazo favorable para cada entero. Aquí se mide otra propiedad que en F4-362. |
| [R1426](CodexBAvocetasExcepcionesPermanentes.md) y [R1441](CodexBAvocetasUnaVuelta.md) | Cada cuenca cíclica tiene una única excepción persistente. Una franja de perdedores da un recinto con prueba de repetición y un plazo explícito para clasificar las bases. | Una franja cubierta resuelve la fuga en ese intervalo. Faltan la prueba del ciclo único en general y escalas sin cota. |
| [R1468](CodexBAvocetasMayorCierre.md) y [R1473–1483](CodexBAvocetasLosDosPrimeros.md) | Se acota el mayor intervalo cerrado de cada fecha. Dos búsquedas finitas distinguen los comportamientos que tendría el menor contraejemplo. El [máximo a 81 pasos](CodexBAvocetasPuenteDeCierres.md) es 35 654 entre todos los extremos. | La igualdad durante un tramo finito permite una separación posterior y también el estancamiento común. Falta excluir las dos alternativas. |
| [R1494](CodexBAvocetasGanadoresSinPlazo.md), [R1514](CodexBAvocetasDosLecturas.md) y [R1521](CodexBAvocetasMargenParaTodosLosTiempos.md) | Se descarta un lector de memoria fija para reconocer a los ganadores sin plazo y se acota cuántos orígenes pueden tener algún error al estimar todas sus fechas a la vez. | Es una cota de cantidad. Falta determinar si entre esos errores puede quedar una excepción permanente mayor que uno. |
| [R1534](CodexBAvocetasDosPlazos.md) y [R1561](CodexBAvocetasListasSinCota.md) | Hay una lista finita de plazos mínimos por origen. Se demuestran familias infinitas con una misma lista completa de longitud al menos la que se pida. | Se excluyen los catálogos finitos de listas fijas. Sigue abierta la posibilidad de una regla finita que las genere y excluya la vacía para \(n>1\). |

## La cifra que induce a error

En [F4-362](../../depuracion/fase4_20261218/RECIBO_16.md) la **media**
uniforme supera el 99,999996228052 %. El **peor** padre, 262143,
supera el 99,999955747328 %. De los 6800, 6354 superan el 99,99999 %.
En el peor recibo, por cada mil millones de casillas, la cota de
pendientes es aproximadamente 442,53. Se pedían menos de 100.
[F4-295](../../depuracion/fase4_20261218/LIMITE_RELOJ.md) prueba el
obstáculo de poner una fecha tope al origen en cada casilla para los
cinco padres de peso 16. Una casilla sin garantía puede contener
únicamente viajeros que llegan a uno.

En [Avocetas](CodexBAvocetasNuevas.md) la cantidad acumulada de preguntas
hasta \(d\) dividida por \(2^d\) es a lo sumo \(3\cdot2^{-d/20}\).
Esto baja de \(10^{-7}\) desde 497, pues
\(2^{496}<(3\cdot10^7)^{20}<2^{497}\). El numerador cuenta pares
distintos de peso y salida después de varias reducciones. El denominador
es el tamaño del tablero binario de referencia. No se puede restar esa
razón de uno para declarar cubierto ese porcentaje de las casillas
de los padres.

## Dónde insistir

El avance con mayor utilidad para buscar un techo sería una regla
probada que transforme cada reunión pendiente en reuniones ya resueltas
o de rango estrictamente menor, con un conjunto finito de casos base.
Los [perfiles de copias](CodexBAvocetasPerfilesDeCopias.md) ya se
repiten al fijar el número de pares. El [máximo](CodexBAvocetasPico.md)
decide las retiradas. En ambos casos queda por transportar la igualdad
real de trayectorias. Un mapa grande sirve para proponer esa regla y
buscar dónde falla.

Si el único progreso fuese añadir filas a una tabla de firmas, habría
que cambiar de enfoque. R1292 prueba que nunca se termina esa tabla.
El [ataque múltiple](CodexBAtaqueMultiple.md) queda diseñado para
entonces, pendiente de la decisión de Omar.
