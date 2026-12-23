# Codex B · Fase 5 · Los nueves y la identidad del viajero

[Las preguntas de Omar](../../fase5.md#las-tres-preguntas) ·
[Relaciones entre resultados](CodexBRelaciones.md) ·
[Mapa del cruce](CodexBMapa.md) · [Verificación y archivos](CodexBPruebas.md)

**[Idea rectora de Omar Said · De lo infinito a lo finito por igualdad
identitaria](CodexBDeLoInfinitoALoFinito.md).** Cada reducción debe
explicar cómo se conserva la respuesta al pasar al representante y
qué casos cubre. [R124](cruces/CodexBUnoOInfinitos.lean#L38) distingue
exactamente un viajero de infinitos imitadores por mapa. Queda
abierta la existencia de una lista finita que represente a todas las
clases de Collatz.

Para el trabajo compartido en el HP Victus, la entrada de Astra está
en [las notas de Codex B](CodexBNotas.md) de este repositorio. Todas
las rutas de la investigación se leen desde esta copia.

**Collatz sigue abierta.** La respuesta a la pregunta de Omar sobre
[los nueves](CodexBNueves.md) distingue dos situaciones. En la
resolución fija de diciembre sólo caben finitas mejoras. Al aumentar
los bits se garantiza cualquier número de nueves en todos los padres
a la vez. Si hubiera un contraejemplo, **el mismo viajero** impediría
llegar al 100 % en todos los cortes.

La clase de ese viajero tendría [filas enteras](CodexBFilasEnteras.md)
en los 6800 padres, durante tantos parámetros consecutivos como se
quisiera. Todos los viajeros de esas filas podrían bajar por cualquier
factor fijado de antemano y ninguno llegaría a 1. La construcción
también da una [prueba directa de las rachas de Garner](CodexBGarnerDirecto.md)
con el número de impares y el de divisiones elegidos por adelantado.

## Las V y la pizarra de Omar

**[R58 y R59 · Copiar grupos completos](CodexBCopiaDeUnGrupo.md).**
Cualquier lista finita de componentes finitas se reproduce en cada
clase de Collatz. Se conservan los padres, todo el orden y todas las
aristas. [Calculadora de copias](control/CodexBCopiaDeUnGrupo.py).

**[R57 · Menos que la raíz cuadrada](CodexBMenosQueLaRaiz.md).**
Si un grupo unido por estas V fuese infinito, todos sus viajeros
escaparían en Collatz. En intervalos de K enteros, la cantidad de
miembros de esos grupos es menor que cualquier fracción fija de
la raíz de K para K suficientemente grande.

**[R56 · Una sola regla cuenta caminos y viajeros](CodexBRecurrenciaDeUves.md).**
Sirve a toda profundidad. Pueden elegirse los padres de destino.
[Cuenta por duración y por peso](control/CodexBRecurrenciaDeUves.py).

**[R55 · Cuánto tachan esas V](CodexBMasasDePatrones.md).**
En el conjunto de los 6800 padres se descarta el 0,24590988 %.
La entrada directa explica el 99,9735 % de esos descartes.
[Cuenta por padre](control/CodexBMasasDePatrones.py).

**[R53 · Los 6800 padres se leen con 39 patrones](CodexBPatrones.md).**
Una suma fija por padre conserva la decisión de mínimo en cada índice.
Por ejemplo, el 327679 en t se lee en el 111 en t + 47945975647.
[R54 · Por qué son imprescindibles las 39 secuencias](CodexBMinimoDePatrones.md).
[Obtener el representante y la suma](control/CodexBPatrones.py).

**[R52 · Qué puede tacharse en cada padre](CodexBPeriodoPropio.md).**
En 4038 de los 6800, incluido el 327679, basta buscar si alguien
llega directamente al viajero. Ningún padre necesita a la vez las
dos profundidades máximas. [Lector](control/CodexBPeriodoPropio.py).

**[R50 · Reconocer a los mínimos de la red de 14 y 28](CodexBRedCorta.md).**
Dos plazos óptimos bastan incluso si se admiten cadenas arbitrarias.
[R51 · El período mínimo común](CodexBPeriodoDeRed.md) demuestra que
98 bits y 67 tritos del índice deciden el veredicto en todos los padres.
Cada descarte sirve para Collatz. Quedan abiertos los encuentros que la
red no incluye. [Programa de reducción](control/CodexBRedCorta.py).

**[R49 · Basta un extremo y la duración en T](CodexBDosLecturas.md).**
Al combinar las piezas de 14 y 28, una sola coincidencia inicial
o final a igual duración identifica todas las parejas de extremos.
[La tabla de R48](CodexBMitadDeV.md) indica en qué 1 224 000 pares
de padres se puede tachar la V del medio y cómo recuperarla.

**[R46 · La fracción de una lista repetida](CodexBFraccionDeVuelta.md).**
Un cambio de índice permite tachar bloques completos de dos y de tres.
Dos enteros, el resto y el total de bloques, identifican exactamente
la cadena dentro de la regla elegida. En ella queda un solo candidato
a mínimo. [R45](CodexBVeintiocho.md) construye las listas a 28 bits
por enlace y demuestra el límite para 7 126 400 parejas de padres.
[R47](CodexBRecupera.md) recupera el origen con la última V y los
dos exponentes acumulados.

**[R44 · Los 6800 padres en cualquier orden](CodexBListaLibre.md).**
Para toda lista finita, con repeticiones, existen subfamilias cuyas V
aparecen en ese orden. Los viajeros se juntan antes de su primera
bajada. En cada fila sólo el primero queda como posible mínimo.
El [lector de la lista](control/CodexBCadenaDeV.py) funciona en los
dos sentidos. Si se exige el mismo índice t en todos los padres,
hay [dos testigos simultáneos](CodexBFilaConcreta.md).

[La última V afín](CodexBUveUnica.md) y [el orden del árbol](CodexBArbolLevantado.md)
se pueden examinar con el [lector de rectas](control/CodexBReducirV.py).

[Cómo reunir dos parejas y después sus V](CodexBUnirUves.md) ·
[Seis subfamilias con un solo superviviente posible](CodexBSeisSubfamilias.md).
La [forma reducida](CodexBPizarra.md) reconoce exactamente las
progresiones que se reúnen con plazo uniforme. [GAO para dos rectas](CodexBGaoRectas.md)
decide cuándo se reúnen casi todas las casillas. Una
[espera media acotada](CodexBMediaUniforme.md) ya obliga a acertar
en todas con plazo común. Para [los pasos en razón 4/3](CodexBFraccionCiclo.md)
esta distinción identifica la entrada en el ciclo de 1.

[Las filas de GAO](CodexBFilasGao.md) explican por qué el porcentaje
de cierres puede acercarse a uno. Para elegir un menor se pasa del
[árbol de fórmulas](CodexBMinimoAfin.md) a
[una sola recta desde la fila uno](CodexBFormulaUniversal.md).
En los padres, [las cotas de impares y de pares](CodexBCadenaAguda.md)
determinan el [primer trito útil](CodexBPrimerTrito.md).
Con plazo en los dos relojes, la [tabla de visitas](CodexBSeisElevado.md)
se transporta exactamente en pasos de \(6^D\).

## Los relojes del mismo viajero

[Cuánto margen necesita la reunión](CodexBMargen.md).
La escala del menor desfase simultáneo de fecha y peso distingue
tres destinos. En la clase del 1 el margen supera cualquier constante
fija en densidad, pero crece más despacio que las cifras del viajero.

[Qué queda de la fecha de llegada al 1](CodexBRepartoReloj.md).
Entre quienes llegan al 1 en cada padre, las dos fases del atajo T
se reparten por mitades. Los tres tiempos del mapa clásico se
reparten por tercios. Hay una sola cuenta detrás de los dos resultados.

[Qué revela el segundo reloj](CodexBSegundoReloj.md).
El 90 y el 91 se sincronizan tanto en T como en C y nunca igualan el
peso. La diferencia de pesos restringe los ciclos posibles.

## Alrededor de la mitad del mismo viajero

[Filas completas de compañeros menores](CodexBMitades.md) cerca
de la mitad, el cuarto y otras escalas de un mismo x. Sólo se dejan
fuera un prefijo y un conjunto de suma armónica finita. El margen
de distancia crece con x.

[Por qué falla cualquier radio fijo](CodexBDesfaseFranja.md).
El 8, el 10 y el 12 se sincronizan entre sí. El 11 llega al 1 y
jamás se sincroniza con ellos en T. Probamos que el fenómeno se
repite a cualquier radio fijo con suma de recíprocos infinita,
incluso exigiendo las filas de compañeros más lejos.

## El destino de la V del centro

[Si otra clase existiera](CodexBInterior.md), todos los enteros de una
franja tan larga como se quiera podrían llegar a 1 y la V de su centro
podría no llegar nunca. El caso contrario también sería obligatorio.
[Dos centros con el mismo resto](CodexBLecturaLocal.md) y las mismas
clases de vecinos podrían exigir respuestas opuestas. Al seleccionar
subfamilias hay un [cambio simultáneo en los 6800 padres](CodexBFilaDoble.md).

## Dos V consecutivas

El 148 y el 154 se reúnen en el 22. [Todas las parejas que logran
el mínimo de ocho pasos clásicos](CodexBOchoPasos.md) siguen una
fórmula que representa a cada clase. Sigue abierto el enlace de una
pareja a la siguiente. [La lista de V se puede repetir en el mismo
orden](CodexBRepeticionV.md) con tantas copias como se quiera.

## Las fronteras de una clase

Si hubiera otra clase, [los tres tipos de parejas consecutivas](CodexBFronteras.md)
tendrían que detectarla. Podemos elegir el resto del primer número
módulo 3 y seguir siempre la clase del mismo mínimo.

## El mismo nombre al cambiar de altura

La [lista completa](CodexBComponentes.md)
conserva al menor entero de cada componente bajo un techo. El primer
nombre es 1. El segundo, [\(M_k\)](CodexBMinimo.md), aumenta o se
mantiene al subir el techo. Si existiera un contraejemplo, acabaría
mostrando siempre el menor, tanto si escapa como si termina en ciclo.

La regla J dibuja un camino desde el mínimo de cada clase. Los demás
nombres admisibles forman vueltas. Una sola condición cubriría las
dos obstrucciones. Bastaría demostrar que, para **cada nombre fijo
mayor que 1**, termina de formarse su vuelta al subir el techo.

Hay dos formas de seguir a un mismo
entero, una a su altura real y otra observando las copias que conservan
cada vez más de sus bits y tritos. Si existiese una clase que escapa,
cada regla daría exactamente un camino infinito en ella. Los dos
caminos tendrían que [reencontrarse en los mismos nombres](CodexBMismoNombre.md)
tan lejos como se quiera.

Para empezar, [el caso del 27](CodexBVeintisiete.md) muestra qué se
conserva y qué se pierde. [Una copia por nivel](CodexBDiagonal.md)
formula el criterio de fuga. [La regla de las dos cimas](CodexBDosCimas.md)
permite ejecutar la segunda lectura en el centro.

## Una V que se puede elegir por adelantado

Se puede construir el [primer encuentro](CodexBVDeOmar.md) a partir
del vértice, los dos padres y las dos fechas clásicas. Dos
[subfamilias enteras](CodexBVParalela.md) mantienen el mismo
calendario de impares y, al igualar las fechas, la misma distancia.
En el ejemplo 65535 y 524287 aportan las dos entradas de 16.

La pieza que permite elegir las fechas es un
[reloj universal](CodexBRelojMixto.md). Con 18 impares se pueden
alcanzar **todos** los destinos no divisibles por tres desde cada
padre en exactamente d pasos de T si y sólo si
[d es al menos 238 977](CodexBOptimo18.md). Para las hojas sin
peso impuesto el primer plazo completo es [trece](CodexBTrece.md).
Una [marca por hoja](CodexBIntervalos.md) registra cuándo ya se ha
visto un cruce y todavía se distinguen los destinos a igual fecha.

## Todos los padres en una V

Si una clase escapara, en cada intervalo de alturas suficientemente
grande de la forma \([N,2N)\) habría [una V con un reloj común](CodexBRelojComun.md).
Por cada padre, y por cada subfamilia a una precisión fijada antes,
llegarían viajeros a **la misma fecha con el mismo número de impares**.
Al copiar la V unos se conservarían y otros se perderían en cada
residuo. Hay una versión finita para cualquier récord de precio alto
de un origen fijo. El [257 y el 258](CodexBPar395.md) muestran la
separación en una V pequeña con dos entradas consecutivas.

## La idea en un ejemplo

Dentro del intervalo de 1 a b se sigue cada trayectoria hasta que salga.
De todos los orígenes que salen por un mismo sitio se conserva el menor.
Al aumentar el techo, en cada altura \(6k+2\) se retira un nombre.
Para avanzar desde un impar x de resto 0 o 1 módulo tres, se busca
su primera cima par y se toma el nombre retirado en esa altura.
Así se calcula la función L.

El 27, primer miembro del padre 27, da esta vuelta
\[
 27\to31\to91\to103\to175\to111\to283\to319\to159\to607\to27 .
\]
Las cimas récord son 62, 242, 350, 890, 3644 y 4616, en el mismo orden
que al avanzar directamente con el atajo T. Se ven también otras entradas
a la misma trayectoria.

Toda la subfamilia a 43 bits y 15 tritos por debajo del padre 27,
con \(X=27+2^{59}3^{17}t\), conserva el periodo diez. A la vez el
árbol de entradas por la cima máxima pasa de 1171 a 1130 sitios en
cuanto \(t>0\). Las 41 pérdidas se deducen de [qué pendientes marcan
récord](CodexBPoda.md). Para cada techo proporcional suficientemente
alto se pueden elegir subfamilias donde la primera visita libre ya
se da a fecha 1, pero bajo ese techo se debe esperar hasta 59.

## Qué tendría que ocurrir si existiera otra clase

* **Si termina en un ciclo**, todos sus nombres vuelven bajo L.
  El mayor punto del ciclo de T deja una señal finita en su techo.
* **Si escapa sin repetir**, hay exactamente un camino infinito de L.
  Empieza en el menor entero de la clase. Los demás nombres fuera de ese
  camino forman vueltas finitas. En cada clase hay vueltas que empiezan
  con tantos pasos crecientes como se pida.
* En todas las clases hay [vueltas largas](CodexBVueltas.md).
  En torno a un **centro fijo**, el periodo de las copias se fija
  exactamente o tiende a infinito. La segunda conducta en algún
  centro equivale a una fuga, incluso si las copias se eligen solo
  entre positivos con llegada demostrada a 1.
* La unión de todos los [caminos infinitos posibles de L](CodexBRayo.md)
  tiene [densidad natural cero](CodexBProporcion.md), con cota de potencia. Esta conclusión se refiere solo a
  sus nombres. No descarta que exista uno ni mide la clase completa.

Son **teoremas de Lean**. Para resolver la pregunta faltarían excluir el
camino infinito y los ciclos de T distintos de \(1\leftrightarrow2\).

## Otras lecturas

| Pregunta | Dónde seguir |
|---|---|
| ¿Cuándo reaparece un árbol entero y qué faltaría en una fuga? | [Orden](CodexBOrdenV.md), [pérdidas](CodexBPerdidasV.md), [recuperación](CodexBCapasV.md) y [constante de la clase](CodexBConstanteClase.md) |
| ¿Qué se pierde al olvidar el camino y conservar el destino? | [9, 69 y 75](CodexBTresHojas.md) y [cancelación en las V](CodexBCancelarV.md) |
| ¿Cómo comparar ambas reglas en el límite? | [La reserva](CodexBMedidaV.md) y [la igualdad que equivale a Collatz](CodexBIgualdadV.md) |
| ¿Se puede elegir el mismo reloj en todos los residuos? | [Dos listas](CodexBDoble.md) y [una V por franja](CodexBRelojComun.md) |
| ¿Un mismo techo sirve para todas las clases posibles? | [Salidas compartidas y coste de los fallos](CodexBSalidaComun.md) |
| ¿Qué se ve al seguir al primer candidato por precio? | [Un rechazo definitivo](CodexBCribaPrecio.md) y [el relevo de 27 a 255](CodexBTransicion27.md) |
| ¿Con qué frecuencia coinciden J, L y L*? | [Las tres vueltas enteras](CodexBTresReglas.md) |
| ¿En qué franja vuelve a aparecer la misma pareja? | [Una V por escala](CodexBFranjasV.md) |
| ¿Qué significa la meseta de 27? | [Primer pendiente](CodexBMinimo.md) y [una sola condición para J](CodexBComponentes.md) |
| ¿En qué cambia la regla al copiar el origen? | [Dos órdenes y tres relojes](CodexBCentro.md), [L y su intercepto](CodexBLimite.md) |
| ¿Cuándo se conserva el árbol completo? | [Copias íntegras](CodexBCopias.md) y [ley de poda](CodexBPoda.md) |
| ¿Cuánto hay que esperar al récord siguiente? | [Cota de sexta potencia](CodexBSexta.md) |
| ¿Cómo se reparten las vueltas por clase? | [Ley de clase](CodexBLeyClase.md) |
| ¿Puede seguir creciendo el contador aunque nadie permanezca? | [El registro exacto por alturas y G](CodexBTecho.md) |
| ¿Qué V corresponde a un encuentro real? | [Primer encuentro](CodexBVisitas.md), [árbol F](CodexBFilas.md), [ramas que confluyen](CodexBGrado.md) |
| ¿Cuánto cuesta un socio que ya existe? | [524287 sin tablas](CodexBLejos.md) y [los 6800 padres](CodexBPadres.md) |
| ¿Qué se conserva entre capas del precio inverso? | [Ganadores definitivos](CodexBOrigen.md), [marcas](CodexBCapas.md), [empates y rachas](CodexBEmpatesLargos.md) |
| ¿Cómo se produce un cambio global de precio? | [Criterio de cruces](CodexBCruces.md) y [contrastes con F4-104](CodexBSaltos.md) |

Para los 6800 padres, la construcción general de separación se demostró
en Lean desde una reserva por representante. La validación de toda esa
lista es un recuento exacto reproducido en Python y C++. Los padres
65535 y 524287 tienen pruebas sin esa dependencia externa.
Los resultados sobre L y su recuento de excepciones son independientes
de la tabla de padres.

Se usa \(T(x)=x/2\) si x es par y \(T(x)=(3x+1)/2\) si es impar,
incluyendo los pasos posteriores a 1. El mapa clásico con paso impar
\(3x+1\) se identifica expresamente al hablar de sus V. Se distingue
reunión con dos relojes libres de sincronización a igual reloj.

