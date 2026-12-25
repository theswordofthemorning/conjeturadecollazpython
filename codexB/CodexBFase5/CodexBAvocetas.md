# Avocetas · Qué excepciones vuelven y cuándo basta una lista

Codex B · 24 de diciembre de 2026 · R629–2160. [Entrada de la fase](README.md) ·
[Resultados y dependencias](CodexBRelaciones.md) · [Índice de las pruebas](CodexBAvocetasIndice.md).

## Qué vuelve y qué puede crecer

**[Cuántas fórmulas bastan](CodexBAvocetasNumeroDeReglas.md).**
Con \(n\ge1\) reglas afines y plazo del origen fijado por los bits
de la progresión, la existencia de una cobertura de cola se decide
con \(\lfloor(n-1)/2\rfloor\) tritos más. En una clase de cada
padre el mínimo es [tres](CodexBAvocetasTresReglasNecesarias.md).
En otra es [cinco](CodexBAvocetasCincoReglasNecesarias.md). La
excepción vuelve cada tres índices con retraso óptimo 168 frente
a 166 en los otros dos.

**[Cruce con los padres](CodexBAvocetasCruceDeMetodos.md).**
La [frontera](CodexBAvocetasFronteraFinita.md) de los primeros
supervivientes, los [planos que se repiten](CodexBAvocetasPlanosQueVuelven.md),
los [retrasos](CodexBAvocetasRelojesEnCadaPadre.md) y los
[lectores de cifras](CodexBAvocetasLectoresPorPadre.md) tienen
cuantificadores distintos. El [criterio para la fuga](CodexBAvocetasTodasLasFechas.md)
suma sobre todas las precisiones, con libre elección de fechas.
[Evidencia](combinado/README.md). Pausa en R2160.

**[Cinco fechas posibles para los empates finales](CodexBAvocetasUltimosEmpates.md).**
R2063 recupera la distancia inicial desde la [primera separación impar](CodexBAvocetasPrimerDesacuerdo.md)
cuando es admisible. R2071 clasifica [ocho empates](CodexBAvocetasOchoEmpates.md)
con exceso hasta seis. R2079 deja libre el exceso y acota el tiempo
restante. Para los últimos 108 013 pasos se usa el [filtro de
distancias impares](CodexBAvocetasDistanciasImpares.md). R2081
certifica su primer tramo en Lean.

**[La lista fija de 8 777 entradas](CodexBAvocetasCuentaDelLector.md).**
R2045 prueba los dos sentidos del [lector inverso](CodexBAvocetasCaminoInverso.md).
Desde los [estados del último cruce](CodexBAvocetasDesdeElCruce.md)
basta buscar una apertura. R2053 cuenta la lista en Lean y R2059
sitúa [la visita del rival](CodexBAvocetasVisitaDelCruce.md).
Falta acotar el camino o decidir si existe alguno.

**[Una lista de finales para todos los relojes](CodexBAvocetasFinalesFinitos.md).**
R2022 fija la [última bajada](CodexBAvocetasUltimaBajada.md) del
exceso de siete a seis. R2030 caracteriza los plazos por la entrada
en una ficha. R2035 sitúa la ficha en el [rival real](CodexBAvocetasFichaDelRival.md)
antes de una cita sin pasos finales compartidos. R2036 permite el
[filtro ternario](CodexBAvocetasRecuentoFinales.md).

**[El máximo de la suma de la guía](CodexBAvocetasMayorSuma.md).**
Tras la cota [por bloques](CodexBAvocetasGirarBloques.md), R2011
alcanza todos los máximos simultáneamente. R2019 da los [dos
horizontes](CodexBAvocetasSumasLargas.md) sin aumentar el número de
vecinos examinados. Son cotas de reloj, distintas del número de visitas.

**[R2000 · Duración y altura en el rival real](CodexBAvocetasAlturaYDuracion.md).**
R1987 estudia todos los largos y distancias desde la [última
visita](CodexBAvocetasExcesoSinDistancia.md), fijando sólo el exceso
de impares. R1990 reúne [las dos barreras](CodexBAvocetasCumbres.md).
R1994 las localiza en el [rival de partida](CodexBAvocetasMismoRival.md).
R1999 cuenta visitas obligatorias por encima del triple.

**[Se repite la lista entera](CodexBAvocetasVuelvenJuntas.md).**
R1976 trata cualquier número finito de distancias y conserva tanto
las ausencias como las fechas de las primeras reuniones ordenadas.
R1981 da los [dos mínimos para 4096 columnas](CodexBAvocetasDosMinimos.md).
Falta controlar qué ocurre al dejar libre la distancia.

**[Una sola banda a distancia seis](CodexBAvocetasDistanciaSeis.md).**
R1963 clasifica todos los largos y todas las fases de esta columna
con pesos ordenados. R1970 obtiene [reuniones reales](CodexBAvocetasSeisEnLaGuia.md)
en cada guía suficientemente larga. La vecina no admite entrada impar.

**[La decisión con una trayectoria doble](CodexBAvocetasMatrizDeUnReloj.md).**
El [lector de Lean](CodexBAvocetasLectorEntero.md) junto con R2019
excluye hasta 108 013 pasos del rival. Basta buscar [un solo encuentro al final
de ese reloj](CodexBAvocetasUnSoloOrigen.md). R1960 lo reduce a una
tabla de igualdades de destinos y pesos.

**[Seis preguntas equivalentes con el mismo plazo rival](CodexBAvocetasPlazosUniformes.md).**
R1943 reduce la cobertura uniforme para pérdidas acotadas a una
prueba finita para cada plazo rival. La [guía con los dos sentidos](CodexBAvocetasDosSentidos.md)
da una progresión de excepciones para cada plazo propio si la prueba
es negativa. R1940 permite además exigir pérdida cero. Con los dos
censos se llega hasta 52 733 407 pasos. Falta resolver si basta
algún plazo mayor y queda abierto el paso al amarre de R653.

**[Una reunión en cualquier guía](CodexBAvocetasRelojDelRival.md).**
La comparación por [todos los sufijos](CodexBAvocetasUnaUnidad.md)
permite tratar cualquier largo y cualquier altura del origen.
Si el rival no supera la fecha del destino elegido, basta estudiar
[distancias cuatro módulo seis](CodexBAvocetasCuatroModuloSeis.md).
Cada distancia admite un [examen finito](CodexBAvocetasUnaDistancia.md).
Dos [cálculos enteros](CodexBAvocetasFasesPorDistancia.md) descartan
dos millones de distancias, que R2019 traduce a 52 733 407 pasos del rival.

**[La rama inversa](CodexBAvocetasRamaInversa.md).**
Un [adelanto en cualquier copia](CodexBAvocetasUnSoloAdelanto.md)
equivale a la existencia de un atajo en algún horizonte.
La primera transferencia por [fechas récord](CodexBAvocetasGuiaSinAdelanto.md)
requería limitar el largo de la guía. R1925 deja libre ese largo.

**[El período mínimo de las respuestas con dos plazos](CodexBAvocetasTercerBit.md).**
Un solo [calendario](CodexBAvocetasHorasActivas.md) excluye
orientaciones de las esquinas bajo acuerdo. El [período suficiente](CodexBAvocetasPeriodoCorto.md)
se reduce al contar únicamente las primeras llegadas admitidas.
R1881 prueba exactamente [cuántos bits hacen falta](CodexBAvocetasPeriodoMinimoComun.md)
y da el mínimo de tritos bajo una premisa de la rama inversa.
Se comprobó la premisa hasta 4 096 en [un destino](CodexBAvocetasDestinoSinRival.md),
hasta 65 536 por la [criba](CodexBAvocetasCribaDeLaRama.md) y hasta
52 733 407 por las distancias y R2019.

**[Reuniones reales con un menor](CodexBAvocetasPrimerRival.md).**
Cada destino y hora \(k\) exige a lo sumo \(1+\lfloor k/12\rfloor\)
pruebas de trayectoria para conservar todos los primeros rivales.
[R1845](CodexBAvocetasBitsDelPrimerRival.md) da además una cota
sublineal en \(\min(n,k)\). Funciona a cualquier tamaño, con cualquier
pérdida. Falta acotar los plazos que aseguren una reunión.

**[De la pérdida al orden de los dos viajeros](CodexBAvocetasAcuerdoDeLaFranja.md).**
En dos novenos el orden de pendientes permite decidir los encuentros
en el cuadrado del largo del tramo. Hasta 301 993 pasos basta Lean.
Para los demás largos se usa la cota publicada de Rhin.

**[Siete tablas para todos los largos](CodexBAvocetasSieteTablas.md).**
Con al menos dos pasos libres antes del final y pérdida a lo sumo
\(2/9\), los \(h\ge3\) pasos de final tienen exactamente \(2h+1\)
tablas de admisión. Sus bloques de \(H\) tablas seguidas toman
\(2(h+H)-1\) valores. [R1819](cruces/CodexBAvocetasElNumeroExactoDeBloquesDeCualquierLargo.lean) y [R1820](cruces/CodexBAvocetasTodaLaListaVuelvePeroSinPeriodoComun.lean) prueban la cuenta y la
repetición con espera acotada, sin período a partir de ninguna fecha.
En diez bits [se ven las 21 tablas cada 149 posiciones](CodexBAvocetasPlazosDeFinales.md).
[R1829](CodexBAvocetasPlazosDeLasSiete.md) calcula el menor plazo
para cualquier largo de tabla y de bloque.

**[Una lista finita por presupuesto](CodexBAvocetasTablasDeFinales.md).**
Se puede decidir si un [final prescrito](CodexBAvocetasFinalPrescrito.md)
admite algún comienzo. Tras un [margen fijo](CodexBAvocetasMargenDeLosFinales.md)
vuelven también las ausencias. [R1791](CodexBAvocetasBloquesDeTablas.md)
prueba el criterio de cobertura por ventanas de largos. El paso
a las columnas y las reuniones reales de R653 sigue abierto.

**[Todas las excepciones de un largo vuelven a la vez](CodexBAvocetasCopiarLaFamilia.md).**
Al anteponer la guía en los [inicios permitidos](CodexBAvocetasCopiasGuia.md)
se conservan los excesos de peso y se multiplican las pérdidas por
un factor común. Los orígenes de las copias crecen al menos
exponencialmente.

**[Un techo para cada presupuesto](CodexBAvocetasTechoDeLaFranja.md).**
Si el origen es mayor que uno y no supera \(2^D\), con pérdida
a lo sumo \(k/9\) y \(D\ge8k+2\), \(k\ge1\), el largo no supera
\(k(2D+6)+1\). Se excluye una [vuelta dentro de la guía](CodexBAvocetasCiclosYDosBits.md).
Para \(k=2\) los últimos largos a 44 y 256 bits son exactamente
[51 y 264 en Lean](CodexBAvocetasSeisCierres.md).

**[El siguiente cambio](CodexBAvocetasOchoYOnce.md).** Los lugares de
las clases extras a menos de un octavo del coste máximo vuelven a
distancia 8 u 11. La [regla de retorno](CodexBAvocetasRetornos.md)
calcula el [menor plazo](CodexBAvocetasTechoDelRetorno.md) para
cualquier intervalo racional de fases.

**[Los dos tableros](CodexBAvocetasMapas.md).** En el nivel binario
36 hay quince columnas seguidas que a los 34 pasos ya se reducen
a cuatro visitas. En el ternario 22 son 35 columnas seguidas con
una misma rama lenta. Queda abierta la cobertura sin cota de nivel.

**[La última pareja se repite](CodexBAvocetasPareja44.md).**
Los dos últimos firmes de 44 bits son una copia de dos progresiones
que siempre se reúnen en 14 y 8 pasos. El primer descenso común
puede tardar tanto como se quiera. Para elegir la fecha del primer
cruce bastan dos pesos. Hay [una regla para cualquier par de
ramas firmes reunidas](CodexBAvocetasCrucesEnLaCola.md). El primer
cruce simultáneo en la cola común es posible en alguna copia si y
sólo si la razón entre pendientes es [menor que dos](CodexBAvocetasRazonDos.md).

**[Dos relojes hasta 8 006 262 pasos](CodexBAvocetasVentanasConExcepciones.md).**
La respuesta a cada par de plazos tiene período \(2^d3^k\) desde
cualquier \(n>1\) dentro de esos plazos. El [mapa de 44 bits](CodexBAvocetasFinal44.md)
da además acuerdo para todos los plazos cuando
\(1<n\le17\,592\,186\,044\,186\).
Las comprobaciones finitas son externas a Lean. Los once últimos
firmes a 584 pasos se reúnen en cuatro grupos antes o al cruzar.

**[Las excepciones junto al máximo](CodexBAvocetasOctavo.md).**
Todo desacuerdo requeriría una [inversión de pendientes](CodexBAvocetasVuelco.md).
Se redujo el [coste del sumando](CodexBAvocetasCostePorBloques.md) y
se halló la [única clase de coste máximo](CodexBAvocetasCosteExtremo.md)
para cada largo. En la franja de \(1/18\), la [segunda clase](CodexBAvocetasSegundas.md)
vuelve cada dos o tres pasos. En la de \(1/8\) bastan tres pesos y
una pausa para contar todos los restos. Aún hay candidatos a desacuerdo
fuera de ambas franjas.

**[Cuántas pueden quedar](CodexBAvocetasDosConjuntos.md).**
Para cualquier distancia racional fija \(\omega>0\) al máximo, el número de clases
tiene [orden exacto](CodexBAvocetasGrado.md) \(h^s\) con \(s<9\omega\le s+1\).
El [palomar](CodexBAvocetasPalomarDeLosPesos.md)
da el primer ahorro al impedir visitas repetidas. Contar ventanas
con excepciones mejora los [tres bordes anteriores](CodexBAvocetasSaltosDelMapa.md).
El cálculo parte de las cuatro pruebas numéricas del [mapa
de 36 bits](CodexBAvocetasDosRelojes36.md).

**[La misma lista durante un tramo](CodexBAvocetasTramosSinFila.md).**
Una [ley para toda la lista](CodexBAvocetasLeyDeLasEsquinas.md)
permite hallar progresiones finitas de cualquier largo con una misma
lista que jamás llena una progresión infinita. En el censo de 26 bits,
[42 908 819 orígenes](CodexBAvocetasInicios.md) sí inician una
progresión infinita de copias.

**[Prueba finita de repetición](CodexBAvocetasPruebaDeRepeticion.md).**
Dada cualquier lista, se decide si aparece en toda una progresión.
De las [ocho listas de seis](CodexBAvocetasOchoListas.md), cuatro
admiten una progresión desde el origen observado, dos necesitan
otra base y dos no pueden ocupar una progresión entera.

**[Listas que se repiten sin cota](CodexBAvocetasListasSinCota.md).**
Cada origen tiene una [lista finita](CodexBAvocetasDosPlazos.md)
de pares de plazos mínimos que decide todos sus encuentros con
un menor por debajo de dos topes de tiempo. Hay progresiones
infinitas que conservan la lista completa y necesitan tantos pares
como se pida. El [censo hasta 67 108 864](CodexBAvocetasCensoDeEsquinas.md)
alcanza seis. Falta excluir la lista vacía por encima del 1.

**[Una tabla periódica](CodexBAvocetasTablaDelPerfil.md).** Se puede
elegir el margen de error y predecir con un único resto del origen
todo su historial frente a los socios sin plazo. Existe una
[ley límite](CodexBAvocetasLeyDelPerfil.md) para cualquier pregunta
sobre ese historial, también en una lista finita de familias con
índice común. Ninguna cota de proporción descarta una excepción fija.

**[Un corte para todas las fechas](CodexBAvocetasMargenParaTodosLosTiempos.md).**
Se puede acotar la proporción de orígenes en que falle siquiera
una fecha al dejar al socio llegar a cualquier hora. Para cada
fecha positiva fija quedan [muchos ganadores](CodexBAvocetasGanadoresSinPlazo.md)
y hay [derrotas en toda progresión](CodexBAvocetasHuecosSinPlazo.md).
Esa combinación impide reconocer exactamente a los ganadores
con un [autómata finito](CodexBAvocetasDosLecturas.md) en cualquier
base. [Cotas de estados](CodexBAvocetasEstadosMedidos.md).

**[Dos primeros índices](CodexBAvocetasLosDosPrimeros.md).** En cada
fecha positiva se calcula el primer \(n>1\) sin socio menor en plazo
y el primer extremo \(L\ge2\) cuyo mapa de visitas aún crece. El primer
índice también se obtiene dejando al socio llegar a cualquier hora.
Si los índices se separan, el menor contraejemplo termina en un ciclo.
Si quedan iguales y fijos para siempre, se fuga. Si el primero crece
sin cota, Collatz es cierta. La tercera posibilidad sigue abierta.

**[Un techo exacto hasta 96 pasos](CodexBAvocetasPuenteDeCierres.md).**
Entre 81 y 96 el mayor intervalo sin valores nuevos en ese paso acaba en
35 654. Se combinan un [barrido hasta 67 108 864](CodexBAvocetasCensoDeCierres.md),
218 tramos y una fórmula para el resto del infinito. El [mayor
cierre](CodexBAvocetasMayorCierre.md) se puede calcular para cada
fecha, aunque los extremos no cierren en orden.

**[Una excepción por clase cíclica](CodexBAvocetasExcepcionesPermanentes.md).**
En cada cuenca con repetición, hay exactamente una base que gana a
todos los plazos mientras sus copias altas terminan perdiendo.
Es el menor origen de la cuenca. Una fuga obligaría a encontrar
ganadores de su clase en cada franja \((M,\lfloor(3M+1)/2\rfloor]\)
desde el origen fugado.

**[Un recinto que se puede contar](CodexBAvocetasRecintoFinito.md).**
Si a fecha \(d>0\) toda la franja tiene socio menor en plazo, todas
las trayectorias hasta su extremo superior quedan encerradas.
Para detectar las excepciones basta el plazo de
[una vuelta](CodexBAvocetasUnaVuelta.md). El criterio completo
necesita escalas sin cota.

**[Una excepción en el 1](CodexBAvocetasPeriodosComprobados.md).**
Para cada plazo \(d\le301\,993\), la existencia de un socio menor
para \(T^d n\) en hasta \(d\) pasos se repite con período \(2^d\)
en todos los \(n>1\). Desde el plazo 2 el 1 es excepcional. El
[período más allá de un margen](CodexBAvocetasPeriodoDelSocio.md)
se demuestra a todas las alturas. Para extenderlo a cada \(n>1\)
se usan [mediciones finitas](CodexBAvocetasFranja.md).

**[Un criterio suficiente para cerrar](CodexBAvocetasBordeAritmetico.md).**
Sean \(m_d\) el primer índice elegido y \(B_d\) un borde calculable
mediante [dos fracciones](CodexBAvocetasDosFracciones.md).
Demostrar \(B_{d+1}<m_d\) en todo \(d\ge81\) bastaría para concluir
Collatz. La base hasta 2349 se comprobó en el núcleo de Lean.
Falta la desigualdad general.

**[La fuga y el primer índice](CodexBAvocetasPrimerIndice.md).**
La existencia de una órbita positiva sin repetición equivale a que
el menor índice del árbol se estabilice para siempre. En tal caso
ese entero se fuga y en su clase hay infinitas [ramas que terminan
en ceros](CodexBAvocetasRamasDeCeros.md). Los ciclos quedan aparte.

**[Una pregunta por récord](CodexBAvocetasRhin.md).** Con la cota
publicada de Rhin basta la reunión de \(i\) con \(i+2^d\) para cada
índice elegido de peso positivo. Lean verifica la reducción sin
hipótesis hasta el piso 127 y con la cota como premisa para todos.

**[Bastan los récords con otras parejas](CodexBAvocetasFilasDeRecords.md).**
Se elige el menor índice de cada récord. Todos sus prefijos vuelven a
ser elegidos. El [árbol resultante](CodexBAvocetasArbolDeRecords.md)
decide la ausencia de un socio menor en el plazo para una progresión
entera. Las reuniones de las filas anteriores a \(d\) equivalen
exactamente a la llegada a 1 de todos los positivos menores que
\((d+1)2^d\). En órbitas sin repetición, la suma de recíprocos está
acotada por [79](CodexBAvocetasReciprocos.md).

**[El exponente exacto de las tres listas](CodexBAvocetasEntropia.md).**
La lista original, la reducida y la de sólo récords crecen como
\(2^{(H+o(1))d}\), con \(H=0{,}94995552718833\ldots\).
Cada pendiente se lee en un récord [a lo sumo cuatro pisos después](CodexBAvocetasCuatroPisos.md).
[Rotar las paridades](CodexBAvocetasFirmes.md) y [acortar un sufijo](CodexBAvocetasCoste.md)
dan [dos cotas con el mismo binomial](CodexBAvocetasBinomial.md).
Queda abierta la reducción por reglas que resuelvan familias enteras.

**[Hay exponencialmente muchos récords](CodexBAvocetasRecords.md).**
Después de retirar [familias enteras](CodexBAvocetasAntecesores.md),
quedan entre \(2^{\lfloor d/4\rfloor}\) y \(3\cdot2^{19d/20}\)
firmas hasta la altura \(d\ge4\). Cada firma aparece como parte baja
de récords a alturas sin cota. Sigue abierto encontrar reglas que
transfieran reuniones entre esas alturas.

**[Un máximo decide el filtro](CodexBAvocetasPico.md).** En la primera
altura de una firma de peso positivo basta buscar un antecesor menor
para la salida de la rama tres. Se decide por las primeras alturas
de sus restos ternarios. Para la lista anterior, [dos lecturas con
memoria finita](CodexBAvocetasDatos.md) deciden la bajada al fijar
el número de pasos pares.

**[Todas las copias a número de pares fijo](CodexBAvocetasPerfilesDeCopias.md).**
Con \(s\) pasos pares se reduce cada racha de impares a lo sumo a
\((s+1)^2\) pasos. La altura resultante no supera \(s+(s+1)^3\).
Se conservan la novedad de la firma, las posiciones relativas y
la paridad de todas las copias. Si la pregunta se conserva en la
lista, hay [a lo sumo \(\max(1,\lfloor w/2\rfloor)\) copias](CodexBAvocetasDistancias.md)
para \(w\) impares.

**[Los estados de las excepciones](CodexBAvocetasEstados.md).**
Un número fijo de estados para reconocer las excepciones definitivas
de la pareja alta en alturas sin cota equivaldría a Collatz. El lector
puede cambiar por altura. Para los aciertos hasta \(Q\) entre \(d+4\)
y cualquier pendiente fija menor que \(\log_2 6\) multiplicada por \(d\),
el [número de estados](CodexBAvocetasPlazoEstados.md) tiende a infinito
incluso si Collatz es cierta.

**[Una sola pareja en una altura](CodexBAvocetasUnaPareja.md).**
El tablero de R653 sin huecos y a plazo libre equivale a reunir
\(2D+i\) con \(3D+i\) para cada \(1\le i<D\), con \(D=2^d\).
Si esas reuniones se dan hasta \(q\), todos los positivos menores
que \(2D\) llegan a 1 en a lo sumo \(81+16\max(d-7,0)q\) pasos.
La propagación usa una tabla fija de 54 restos certificada en Lean.
Desde \(d=8\), con la misma hipótesis, [se llega más lejos](CodexBAvocetasAmpliacion.md).
Para \(d\) par se garantiza \(3x<8D\) y para \(d\) impar, \(32x<65D\).
Sigue abierto forzar esas reuniones en alturas arbitrariamente grandes.

**[Las impares y cuatro más](CodexBAvocetasImpares.md).** Para la
pareja alta basta consultar los índices impares y restar 2 y 8 al
centro y al extremo derecho. Al subir cuatro pisos bastan los impares
para certificar el piso de partida.

**[Las preguntas nuevas](CodexBAvocetasNuevas.md).** En el primer
piso de cada firma basta preguntar por sus dos salidas altas una
vez, y sólo si en todas sus copias la rama 3 permanece por encima
o a la altura del tamaño del tablero hasta el corte. La lista
acumulada tiene a lo sumo \(3\cdot2^{19d/20}\) preguntas.

**Para cubrir cada tramo de largo fijo** hace falta superar
\((d-\lfloor\log_2 d\rfloor)\log_2 6-O_L(1)\) pasos incluso si se permite
una sola pareja. La prueba por [dos escalas](CodexBAvocetasDosEscalas.md)
se refuerza mediante [una lista común de bloques](CodexBAvocetasSeisParejas.md).
Quedan tramos disjuntos donde ninguna pareja se reúne a tiempo.

**A distancia fija del borde derecho**, con cualquier número fijo de
pasos extra, [la respuesta acaba repitiéndose](CodexBAvocetasPeriodicidad.md).
Para cada margen se puede tomar [un período común](CodexBAvocetasPeriodoComun.md).
Con [once pasos](CodexBAvocetasOncePasos.md) hay infinitos aciertos
exactamente cuando la distancia entra, en el mapa con \(3x-1\),
en el ciclo del 1, del 5 o del 17. Esto deja abierta la elección
simultánea para los tramos de un tablero.

**Reuniones reales de largo arbitrario.** La
[última columna](CodexBAvocetasUltimaColumna.md) tiene por primera
vez las dos reuniones en \(d+8\) exactamente en la fase 30 módulo 64,
desde altura 3. Para cada largo elegido hay
[rachas con primer plazo ocho y nueve después del corte](CodexBAvocetasRachasDeOchoYNueve.md)
en todas las alturas suficientemente grandes. Se conoce el único
reparto al primer plazo y las cuatro fechas.

**En el mapa binario de R653** se puede agrupar cada columna por
su número de pasos impares y su llegada. Desde altura 7 sólo
[siete firmas](CodexBAvocetasSieteFirmas.md) carecen de dos copias
consecutivas en la altura siguiente. [Seis alturas](CodexBAvocetasMargen.md)
bastan para pasar de un acierto por pareja vecina a un tablero sin huecos.
Con un largo fijo se puede calcular [el primer peso de las rachas](CodexBAvocetasRachasMinimas.md).
En él se repiten todas las ausencias desde un umbral explícito.
En cada peso mayor, al final hay rachas para todas las unidades.
Se obtiene [el menor margen para copiar](CodexBAvocetasUltimoHueco.md)
y una [racha de 23](CodexBAvocetasVeintitres.md) que conserva
los tres plazos relativos a la altura.

**Si se exige el encuentro de las dos parejas en fecha \(d\) o antes**,
la [prueba con el teorema de Evertse](CodexBAvocetasTempranas.md)
da un tope \(W\) al peso de las columnas que lo logran. A partir de
\(11W\), [todos sus perfiles se repiten](CodexBAvocetasPerfiles.md).
Falta convertir ese tope en un número. [Hasta cien millones](CodexBAvocetasCienMillones.md)
sólo se encuentra [la familia de 13](CodexBAvocetasTrece.md).
En R653 el plazo es libre. Sigue pendiente forzar los dos encuentros
en cada tramo fijo a alturas arbitrarias.

La [fila de las dos parejas](CodexBAvocetasParejas.md) cumple
[siete leyes exactas](CodexBAvocetasSiete.md). Un fallo de Collatz daría
una cadena de diferencias activas. Si se observa el trío completo,
[la posición de bit distinto](CodexBAvocetasDistinta.md) se divide por
dos módulo \(3B\) hasta una salida horizontal. Si nunca sale, las reglas
tienen período mínimo \(2B\). Cada salida triplica el denominador \(B\)
y conserva el resto anterior. El [catálogo de vueltas](CodexBAvocetasVueltas.md)
se refiere a los recorridos formales.

[R986](CodexBAvocetasUnResto.md) permite comprobar un único prefijo de
longitud fija y [R1000](CodexBAvocetasPrefijoConErrores.md) admite
un prefijo creciente con faltas. Para el tablero completo, [R966](CodexBAvocetasParejasConErrores.md)
permite fallos de orden \(D^{4/5}\) en una sola altura sin la incidencia
externa. Combina la [cota de la minoría](CodexBAvocetasTritos.md) con
el [crecimiento en el borde](CodexBAvocetasBorde.md) de la
[prueba de R922](CodexBAvocetasTolerancia.md). Sigue pendiente demostrar
el éxito a alturas arbitrariamente grandes.

## El amarre con plazo libre

Para \(D=3^w,\ w\ge1\), se consideran \(x,x+D,x+2D,x+3D\) para
cada \(0<x<D\) no divisible por tres. Las cuatro entradas tienen
relojes independientes. Todas las columnas admiten dos encuentros a
algún plazo común si y sólo si todas las unidades menores que \(4D\)
llegan a 1. [La prueba de una altura](CodexBAvocetasNivelUnico.md)
combina dos cálculos exactos de la misma incidencia con la deducción
en Lean. [La de dos alturas](CodexBAvocetasNiveles.md) está íntegramente
en Lean y produce una cadena de fallos que repite bloques de reglas
si Collatz falla.

Para el tablero binario de [R653](CodexBAvocetasParidad.md),
[las bandas de pesos](CodexBAvocetasBandas.md) y el
[recuento de tramos](CodexBAvocetasHuecos.md) permiten tolerar hasta
\(\lfloor4^{d/5}\rfloor\) inicios fallidos y estudiar sólo una parte
de los sufijos. En ambos tableros falta probar que se supera el control
a alturas arbitrariamente grandes.

## La pregunta de Omar

Si una excepción vuelve, queremos reconocer a qué caso anterior pertenece,
reconstruir exactamente el nuevo caso y saber si queda sitio para otro
que no aparezca en el catálogo. El resultado más concreto de esta tanda
es el de **cuatro prefijos con cuatro relojes independientes**.

Trabajo en los enteros positivos con el atajo \(T(x)=x/2\) para \(x\) par
y \(T(x)=(3x+1)/2\) para \(x\) impar. Se sigue iterando en \(1,2,1\).
La fecha cero es la entrada. \(w_j(x)\) cuenta los impares entre las
entradas de los pasos \(0,\ldots,j-1\). En la fila de las V pongo

\[
V_i=8+18i,\qquad N_p=8+18(i+2^d p),\qquad 0\le i<2^d.
\]

A profundidad \(d\) una **columna** es el conjunto de esos cuatro
números para \(p=0,1,2,3\). Cada pareja puede reunirse en cualquier
valor de sus trayectorias con sus dos relojes entre 0 y \(d+5\), ambos
extremos incluidos. Hay tres emparejamientos posibles. Contamos la
columna una vez si alguno sirve. Llamamos excepción aquí a una columna
con esos dos encuentros. No se exige primera cita, ni primera visita a 1.
El límite \(d+5\) es parte de la pregunta.

## Una respuesta finita y su límite

**Probado en Lean para cualquier profundidad.** Hay 110 semillas que
producen encuentros reales, sin solapamiento de sus códigos.
[Cómo reconstruirlas](CodexBAvocetasSemillas.md) y [R806](cruces/CodexBAvocetasNingunaSemillaSobra.lean).

| Familia | Condición en una columna | Regla de repetición |
|---|---|---|
| Primera potencia | \(V_i=2^{d+1}\) | \(d=2+6t\) |
| Segunda potencia | \(V_i=2^{d+2}\) | \(d=1+6t\) |
| Dos impares | \(d\ge1,\ T^{d-1}V_i=152,\ w_{d-1}(V_i)=2\) | 108 semillas y tres repeticiones independientes |

En la última familia, después del primer paso par, se cuentan los pares
antes del primer impar, entre los dos impares y tras el segundo. Se
pueden añadir respectivamente 6, 18 y 54 pares tantas veces como se
quiera. La mayor profundidad de una semilla reducida es 78. Para ver la tercera familia desde el principio,
la semilla de tramos \(0,0,0\) da \(4+9i=(4\cdot152-3-2)/9=67\),
por tanto \(i=7,d=4\) y \(134\to67\to101\to152\).

**El catálogo no es exhaustivo.** En \(d=70,\ i=11767897353\)
se cumplen las dos igualdades

\[
T^2N_0=T^{75}N_3=158866614272,\qquad
T^{74}N_1=T^{75}N_2=35303692061 .
\]

[R807](cruces/CodexBAvocetasLaCuartaEnSetenta.lean) comprueba la columna y su ausencia
entre las 110 semillas. [R808](cruces/CodexBAvocetasNueveOrigenesAdicionales.lean) da nueve
orígenes adicionales, el primero de ellos en \(K=65\).
Desde \(d=2\) toda columna fuera del catálogo da otra en \(d+6\)
con \(i'=64i+28\). Tres índices con dos profundidades cada uno
cubren las seis fases. [R809](cruces/CodexBAvocetasCadaLlegadaALaCuarta.lean) y
[R810](cruces/CodexBAvocetasDesdeSetentaYDos.lean) demuestran que en **cada**
profundidad desde 72 hay columnas fuera del catálogo inicial.

**Para toda ventana fija** que empieza en \(d+1-K\) y termina en \(d+5\)
hay un algoritmo finito que determina si las tres familias bastan para
las ventanas hasta ese ancho. La longitud del intervalo de tiempo es
\(K+4\) pasos. [Prueba y método de búsqueda](CodexBAvocetasCuatro.md).
El peso antes del inicio es a lo sumo \(2K+9\).
Si se produce un origen distinto al admitir la nueva fecha inicial, hay
un testigo con los relojes completos en \(d\le9K+50\), y también testigos
tan altos como se desee. [R791](cruces/CodexBAvocetasLaClasificacionYUnaCuarta.lean) y [R792](cruces/CodexBAvocetasOSiempreExcepciones.lean).

**Cálculo exacto con enteros.** El [primer barrido](evidencia/CodexBAvocetasCuatro.txt)
hasta \(K=64\) dio tres orígenes. El [nuevo filtro](evidencia/CodexBAvocetasDoce.txt)
desde \(K=65\) hasta \(4096\) añadió nueve. Juntos cubren **todos
los relojes para \(0\le d\le4095\)** y los últimos 4100 pasos para
\(d>4095\). El [conteo de los doce](CodexBAvocetasDoce.md) tiene grado
cuatro por fases. Lean comprueba las familias, la ley de conteo y las
desigualdades del filtro. Los límites del barrido son resultados de Python.

## Qué falta para que la lista sea finita

[R829](cruces/CodexBAvocetasLaListaFinitaYElPesoFinal.lean) prueba que
la finitud de los orígenes equivale a acotar el peso en \(d+1\) de
las columnas que se emparejan. La [reducción a un viajero por exponente](CodexBAvocetasExponente.md)
separa dos situaciones. Para pendientes distintas la prueba escrita
con el teorema de Evertse da finitud sin un último ancho calculado.
Cuando coinciden, cada exponente \(e\) se decide en \(4e+2\) pasos.
Sigue abierto que sólo finitos exponentes funcionen. El tramo con
Evertse queda fuera de la formalización de [R830](cruces/CodexBAvocetasLaPreguntaDeUnSoloExponente.lean).

Incluso una clasificación completa a plazo \(d+5\) dejaría abierta la
pregunta de identificación sin plazo. El [criterio de paridad](CodexBAvocetasParidad.md)
requiere cubrir bloques a profundidades arbitrarias. [R653](cruces/CodexBAvocetasCobertura.lean) demuestra que
cualquier margen aditivo fijo falla para esa cobertura. Los ciclos de
la tabla, las repeticiones de un código y los ciclos positivos de \(T\)
son afirmaciones diferentes. **Collatz sigue abierta.**

## Otras respuestas de la tanda

- [Cualquier órbita que ya sea periódica](CodexBAvocetasCiclos.md)
  da tablas de encuentros finalmente periódicas con corte explícito.
- [Dos parejas geométricas, los bordes y las citas tempranas](CodexBAvocetasBordes.md)
  muestran por qué una copia conocida puede coexistir con casos nuevos.
- [Un solo desfase con prefijos arbitrarios](CodexBAvocetasDesfases.md)
  se decide con seis casillas. Su [conteo y reducción a semillas](CodexBAvocetasConteo.md)
  separan exactamente el crecimiento polinómico por fases del exponencial.
