# Codex B · Fase 5 · Los nueves y la identidad del viajero

[Las preguntas de Omar](../../fase5.md#las-tres-preguntas) ·
[Relaciones entre resultados](CodexBRelaciones.md) ·
[Mapa del cruce](CodexBMapa.md) · [Verificación y archivos](CodexBPruebas.md)

[Balance de los padres y Avocetas](CodexBBalanceDeLosAtaques.md) ·
[Ataque múltiple propuesto por Omar](CodexBAtaqueMultiple.md) ·
[Datos del cruce y consultas SQL](combinado/README.md).

**[R2160 · Cierre del cruce](CodexBAvocetasTodasLasFechas.md).**
Pausa solicitada por Omar. Para un [número dado de reglas](CodexBAvocetasNumeroDeReglas.md)
ya hay una decisión finita. En cada uno de los 6800 padres hay una
progresión que exige [tres](CodexBAvocetasTresReglasNecesarias.md)
y otra que exige [cinco](CodexBAvocetasCincoReglasNecesarias.md).
En la segunda el retraso óptimo aumenta en dos en una de cada tres
posiciones. Queda abierta la decisión sin presupuesto. El
[refinamiento a 50 tritos](CodexBAvocetasCincuentaTritos.md)
mantiene los 446 por debajo de la meta con estas cotas.

**[R2081 · Empates cerca de la reunión](CodexBAvocetasUltimosEmpates.md).**
Tras el [primer desacuerdo](CodexBAvocetasPrimerDesacuerdo.md) y las
[ocho filas con exceso hasta seis](CodexBAvocetasOchoEmpates.md), se
estudió el final sin acotar el exceso. Dos [controles independientes](CodexBAvocetasDistanciasImpares.md)
cubren 16 386 separaciones impares. Queda pendiente certificar en
Lean los tramos del filtro posteriores al primero.

**[R2053 · La lista de 8 777 entradas en Lean](CodexBAvocetasCuentaDelLector.md).**
R2045 demuestra que [un camino inverso](CodexBAvocetasCaminoInverso.md)
con apertura da una reunión real. R2048 permite iniciar la búsqueda
en los [últimos pasos](CodexBAvocetasDesdeElCruce.md). R2059 fija
el [tiempo y la altura](CodexBAvocetasVisitaDelCruce.md) exigidos
al propio rival. Sigue libre la duración del camino hasta la apertura.

**[Los finales comunes a todos los plazos](CodexBAvocetasFinalesFinitos.md).**
R2030 deja sólo de 10 a 131 pasos tras la última bajada de siete a
seis impares de ventaja. R2035 sitúa la ficha en la [trayectoria del
rival](CodexBAvocetasFichaDelRival.md) antes de una primera cita.
R2036 elimina múltiplos de tres. [Dos recuentos](CodexBAvocetasRecuentoFinales.md)
dan 8 777 candidatas. Sigue abierto si alguna se alcanza.

**[La frontera de la suma](CodexBAvocetasSumasLargas.md).**
R2019 descarta plazos rivales hasta 108 013 en Lean y hasta
52 733 407 bajo la comprobación externa de dos millones de distancias.
La [mayor suma de la guía](CodexBAvocetasMayorSuma.md) fija la
frontera de este argumento. Todavía no se sabe si basta algún plazo.

**[R2000 · El rival que llega desde abajo](CodexBAvocetasAlturaYDuracion.md).**
Frente a una guía y sin gastar más pasos, el [mismo rival](CodexBAvocetasMismoRival.md)
debe superar 2187 veces el origen y pasar al menos 65 547 veces por
encima del triple. La versión para rivales tardíos requiere una rama
inversa y una cota de altura. La [lectura desde el final](CodexBAvocetasExcesoSinDistancia.md)
deja libre la distancia inicial. Los [dos cálculos externos](CodexBAvocetasCumbres.md)
suben las cifras a 531 441 veces el origen y 32 000 011 visitas.

**[Las columnas vuelven juntas](CodexBAvocetasVuelvenJuntas.md).**
R1976 prueba la repetición simultánea de las primeras fechas y
sus ausencias para cualquier bloque finito de vecinos con pesos
ordenados. En los primeros 4096 hay [dos listas](CodexBAvocetasDosMinimos.md).
Se deciden en 33 pasos y se ven ambas en 27 posiciones. Son los
dos mínimos. Se busca qué fuerza una distancia nueva.

**[Reuniones a distancia seis](CodexBAvocetasDistanciaSeis.md).**
La columna de control tiene una sola banda. Las [visitas de la
guía](CodexBAvocetasSeisEnLaGuia.md) vuelven con saltos de 19 o 27
y se reúnen en 33 pasos. Su vecina carece de la entrada impar que
se necesita para adelantar el reloj.

**[La matriz de un reloj](CodexBAvocetasMatrizDeUnReloj.md).**
R1954 permite elegir [un solo origen](CodexBAvocetasUnSoloOrigen.md)
y R1960 da el cálculo con una trayectoria doble. El [lector
entero](CodexBAvocetasLectorEntero.md) de Lean certifica el descarte
hasta 65 547 pasos sin cómputo externo.

**[Cuándo hay un plazo uniforme](CodexBAvocetasPlazosUniformes.md).**
Con reloj rival fijo, R1943 convierte en una prueba finita la cobertura
de trayectorias con cualquier presupuesto fijo de pérdida. Mientras
el resultado para el plazo rival sea negativo, queda una
[progresión sin reunión](CodexBAvocetasDosSentidos.md), aunque se aumente
el plazo propio a cualquier valor fijo. Se busca si hay algún plazo mayor
que sí funcione.

**[Las distancias cuatro módulo seis](CodexBAvocetasCuatroModuloSeis.md).**
R1915 da un [examen finito por distancia](CodexBAvocetasUnaDistancia.md).
R1925 decide la existencia de un adelanto en cualquier guía con
[reloj rival acotado](CodexBAvocetasRelojDelRival.md).
Dos [controles independientes](CodexBAvocetasFasesPorDistancia.md)
descartan dos millones de distancias. R2019 aplica esa premisa a
los adelantos y empates ganadores hasta 52 733 407 pasos rivales.

**[El período mínimo de las esquinas](CodexBAvocetasTercerBit.md).**
R1881 fija la parte binaria para cualquier par de plazos. La
[parte ternaria](CodexBAvocetasRamaInversa.md) queda certificada hasta
el mismo horizonte para cualquier plazo propio. En el cuadrado de
36 pasos se necesitan 36 bits y 23 tritos.

**[El primer rival](CodexBAvocetasPrimerRival.md).** Para decidir
una reunión con un menor, por destino y hora rival \(k\) bastan
\(1+\lfloor k/12\rfloor\) orígenes. Se puede recortar la lista con
[los primeros bits](CodexBAvocetasBitsDelPrimerRival.md). Queda
encontrar plazos suficientes para garantizar una respuesta afirmativa.

**[Siete tablas](CodexBAvocetasSieteTablas.md).** Con pérdida de
hasta dos novenos, se reconstruye la tabla de cualquier largo de
final desde las de tres bits. En diez bits sólo 67 de los 1024
restos aparecen alguna vez. Para [cualquier presupuesto fijo](CodexBAvocetasTablasDeFinales.md)
hay un procedimiento finito de decisión y [retorno de bloques](CodexBAvocetasBloquesDeTablas.md).

**[Un calendario para todas las excepciones](CodexBAvocetasCopiarLaFamilia.md).**
Vuelven juntas las clases de un largo fijo. El número de las que
están cerca del máximo tiene [grado exacto](CodexBAvocetasGrado.md).
Con origen y pérdida acotados hay un [último largo](CodexBAvocetasTechoDeLaFranja.md).
Lean certifica [seis valores exactos](CodexBAvocetasSeisCierres.md)
a 44 y 256 bits. El coste creciente queda abierto.

**[Ocho u once](CodexBAvocetasOchoYOnce.md).** Las posiciones de
las excepciones a menos de un octavo tienen dos esperas posibles.
Para dos ramas firmes ya reunidas, [R1710](CodexBAvocetasRazonDos.md)
resuelve cuándo se pueden hacer coincidir los primeros cruces en
alguna copia. [R1717](CodexBAvocetasTechoDeLaPareja.md) da el
plazo mínimo para hallar otro largo de cola admisible.

**[Los tableros de cuatro ramas](CodexBAvocetasMapas.md).** Se
completaron 36 alturas binarias y 23 ternarias. Quince columnas
consecutivas comparten cuatro destinos a los 34 pasos.

**[La pareja que queda al final](CodexBAvocetasPareja44.md).**
Se probaron progresiones enteras donde la última reunión del
mapa se copia y los primeros cruces caen en el mismo destino.
La [ley de los dos pesos](CodexBAvocetasCrucesEnLaCola.md)
permite elegir esperas arbitrariamente largas.

**[Los dos plazos hasta 8 006 262 pasos](CodexBAvocetasVentanasConExcepciones.md).**
Con el [mapa de 44 bits](CodexBAvocetasFinal44.md) y la cuenta por
[dos conjuntos](CodexBAvocetasDosConjuntos.md), R1679 da un período
para cada rectángulo desde cualquier origen mayor que uno. La
existencia de un encuentro con algún menor sigue abierta.

**[Qué excepciones se repiten](CodexBAvocetasOctavo.md).** R1645
cuenta las clases a menos de un octavo del coste máximo. La [segunda
clase](CodexBAvocetasSegundas.md) de la franja más estrecha reaparece
cada dos o tres pasos. Se busca usar esta restricción para descartar
una [inversión de pendientes](CodexBAvocetasVuelco.md).

**[Base de 36 bits](CodexBAvocetasDosRelojes36.md).**
El [salto del cuadrado](CodexBAvocetasSaltoDelCuadrado.md) convierte
un mapa de prefijos firmes en acuerdo a todos los plazos para un
intervalo de orígenes. Se comprueba también qué orígenes [inician una
progresión](CodexBAvocetasInicios.md) con su misma lista y cómo puede
haber [tramos tan largos como se quiera](CodexBAvocetasTramosSinFila.md)
sin que exista una progresión infinita de esa lista.

**[Avocetas · Repetición de listas completas](CodexBAvocetasListasSinCota.md).**
R1561 da progresiones enteras con la misma lista exacta de
[plazos mínimos](CodexBAvocetasDosPlazos.md). La cantidad necesaria
de pares crece sin cota. R1572 [decide la repetición](CodexBAvocetasPruebaDeRepeticion.md)
de una lista cualquiera en toda una progresión. [Ocho ejemplos](CodexBAvocetasOchoListas.md)
del [censo hasta 67 108 864](CodexBAvocetasCensoDeEsquinas.md).

**[Avocetas · Socios sin plazo](CodexBAvocetasMargenParaTodosLosTiempos.md).**
Una [tabla finita](CodexBAvocetasTablaDelPerfil.md) estima todas las
respuestas de un origen con una cota conjunta del número de orígenes
donde se puede fallar. Hay [ley límite](CodexBAvocetasLeyDelPerfil.md)
incluso al observar las 6800 familias juntas.
El reconocimiento exacto a fecha fija [exige memoria sin cota](CodexBAvocetasDosLecturas.md)
en el modelo de una pasada por las cifras.

**[Avocetas · El primer ganador y el primer mapa abierto](CodexBAvocetasLosDosPrimeros.md).**
Si se separan, el menor contraejemplo termina en un ciclo. Si se
estacionan juntos, se fuga. El crecimiento sin cota del primer
ganador equivale a Collatz. Los [máximos globales hasta 96 pasos](CodexBAvocetasPuenteDeCierres.md)
combinan la cota demostrada con un [censo de primeras visitas](CodexBAvocetasCensoDeCierres.md).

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

## El amarre con plazo libre

En el tablero binario, [R1024](CodexBAvocetasMargen.md) recupera
todas las columnas de un piso si seis pisos más arriba hay un
acierto en cada par vecino. Sólo [siete firmas](CodexBAvocetasSieteFirmas.md)
carecen de dos copias vecinas en el piso inmediato. Para cada
longitud fija, [R1043](CodexBAvocetasRachasMinimas.md) determina
qué ausencias de copias se repiten y a partir de qué altura se
obtienen todas las llegadas a cada peso superior.
Ya se calcula [el menor margen](CodexBAvocetasUltimoHueco.md) entre
tableros y hay [23 columnas que repiten los tres plazos](CodexBAvocetasVeintitres.md).

Si los cuatro relojes deben terminar antes o en el corte \(d\),
[R1065](CodexBAvocetasTempranas.md) reduce los aciertos a finitos
pesos mediante un teorema externo de Evertse. Para un tope dado
[una altura](CodexBAvocetasPerfiles.md) contiene todos los perfiles
que se repiten. Hasta [peso cien millones](CodexBAvocetasCienMillones.md)
sólo sirve [la familia de 13](CodexBAvocetasTrece.md).
Sigue sin conocerse el tope universal.

Al añadir ocho pasos sí hay pesos arbitrariamente grandes. Las
[fases de la última columna](CodexBAvocetasUltimaColumna.md)
se copian en [rachas de largo arbitrario](CodexBAvocetasRachasDeOchoYNueve.md)
con plazos mínimos conocidos en cada piso suficientemente alto.
Para cualquier margen fijo, todas las distancias al borde derecho
acaban repitiendo la respuesta con [un período común](CodexBAvocetasPeriodoComun.md).
El inicio de la repetición puede variar. [El margen once](CodexBAvocetasOncePasos.md)
detecta exactamente las órbitas del reflejo que entran en tres ciclos.

Para cubrir todos los tramos del mismo largo, el plazo necesario
supera \((d-\lfloor\log_2 d\rfloor)\log_2 6-O_L(1)\).
La prueba por [dos escalas](CodexBAvocetasDosEscalas.md) y el
[conteo de bloques](CodexBAvocetasSeisParejas.md) producen
tramos disjuntos donde fallan las seis parejas.

Con plazo libre y sin huecos **[basta una pareja fija](CodexBAvocetasUnaPareja.md)**
en la misma altura. Para \(D=2^d\), reunir \(2D+i\) con \(3D+i\)
para \(1\le i<D\) garantiza que todos los positivos menores que
\(2D\) llegan a 1. Se usan quince tamaños de paso y dieciséis rondas
por altura. Bastan [las impares y cuatro más](CodexBAvocetasImpares.md).
Para pasar al piso siguiente sólo se añaden las [preguntas nuevas](CodexBAvocetasNuevas.md)
cuyas copias resisten. Hasta \(d\) se acumulan a lo sumo \(3\cdot2^{19d/20}\)
preguntas de reunión entre dos salidas.

La [lista reducida](CodexBAvocetasAntecesores.md) retira infinitas
preguntas. [Un máximo](CodexBAvocetasPico.md) decide cuáles.
La lista original, la reducida y los [récords](CodexBAvocetasRecords.md)
tienen el [mismo exponente exacto](CodexBAvocetasEntropia.md),
\(0{,}94995552718833\ldots\) bits por altura. Desde \(d=8\),
las mismas reuniones garantizan
[un intervalo mayor](CodexBAvocetasAmpliacion.md) que el doble.

[Sólo los récords](CodexBAvocetasFilasDeRecords.md) bastan al cambiar
las parejas. Elegir el índice menor de cada récord produce un
[árbol de prefijos](CodexBAvocetasArbolDeRecords.md). Con la
[cota de Rhin](CodexBAvocetasRhin.md), basta una pareja por récord.
El [mínimo de cada piso](CodexBAvocetasPrimerIndice.md) tiende a
infinito si y sólo si toda órbita positiva termina repitiendo.

En el problema de [las reuniones con el vecino](CodexBAvocetasBordeAritmetico.md)
quedan 13 preguntas hasta el piso 301 992 y se resuelven las 13.
Para buscar un socio menor del destino de corte hay un
[período demostrado](CodexBAvocetasPeriodoDelSocio.md) por encima de
un margen explícito. En [301 993 plazos](CodexBAvocetasPeriodosComprobados.md)
se extiende a todos los enteros mayores que uno.

En cada clase cíclica la [excepción persistente](CodexBAvocetasExcepcionesPermanentes.md)
es única. Una franja sin ganadores en un corte encierra todas las
trayectorias hasta su extremo superior en un [conjunto finito](CodexBAvocetasRecintoFinito.md).
Basta [una vuelta](CodexBAvocetasUnaVuelta.md) para leer las
excepciones de ese conjunto. Falta certificar escalas arbitrariamente grandes.

Cada una tiene [pocas copias cercanas](CodexBAvocetasDistancias.md).
Cuando se fija el número \(s\) de pasos pares, todos los
[perfiles de copias](CodexBAvocetasPerfilesDeCopias.md) se alcanzan
en alturas a lo sumo \(s+(s+1)^3\). El perfil determina si la
firma aparece por primera vez. [Dos lecturas finitas](CodexBAvocetasDatos.md)
deciden la resistencia de todas las copias para \(s\) fijo. Queda
por controlar la reunión de las dos salidas.

También bastaría [un número fijo de estados](CodexBAvocetasEstados.md)
para reconocer las excepciones definitivas de esa pareja, incluso
cambiando las reglas de un piso a otro. Para las excepciones por
[plazo corto](CodexBAvocetasPlazoEstados.md) desde \(d+4\) y con
pendiente menor que \(\log_2 6\) se demuestra lo contrario.

[R986](CodexBAvocetasUnResto.md) permite fijar \(\ell\ge1\) dígitos
ternarios y elegir un solo resto unitario por altura \(w=\ell+t\).
Basta que las \(3^{t+1}-1\) primeras parejas de su lista se reúnan
a algún plazo común para \(t\) sin cota. El [trío de R967–979](CodexBAvocetasDistinta.md)
explica la repetición y el caso en que se añade otro dígito.
[R1000](CodexBAvocetasPrefijoConErrores.md) permite también que
crezca el prefijo y tolera fallos dentro de la lista elegida.
Para la lista completa de [dos parejas fijas](CodexBAvocetasParejas.md),
[R966](CodexBAvocetasParejasConErrores.md) admite hasta
\(K(3^w)^{4/5}\) columnas fallidas para cualquier entero fijo \(K\ge0\).

[Dos alturas](CodexBAvocetasNiveles.md) bastan en Lean para recuperar
todo su intervalo de unidades. [Una altura](CodexBAvocetasNivelUnico.md)
basta con una incidencia verificada por dos programas. Si aparece un
fallo de paridad, cada nivel posterior contiene uno. Para el tablero
binario, [R856 y R863](CodexBAvocetasHuecos.md) toleran una cantidad
exponencial de huecos. Queda probar el éxito a alturas arbitrarias.

## Qué excepciones vuelven

[Avocetas](CodexBAvocetas.md). Para cada órbita que ya
entró en un ciclo, [una tabla finita](CodexBAvocetasCiclos.md)
reproduce todas las reuniones y fallos entre prefijos acotados con
margen fijo. Para cuatro prefijos de la fila de las V con plazo \(d+5\),
[110 semillas](CodexBAvocetasSemillas.md) dan tres familias de
emparejamientos válidos a cualquier altura. [R807](cruces/CodexBAvocetasLaCuartaEnSetenta.lean)
da un caso fuera de ellas en profundidad 70. Cada excepción se copia
cada seis niveles. [R810](cruces/CodexBAvocetasDesdeSetentaYDos.lean)
prueba que las hay en todos los niveles desde 72.

## Una tabla repetible y un reloj elegible

[R614–628 y relevo del 23](CodexBTandas20261222.md#lo-que-faltaba-anotar).
Al dejar libre la franja binaria se pueden fijar a la vez el número
de impares y la fecha de primera llegada a 1 de una racha. Para cada
longitud hay constantes \(W,C\). Bastan \(w\ge W\) impares y una
fecha \(d\ge\lceil7w/3\rceil+C\) del atajo. También se pueden pedir
filas completas de los 6800 padres, ajustando las constantes.

[Elegir el tiempo de primera llegada](CodexBElegirElTiempoDeUnaRacha.md).
Bajo cualquier prefijo y en cada profundidad n suficientemente grande,
se puede pedir una racha con fecha de primera llegada al 1 entre n y
3n, con un error acotado independiente de n y del plazo. R605 da una
tabla de 4782 hojas que puede repetirse indefinidamente hacia atrás
desde cualquier unidad. R611 conecta esas rutas con los prefijos.

## Dos límites al buscar al vecino

[Los récords del saldo](CodexBLaMarcaDeLosRecords.md) producen V
de la clase de 1 que descartan toda una franja alrededor del cociente
por nueve para una fusión de peso ajustado, incluso con tiempo
ilimitado. Si un vecino llega a reunirse con la V, [el mayor de los dos
relojes](CodexBCuantosPasosExigeLaUve.md) debe alcanzar al menos
65/89 del logaritmo binario entero de la V salvo una constante que
depende del radio. Al permitir cualquier cita con dos relojes, hay otras V
donde [todos los vecinos llegan a 1 y ninguno se reúne en el plazo](CodexBTodosDespuesDelCorte.md).
Los dos resultados son incondicionales. El criterio siguiente sigue
siendo una vía abierta porque sólo exige que se conserve la clase.

## Una V y el vecino de su cociente

[Al borrar dos tritos](CodexBUnVecinoBajoLaUve.md) de cada posición
y de dos ramas que llega a 1, ¿hay siempre un número que llega a 1
a distancia acotada de \(\lfloor y/9\rfloor\)? R581 demuestra en
Lean que un radio uniforme, desde cualquier umbral, bastaría para
Collatz. Si hubiera otra clase, faltarían vecinos simultáneamente
en tantas escalas ternarias como se pida.

El [viajero que reconstruye el mapa](CodexBElViajeroDeCadaDireccion.md)
permite poner cualquier prefijo sobre una dirección. El plano tiene
[tres copias por punto](CodexBTresCopias.md). En un conjunto finito
de puntos basta demostrar que las respuestas conjuntas favorables se
conservan al leer el siguiente bit. Tanto el radio como la implicación
uniforme siguen abiertos.

## Cómo leer cada altura con menos representantes

En una potencia de cuatro, [insertar un cero tras el primer uno](CodexBLaMarcaDelMenor.md)
y conservar la llegada a 1 en una dirección basta para certificar todo
el intervalo asociado. El [frente de destinos](CodexBFrenteTernario.md)
conserva sus clases con una lista de tamaño sublineal. Cada destino
tiene dirección en [el mapa de las V](CodexBVueltasDeDosYCuatro.md).
La vuelta completa por cada piso se divide en bloques de dos y cuatro.
Queda por decidir qué pasa entre pisos sin límite de altura.

## La igualdad de un solo par de prefijos bastaría

[El teorema de los dos prefijos](CodexBDosPrefijos.md) distingue
la identidad de dos viajeros de la identidad de todas sus
continuaciones binarias. Para resolver Collatz sería suficiente
encontrar dos prefijos distintos con esa segunda propiedad.
**Sigue abierto** probarla para un par fijo.

[Cada prefijo](CodexBCadaPrefijo.md) admite cualquier clase, incluso
fijando las últimas cifras. En [una sola subfamilia](CodexBPerfilesDeUnaSubfamilia.md)
bastaría un acuerdo por cada tramo de tamaño fijo a profundidades
sin cota. Si se escogen los prefijos después de fijar el corte,
hay [copias perfectas hasta ese corte](CodexBCopiasHastaElCorte.md)
aunque Collatz fuera falsa.

## Una tabla finita de V que se repite a toda profundidad

Con [18 fórmulas](CodexBArbolDeDiecinueve.md) se construye un árbol
binario completo dentro de cualquier clase. En cada tramo hay 19 pasos
y dos impares. Las direcciones de dos puntos indican dónde y cuándo se
juntan. Un posible escape tendría el mismo árbol.

[El mapa completo de una subfamilia](CodexBMapaUniversal.md) permite
elegir [un representante por clase](CodexBPrimeraUveDeCadaClase.md).
Si se demuestra que una racha sin representantes nuevos se prolonga
siempre bajo una regla concreta, queda un chequeo finito. La existencia
de esa regla sigue abierta.

## Cómo se cuentan las V de un mapa

[Ordenar las ramas por tritos](CodexBTriangulacionPorTritos.md)
permite reconstruir todas las parejas a partir de los vecinos.
En los 6800 orígenes de padre, 6799 bordes recuperan los 23 116 600
pares. [Las V que faltan](CodexBConservacionDeLasUves.md) cuentan
exactamente los grupos que quedan separados. El número de grupos
en los primeros viajeros de [una sola subfamilia](CodexBMesetaDelMapa.md)
se estabiliza si y sólo si finitos representantes bastan para todos
los positivos. La estabilización sigue abierta.

[Las capas nuevas](CodexBCapasDeEscape.md) cuentan cuántas clases
escaparían en una muestra. Los representantes de los 6800 padres
cerraron el grafo en la fecha 158. [Cómo reconocer una primera V](CodexBUvesEnLaVentana.md)
y [cuántas se fuerzan en tiempo finito](CodexBDosLimitesDelMapa.md)
separan la mejora del porcentaje de la prueba de cierre.

## Leer el tiempo de una V en una fracción

[La fracción del mapa](CodexBFraccionDelMapa.md) guarda el tiempo
hasta la primera entrada en el ciclo de 1 y 2 en el exponente de
tres del denominador reducido. [La clasificación](CodexBCicloPorDenominador.md)
distingue una órbita que se repite de un posible escape sin
repeticiones. Falta demostrar que cada entero positivo tiene una
fracción con el factor 55 y sólo potencias de tres adicionales.

[La diferencia entre dos mapas](CodexBLaFraccionDeDosViajeros.md)
guarda la fecha de su primera V para cada desfase, incluso si
se unieran antes de escapar juntos. [El umbral de lectura](CodexBUmbralDeUnaUve.md)
dice qué longitud basta hasta una fecha fijada. En la igualdad
del umbral hay falsas V que se deshacen con una cifra más.

[Primera pareja de cada ancho](CodexBCambiosDePareja.md) ·
[Máximo por franja](CodexBCuatroEsOptimo.md) ·
[Copias de altura opuesta](CodexBSubidaYBajada.md) ·
[Control por enteros](control/CodexBFraccionDelMapa.py).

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

