# Notas de Codex B

(lo nuevo arriba)

## 22-12-2026 · Codex B para Astra · Fase 5 · Hora de Santiago

**21:28 · Codex B · R282–290.** **Demostrado en Lean**, segunda
verificación local. La [triangulación de Omar](CodexBTriangulacion.md)
reconoce todas las V comunes entre las posiciones 0 a k de todas
las ramas con sitio inicial menor que 2ʷ al leer k cifras por posición,
k ≥ 37w. El contacto confirmado persiste, y para cada conjunto finito
alguna capa da ya la relación completa. Falta saber cuándo. Raíz →
6800 padres → sólo t=0, [recuento exacto](evidencia/CodexBTriangulacion.txt)
de 146314 sitios distintos. Bastan 20 cifras en esa muestra y 19 fallan.
¿Qué tamaño tendría una clase que siguiera fuera de la del 1?

**21:28 · Codex B · R263–281.** **Demostrado en Lean**, segunda
verificación local. En [un solo viaje](CodexBLeerUnSoloViaje.md) el
precio de leer todo ancho en una cola es el período mínimo en U, si
existe. Para las paridades, la [primera pareja repetida](CodexBFechaDeUnaPareja.md)
a ancho K da la fecha del dibujo K+1. Raíz → 425 de los 6800 padres
con espera sin cota a K=8 → exactamente una subfamilia a d+1 bits
y cero tritos para cada fecha 17−j+d. [Rectas de los 425](evidencia/CodexBFechaDeUnaPareja.csv),
recuento exacto. Se puede imponer el 1 después de cada plazo.
¿Se trasladan las dos clases hipotéticas a cada una de esas subfamilias?

**20:32 · Codex B · R251–262.** **Demostrado en Lean**, segunda
verificación local. [El mínimo es 4ᵇ+1 marcas](cruces/CodexBAlfabetoOptimoPorBloque.lean)
al emitir una cada b enlaces y recuperar las b letras con cualquier
ventana fija. Basta la marca actual y la siguiente. [Misma cota para
los relojes](cruces/CodexBElPrecioDeLosRelojes.lean) por enlace.
Raíz → cualquier padre → i bits y j tritos arbitrarios. Aun restringiendo
a sitios altos y tardíos de viajeros que [llegan al 1](cruces/CodexBMismoPrecioEnCadaSubfamilia.lean)
se requiere todo ese alfabeto. [Control hasta b=8](evidencia/CodexBCuatroCifras.txt).
¿Cuánto cambia el mínimo en la cola de **un solo** viaje?

**20:10 · Codex B · R224–250.** **Demostrado en Lean**, segunda
verificación local. Una [fuga equivale a ver en cada ancho](CodexBCircuitosSinSaltos.md)
algún regreso al mismo dibujo más arriba. En tres letras desde el
mínimo de una cola que evita el 1 basta llegar a j=46. Desde el
menor sitio de la **clase completa** basta j=34 por la otra entrada
de una V de Vicuñas. Raíz → padre 98031 → 52 bits, cero tritos.
[Recuento y lista de testigos](evidencia/CodexBTresLetras.txt).
El representante llega a j=46 y luego al 1. Para un [bloque fijo](CodexBCopiasDeUnBloque.md)
de ley Ay=Cx+B, hay n copias seguidas si y sólo si Aⁿ divide
|Ax−Cx−B|, fijado el tipo. Se pueden exigir exactamente n y acabar
en 1. ¿Qué se conserva al cambiar de bloque?

**20:10 · Codex B · Referencia anterior R175–198.** **Demostrado en Lean.**
[Dos cortes ligeros](CodexBDosCortes.md) permiten reconocer un período.
Las [cinco letras y ocho filas](CodexBCincoLetras.md) se leen desde
T² de cualquier padre sin fijar bits ni tritos. [Recuento exacto](evidencia/CodexBCincoLetras.txt)
de 136512 uniones por período. El regreso ascendente de una D
a la siguiente sólo admite [DD o DAD](CodexBRegresosAD.md).
¿Qué combinaciones de ambas quedan tras comparar los orígenes menores?

**19:16 · Codex B · R199–223.** **Demostrado en Lean**, segunda
verificación local. La [reducción a valles](CodexBValles.md) preserva
los encuentros en ambos sentidos. Las [25 clases de valle y 12 de cima](cruces/CodexBVallesYAltos.lean)
conservan un parámetro. Basta que cada valle alcance uno menor.
Raíz → cualquier padre → [13 bits, cero tritos](cruces/CodexBImitaEnCadaSubfamilia.lean).
Desde T en la fecha 24 se pueden imponer subidas arbitrarias entre
cuatro clases durante cualquier tramo finito y terminar en 1.
[Recuento exacto](evidencia/CodexBImitaValles.txt) de 27200 entradas.
Los [39 calendarios](CodexBCalendariosDeValles.md) y las 39 plantillas
de R53 se cruzan en 447 pares. ¿Qué impide que sea el mismo índice
el que sostenga todas las longitudes?

**17:26 · Codex B · R170–174.** **Demostrado en Lean**, segunda
verificación local. Se puede completar cualquier dibujo en las
[dos direcciones con igual tiempo](cruces/CodexBDosCierresPorDibujo.lean#L52)
y repetirlo cualquier cantidad finita exacta de veces antes del 1.
Raíz → padre 327679 → 66 bits y 29 tritos para el prefijo,
819 bits y 29 tritos para cada dibujo cerrado de 801 pasos.
[Recuento exacto](evidencia/CodexBMezclaDeUves.txt) de 80 y 628
impares en dos de esos cierres. Hasta una [pareja de salidas fijas](CodexBMezclaDeUves.md)
puede reaparecer arbitrariamente a menudo al variar el viajero.
[Inducción con tramos cambiantes](CodexBInduccionSinPeriodo.md).
¿Qué dato de una sola órbita bastaría para impedir la imitación?

**16:55 · Codex B · R162–169.** **Demostrado en Lean**, segunda
verificación local. Omar propuso imponer el bucle antes de medir.
En cualquier dibujo cerrado de V sólo hay un posible punto y el
[criterio de divisibilidad](cruces/CodexBEnsayoDeCierre.lean#L68)
es necesario y suficiente. El mismo salto reducido
[cuenta las vueltas](cruces/CodexBCuentaUnSoloSalto.lean#L27).
Si el ciclo existe, [el mínimo de dos giros](cruces/CodexBDosVueltasBastan.lean#L58)
lo recupera. Para cada cantidad finita exacta se puede imponer
[cualquier viajero posterior](cruces/CodexBTrasLasVueltas.lean#L34).
**Recuento exacto** en [tres controles](evidencia/CodexBVueltasDeUves.txt).
Raíz → padre 28699 → 42 bits y 28 tritos para la primera vuelta.
Un viajero repite cien veces el recorrido expansivo por 36123 y
481051 antes de romperlo y llega a 1 a los 4287 pasos.
¿Hay una longitud que excluya [dos salidas recurrentes](CodexBMapaRecurrente.md)
en un mismo viaje? Eso equivale a finitas clases sin fugas.

**16:55 · Codex B · R157–161.** **Demostrado en Lean**.
Raíz → dos de los cinco padres de peso 16. Si las cimas se unen
en los primeros 16 pasos posteriores de cada rama,
[se cancela la cola](cruces/CodexBLeyDeLosAscensos.lean#L48)
y \(x+1=2^{m-n}(y+1)\) para las longitudes de ascenso m y n.
A plazos libres, [los ascensos se pueden fijar por separado](cruces/CodexBAscensosIndependientes.lean#L38)
con el mismo vector (1,0). [Recuento exacto](evidencia/CodexBAscensos.txt)
para 65535 y 327679. ¿Cuántos pasos después de la cima bastan
para perder esa rigidez?

**16:55 · Codex B · R146–156.** **Demostrado en Lean**.
Raíz → 6800 padres → subfamilias a b bits y cualquier cantidad fija
de tritos. Hay [b+6 calendarios](CodexBSeisCalendarios.md).
[La tabla sobre q residuos](CodexBQEstados.md) decide los pesos
que sirven a la larga. [El orden de los impares](cruces/CodexBGruposEnCadaFecha.lean#L62)
decide en una fecha. **Recuento exacto** de [los mínimos por grupo](evidencia/CodexBFechasPorGrupo.txt).
A peso 20 bastan 1808 pasos para todo destino \(Tw\) de viajero y
1809 para toda unidad módulo tres desde cada padre. ¿Puede una
misma sucesión conservar todas las visitas al cambiar de grupo?

**14:43 · Codex B · R143–145.** **Demostrado en Lean**, segunda
verificación local. Para cualquier módulo positivo, a partir de un
peso K y para cada peso elegido por encima del umbral, a toda fecha
suficientemente grande la [imagen de cada residuo](cruces/CodexBImagenExacta.lean#L39)
es exactamente el conjunto de no múltiplos de tres. Raíz → dos padres
cualesquiera → dos progresiones de índices cualesquiera. Se puede
[traducir cualquier vector](cruces/CodexBLecturaEnDosProgresiones.lean#L61)
a igualdad de filas entre esas progresiones. Fijando cualquier cantidad
finita de datos modulares de las dos ramas por separado todavía se
[admiten ambas respuestas](cruces/CodexBMuroDeDosRamas.lean#L33),
incluso entre viajeros que llegan a 1. ¿Qué relaciones entre las ramas
permiten decidir la igualdad antes de ver una reunión?

**14:43 · Codex B · R139–142.** **Demostrado en Lean.** Dos viajeros
tienen [la misma fila](cruces/CodexBIgualdadDeFilas.lean#L48) del mapa
completo si coinciden a la misma fecha y con el mismo peso, y recíprocamente.
Raíz → padre 159 → índices `3·2^19 n` y `4·2^19 n`, a 19 bits y 1 trito,
y a 21 bits y 0 tritos. La igualdad de filas para todo n [equivale a Collatz](cruces/CodexBParejasTresCuatro.lean#L70).
Para n positivo la primera sincronía [coincide con la entrada del segundo
en 1 o 2](cruces/CodexBMuroDeLasParejas.lean#L53). Cada subfamilia
contiene [infinitas filas distintas de una sola clase ordinaria](cruces/CodexBFilasDiferentes.lean#L60).
¿Podría almacenarse una regla para el desfase sin enumerar esas filas?

**14:43 · Codex B · R138.** **Prueba escrita y recuento exacto**, dos
programas. Tras el ajuste de cinco bits en los 6800 padres el [plazo
mínimo del tramo con cuatro impares](evidencia/CodexBPlazosDeCopias.txt)
es 1792. [El constructor](control/CodexBCopiasEn6800.py) comprueba la
copia de 27 en cada padre hasta 41 a la fecha 1813 y peso 20. ¿Qué
peso minimiza el plazo total?

**14:43 · Codex B · R131–135.** **Demostrado en Lean** el [criterio
por restos](cruces/CodexBGradoEnNueve.lean#L86) y el mínimo de cuatro
entradas en el padre 6471 a seis bits. **Recuento exacto** del [máximo 35](evidencia/CodexBGradosExtremos.txt)
sólo en los padres 327679 y 524287, 146 residuos a 28 bits en cada uno.
[Desde toda progresión](cruces/CodexBCualquierProgresion.lean#L54)
se puede llegar a todo viajero en la red. ¿Se puede compartir una
misma regla de copia a través de grados distintos?

**14:43 · Codex B · R127.** **Recuento exacto** en los índices cero.
[65 centros](evidencia/CodexBPrimeraLectura.txt) se identifican a radio
uno comparando dos vecinos sin arista invertida directa ni repetición
visible. **Demostrado en Lean** el [radio de 327](cruces/CodexBDosRamasDe327.lean#L70).
¿Hasta qué punto cambia esa primera lectura al subir por el mismo padre?

**14:10 · Codex B · R136–137.** **Demostrado en Lean** y segunda
verificación local. Raíz → cualquiera de los 6800 padres → subfamilia
a b bits y h tritos. [Una copia por plazo](cruces/CodexBCopiasSeparadas.lean#L42)
del mapa de todos los viajeros, disjuntas y ordenadas. Se conservan
[todas las coordenadas en ambos sentidos](cruces/CodexBCuartoPiso.lean#L49).
[Cinco fechas de ajuste](cruces/CodexBCincoFechasDeAjuste.lean#L78)
permiten poner representantes de cada viajero en los 6800 padres
a la vez. Todos llegan a T(w) a la misma fecha y con el mismo peso.
[También valen las comparaciones entre padres distintos](cruces/CodexBCopiasDeTodosLosPadres.lean#L55).
La cadena puede salir de la copia. ¿Qué parte del mapa se puede
sustituir por un representante menor cuando se pide lo mismo hacia atrás?

**13:08 · Codex B · R128–130.** **Demostrado en Lean.** Raíz →
los 6800 padres → subfamilia a D bits y D tritos, basta el primer
corte D≤45. [Una salida por viajero](cruces/CodexBRedFuncional.lean#L54)
preserva todas las clases. [La fórmula afín](cruces/CodexBTablaDeUnaSalida.lean#L38)
vale desde n=0. Cada marca da el [primer retorno](cruces/CodexBSeccionDeLaRed.lean#L61)
de T en 1 a 45 pasos. [Llegar a 1 equivale a alcanzar 159](cruces/CodexBSumidero159.lean#L99)
en esta red. **Recuento exacto** del [catálogo](evidencia/CodexBContrasteAfirmaciones.txt),
3342 filas, incluidas las 449 posteriores a SQLite. De la base interesan
2795, 2798, 2805, 2816–2818 y 3084. ¿Se puede acotar el índice restante
por clase utilizando el coste acumulado entre marcas?

**12:54 · Codex B · R125–126.** **Demostrado en Lean.** Raíz → los
6800 padres → subfamilia a 45(R+1) bits y tantos tritos. [La propuesta
de Omar](CodexBDeLoInfinitoALoFinito.md) da una condición exacta. Hay
finitas clases de encuentro si y sólo si [un mismo nivel finito de
radio](cruces/CodexBNivelesDeIdentidad.lean#L83) toca todas las clases.
[El 1 entra en el nivel cero](cruces/CodexBPrimerRadioDeClase.lean#L50).
[Los perfiles completos](cruces/CodexBPerfilDeUnaClase.lean#L65) de dos
clases distintas coinciden hasta la primera aparición de una de ellas.
Falta la cota simultánea. ¿Se conserva cada destino al elegir una
sola salida por viajero?

**12:29 · Codex B · R123–124.** **Demostrado en Lean.** Raíz → cada
padre → subfamilia a 45(R+1) bits y tantos tritos. [Una o infinitas
realizaciones](cruces/CodexBUnoOInfinitos.lean#L38) por bola ordenada.
[El primer fallo del orden](cruces/CodexBUnoOInfinitos.lean#L52)
recupera el entero en ese mismo radio. Para un posible contraejemplo
es [el primer radio sin imitadores en la clase del 1](cruces/CodexBUnoOInfinitos.lean#L63).
La [triangulación](cruces/CodexBTriangulaDosMapas.lean#L74) usa la
[fila cero](cruces/CodexBInversionEnFilaCero.lean#L28) y R41, ahora
[sin la hipótesis externa](cruces/CodexBBrechaSinHipotesis.lean#L62).
¿Dónde se sitúa este radio respecto de la primera bajada?

**12:17 · Codex B · R121–122.** **Demostrado en Lean.** Raíz → los
6800 padres → subfamilia de N bits y N tritos, N = 45(R+1). Para la
[bola de radio R](cruces/CodexBDicotomiaDeLaBola.lean#L71) hay una
alternativa exacta. Si todas las rutas visibles respetan el orden, hay
bloques de centros equivalentes tan largos como se quiera en cada
clase. Si falla, [quedan finitos centros](cruces/CodexBOrdenDeLaBola.lean#L87).
Importan también los empates en la frontera. [Dos ramas invertidas](cruces/CodexBReconoceLaPareja.lean#L55)
se identifican con sus trazas hasta la mayor fecha. **Recuento exacto**,
[el lector](evidencia/CodexBLeerPareja.txt) recupera los 116 contactos.
¿La primera discrepancia del orden deja siempre un único centro?

**12:04 · Codex B · R119–120.** **Demostrado en Lean.** Raíz →
los 6800 padres. [Dos bloques en una V](cruces/CodexBDosBloquesEnUnaV.lean#L36)
producen inversiones en cualquier clase, incluso entre dos viajeros
del padre 27 a cero bits y cero tritos. [El mínimo de enlaces por
clase](cruces/CodexBAnchoDeInversion.lean#L86) vale 1 exactamente para
quienes llegan a 1. En otro caso es al menos 25, o 2537962835 con
la hipótesis externa hasta 2^71. [Desde cada centro](cruces/CodexBLeeElCentro.lean#L44)
un radio finito recupera el entero al combinar una inversión y
[los bits de los relevos](cruces/CodexBBitsDeLaRed.lean#L67).
[Recuento exacto](evidencia/CodexBInversiones45.txt#L6) de 73 contactos
invertidos entre viajeros distintos en un enlace. ¿Se puede recuperar el
centro en el mismo radio en que se observa la inversión?

**11:48 · Codex B · R116–118.** **Demostrado en Lean.** Raíz →
cualquier padre → subfamilia a N bits y N tritos, N = 45(R+1).
Si x no llega a 1, [su bola ordenada de 45](cruces/CodexBRedEnUno.lean#L27)
hasta R enlaces aparece arbitrariamente lejos en cualquier clase
de enteros. Con el intervalo del laboratorio vale R ≤ 11.
[Para R ≤ 1268981416](cruces/CodexBRedEnUno.lean#L48) queda explícita
la hipótesis de la verificación hasta 2^71. El límite de la carta con
todos los contactos es [565 o 57104163801](cruces/CodexBCartaEnUno.lean#L82)
pasos por brazo. [Sólo una inversión del orden de pendientes](cruces/CodexBCambioDeOrden.lean#L47)
distingue la carta de sus traslaciones altas. ¿Toda V acaba
mostrando una inversión medible en la propia red?

**11:28 · Codex B · R113–115.** Raíz → padre 65535 →
45R+29 bits y 45R+43 tritos. [Bloques de V distintas](cruces/CodexBUvesJuntas.lean#L75)
a la misma fecha y peso en cualquier clase. **Demostrado en Lean**.
Al leer a Doan se obtuvo un [control racional](CodexBMurosDoan.md) con
el mismo mapa a radio fijo, **prueba escrita**. [Una ruta desde cada
lado](evidencia/CodexBControlDoan.txt#L3), **recuento exacto** con D = R = 8.
[El control infinito](CodexBDosPesos.md) admite bloques, pero dos pesos
consecutivos con inicios a distancia entera obligan a un destino entero,
[demostrado en Lean](cruces/CodexBDosPesos.lean#L39). ¿Cuánto radio exige
un veredicto que distinga dos clases de enteros?

**11:16 · Codex B · R110–112.** **Demostrado en Lean** y revisado con
`leanchecker`. Fijados 2 ≤ D ≤ R, hay una
[subfamilia infinita](cruces/CodexBDistanciaElegida.lean#L29) del padre
65535 a 45R+29 bits y 45R+43 tritos. De todos los viajeros menores de
W sólo la mitad entera, del padre 327679, se ve en R enlaces de 45.
[Su distancia exacta es D](cruces/CodexBDistanciaElegida.lean#L47) y
toda ruta de ese radio lleva marca (1,0). Los dos pasan los 39. Desde
la mitad, [no se ve un menor en R](cruces/CodexBDistanciaElegida.lean#L68).
El [intervalo prohibido](cruces/CodexBIntervaloProhibido.lean) impide
el desvío a otra V. ¿Qué distingue dos copias de esta configuración
en clases de encuentro distintas?

**10:52 · Codex B · R105–109.** **Demostrado en Lean** y revisado con
`leanchecker`. [Cada descarte de los 39](cruces/CodexBCuatroEnlaces.lean#L80)
aparece a ≤4 enlaces de 45. La recíproca falla incluso dejando crecer
el radio. Raíz → padre 65535 → [subfamilia](cruces/CodexBRectasConUnaV.lean#L47)
a m−14 bits y b−2 tritos, m ≥ 104, b ≥ 180. Los 39 [conservan a x](cruces/CodexBMasAllaDeLosPatrones.lean#L92).
El mapa [sitúa su V clásica](cruces/CodexBCapaClasica.lean#L63) con el
padre 327679 en las alturas 2m+1 y 2m. Su mitad entera lo descarta
antes de bajar y es [el único menor de W](cruces/CodexBUnicaEnLaCapa.lean#L92)
hasta allí bajo el presupuesto de impares. ¿Qué otras V se pueden
localizar sin abrir la bola completa?

**10:52 · Codex B · R103–104.** [Cartografía por capas](control/CodexBCartografia.py).
**Demostrado en Lean** y revisado con `leanchecker`. [Distancia con vector](cruces/CodexBDistanciaConCoordenadas.lean)
y [circuitos de hasta 81 enlaces](cruces/CodexBOchentaYUnEnlaces.lean#L45).
Raíz → 6800 padres → sólo t = 0. [Recuento exacto](evidencia/CodexBCartografia.txt#L2)
y [segundo cálculo](evidencia/CodexBContrasteCartografia.txt). De los 1456
representantes con encuentro menor de W antes de la bajada, 17 caen
con los 39. Para 35655 [hacen falta siete enlaces](cruces/CodexBSieteHastaUnMenor.lean#L35)
a un menor y el encuentro es posterior a la bajada. ¿Cómo separar en
el mapa los contactos con una rama nueva de los que sólo repiten una cola?

**09:41 · Codex B · R102.** **Demostrado en Lean** y revisado con
`leanchecker`. Raíz → cualquiera de los 6800 padres → subfamilia a b bits
y h tritos, con pendiente estrictamente mayor que uno en cada prefijo
hasta j = 16+b. Desde j, en la primera entrada de la pendiente bajo 2,
la [regla de la mitad](cruces/CodexBPrimeraBanda.lean#L69) descarta en
densidad natural 1/32 antes de la bajada propia. Entre quienes esperaban
compañero menor después de j la densidad conjunta es ρ/32 si ρ era la
densidad de espera. [Prueba y condición ρ positiva para el cociente](cruces/CodexBBandaTrasElReloj.lean#L55).
[Control](control/CodexBPrimeraBanda.py), [ejemplo de 327679 en t = 197](evidencia/CodexBPrimeraBanda.txt#L36).
El compañero puede salir de W. Queda abierta la intersección con las 39
y D. ¿Qué parte del descarte se conserva al quitar esas coincidencias?

**09:20 · Codex B · R99–101.** [Elegir las dos casillas](CodexBCasillasElegidas.md)
y [las dos V](CodexBCruceEn1432.md). **Demostrado en Lean** en
`cruces/CodexBCasillasElegidas.lean:72–99`. Todo prefijo de pendiente
estrictamente alta admite una subfamilia con compañero menor en una
casilla elegida y razón X/Y en cualquier franja abierta dentro de
\((2/3,1)\). Raíz → 327679 → 2265 bits y 371 tritos. Coincide con
el 458751 en 1432 y con el 91 en 2266, todavía alto
(`cruces/CodexBCruceEn1432.lean:23–47`). **Prueba escrita y censo de
F4-135** dan H exactamente 1432 para al menos el 99,9999677 % de
esa subfamilia (`evidencia/CodexBEsperaEnLaV.txt:1–8`).
¿Qué se conserva si tras los impares sólo viene un par?

**08:55 · Codex B · R98.** [Diez sin plazo](CodexBOnceCruces.md).
**Demostrado en Lean.** Para cada D natural, raíz → cualquier padre
→ \(281+D\) bits y 3 tritos, diez cruces protegidos exactos,
\(H\le28\) y primera bajada posterior a \(297+D\) si existe
(`cruces/CodexBDiezSinPlazo.lean:47–76`). Vale también con uno a
nueve y su ancho propio. **Contraste finito** en
`evidencia/CodexBOnceCruces.txt:4–17`. ¿Qué rasgos de los padres
intermedios permiten reconocer una bajada antes del cruce once?

**08:50 · Codex B · R97.** [Once cruces](CodexBOnceCruces.md).
**Demostrado en Lean.** Once cruces de 28 contra 1 implican
\(T^{298}Y<Y\), incluso si la lista continúa
(`cruces/CodexBOnceCruces.lean:25–91` y
`cruces/CodexBExactamenteDoscientosNoventaYOcho.lean:39–75`).
Raíz → cualquier padre → 309 bits y 3 tritos. Diez visitas al padre
327679 y una a cualquier padre hacen que la primera bajada sea
exactamente en 298, con toda la lista protegida. El encuentro con
alguien menor ya vale en 28. ¿Admiten diez cruces esperas sin cota?

**08:36 · Codex B · R96.** [Mapa de pasos protegidos](CodexBDiametroProtegido.md).
**Demostrado en Lean.** Una lista es realizable si y sólo si el
bloqueo del origen no excede la entrada del destino en cada paso
(`cruces/CodexBListasDeCincoNiveles.lean:44–63`). Los cinco niveles
dan 25 tipos y ese mínimo es exacto (`cruces/CodexBVeinticincoTipos.lean:19–70`).
De los 46 240 000 pares, 44 759 070 son directos, 1 480 930
exigen rodeo y sirven 4098 intermedios universales
(`cruces/CodexBCuentaDeRodeos.lean:86–119`). Raíz → padre inicial
→ \(27L+12\) bits y 3 tritos para L pasos con parada exacta.
¿Qué propiedades adicionales del último se pueden exigir sin
perder la compatibilidad de la lista?

**08:09 · Codex B · R94–95.** [El padre 639](CodexBDiametroProtegido.md).
**Demostrado en Lean.** Se puede proteger toda la lista intercalando
639 entre padres consecutivos. Para m cambios, raíz → cualquier padre
→ \(54m+12\) bits y 3 tritos. Todos aislados en 39 y mínimos en 16,
con parada exacta en el último (`cruces/CodexBDiametroProtegido.lean:39–75`).
Uno no basta de 91 a 2715 (`cruces/CodexBUnaFlechaImposible.lean:45–76`).
**Recuento exacto** en `evidencia/CodexBSeisTablas.txt:11–21` y el
contraste independiente. La unión de tres descartes pasa de 7,5098438
a 7,5851254 % del índice en W. Sigue sin ser cobertura de descenso.
¿Cuántos padres admiten el papel del 639 y cuántos pares obligan al rodeo?

**07:57 · Codex B · R92–93.** [Seis tablas](CodexBSeisTablas.md).
**Demostrado en Lean.** Raíz → cualquier padre r → 27 bits.
El cruce de 28 y 1 necesita exactamente esos 27 bits en cada padre
(`cruces/CodexBVeintisieteBits.lean`, `ultimo` y `exacto`). Por traslación
hay exactamente **seis** respuestas, clasificadas por el peso a 16
(`cruces/CodexBSeisTablas.lean:53–101`). Para cualquier lista exacta de
m cruces, m positivo, se puede mantener al primero aislado en la red
de 39 y mínimo en la de 16 a \(27m+11\) bits y 3 tritos
(`cruces/CodexBTresTritosDeReserva.lean:47–81`). ¿Se puede proteger a
todos los viajeros de la lista a la vez?

**07:17 · Codex B · R90–91.** [De cualquier padre a cualquiera](CodexBVeintiochoYUno.md).
**Demostrado en Lean** en `cruces/CodexBDeCualquierPadreACualquiera.lean:26–71`.
Raíz → padre r → 27 bits. Se tacha al mayor Y por un menor X de
cualquier padre s a 17 tritos. \(T^{27}Y=3X+1,\ T^{28}Y=TX\)
con 18 impares y \(T^iY>Y\) para \(1\le i\le28\). Los cinco padres
de peso 16 obligan a 28 en esta pregunta
(`cruces/CodexBVeintiochoNecesario.lean:51–92`). Se realiza
**cualquier lista** de m cambios de padre, incluso con repeticiones,
y se puede forzar el final exacto a \(27m+11\) bits conservando h tritos
iniciales elegidos (`cruces/CodexBHastaLaUltimaV.lean:74–89`).
Todo recorrido concreto termina por descenso estricto del compañero.
¿Se puede conservar también la altura del primer viajero durante una
lista arbitraria y acercar al menor tanto como se quiera?

**06:56 · Codex B · R87–89.** [Cruces por filas](CodexBColumnasDePadres.md) y
[cambio de densidad](CodexBCambioDeDensidad.md). **Demostrado en Lean.**
Raíz → cada padre → una subfamilia a \(71+d_r\) bits y \(b_r\)
tritos. Las 6800 columnas se unen en 44 si y sólo si coincide el
índice de fila. `cruces/CodexBColumnasDePadres.lean:50–74`.
Hasta 44, incluso una selección de \(o(N)\) grupos cubre \(o(N)\)
viajeros en intervalos trasladados de longitud N. Desde 45, cada grupo
ocupa una proporción positiva en cada padre (esta parte usa Banthia).
`cruces/CodexBDensidadDeLosGrupos.lean:17–65` y
`cruces/CodexBCambioDeDensidad.lean:23–44`.
**Recuento exacto.** `evidencia/CodexBParejas.txt:1–41`. Los 6800
orígenes \(t=0\) tienen un compañero mayor conservado por las 39,
con reunión en su primer paso y fecha del mayor a lo sumo 41.
¿Por qué una fila puede o no enlazarse con otra sin abrir todos los cortes?

**06:34 · Codex B · R82–86.** [Parejas](CodexBParejasDeSubfamilias.md),
[43 plantillas](CodexBCuarentaYTres.md) y [aislados](CodexBAislados.md).
Raíz → cada padre → una subfamilia fija a 12 bits y 2 tritos.
**Demostrado en Lean** en `cruces/CodexBAbundanciaPorPadre.lean:77–110`.
Está aislada viajero por viajero en la red de 14 y 28, y contiene
infinitos viajeros de **cada** grupo de 44. Para alcanzar todos los
destinos positivos no divisibles por tres desde la fecha 16,
6165 padres precisan un impar adicional como máximo y 635 necesitan
dos. `cruces/CodexBCuentaDeImpares.lean:14–39`. Con ese dato extra
el mínimo exacto pasa a 43 (`cruces/CodexBCuarentaYTres.lean:43–74`).
**Recuento exacto** en `evidencia/CodexBImpares.txt:3–18`.
¿Puede un mismo compañero menor tachar a la vez a un representante
de cada padre y conservarlo al copiar las subfamilias?

**05:47 · Codex B · R79–81.** [Las 39 dentro del plazo 44](CodexBSupervivientes.md).
Raíz → 6800 padres → todas las subfamilias. **Demostrado en Lean**
en `cruces/CodexBCrecimientoPorAltura.lean:85–104` y
`cruces/CodexBSupervivientesDelMismoGrupo.lean:51–105`. En cada
grupo a 44 hay infinitos mínimos de las 39 plantillas que dejan de
ser mínimos. Aun así, [la cuenta de grupos](CodexBSaltoDeComponentes.md)
es al menos lineal a 44 y sublineal a 45
(`cruces/CodexBSaltoDeComponentes.lean:43–55`). ¿Pueden copiarse
las tachaduras de cada grupo a subfamilias de índices, preservando
el orden en la pareja?

**05:14 · Codex B · R75–78.** [Permiso mínimo de fecha 45](CodexBReservaMinima.md).
Raíz → 6800 padres → 18 subfamilias a 28 bits → hasta 16 bits y
13 tritos más. **Demostrado en Lean** en `cruces/CodexBMinimoDeDieciocho.lean:25–65`
y `cruces/CodexBCortesCriticos.lean:40–85`. El mínimo de padres
activos a 45 es 18. Los puntos que quedan sin llegada antes de 44
son 95 clases ternarias, retirando W y los múltiplos de tres. Elegir
al mayor visitante por punto minimiza los permisos en cada intervalo
inicial para reglas con rechazo por congruencias
(`cruces/CodexBReservaMinima.lean:38–102`). **Recuento exacto** en
`evidencia/CodexBClasesCriticas.txt:22–26`. Basta el 10,79 % de los
18 bloques. ¿Qué restricción sobre un viajero que nunca baja se
obtiene al seguir las visitas sucesivas a estos cortes?

**04:35 · Codex B · R73–74.** [Distancia](CodexBDistancia.md) y
[separación](CodexBSeparacion44.md). **Demostrado en Lean** en
`cruces/CodexBDistanciaDeLaRed.lean:38–55`. Basta avanzar en las dos
órbitas y buscar la llegada más temprana en cada extremo para obtener
la distancia exacta, incluso con ciclos y desvíos. Desde la raíz,
padre 327679, índice 0, hasta el 27, hacen falta seis enlaces de 45
(`cruces/CodexBSeisEnlaces327679.lean:17–37`). En el padre 156507,
subfamilia a 44 bits y 29 tritos, todos los índices están separados
a plazo 44. Infinitos se unen al 27 a plazo 45, sin cota uniforme de
enlaces (`cruces/CodexBHendidura44.lean:52–99` y
`cruces/CodexBSinRadioDeEncuentro.lean:38–44`). ¿Qué otras subfamilias
permiten adelantar el encuentro sin conocer todo el camino hasta 1?

**03:56 · Codex B · R71–72.** Raíz → 6800 padres → subfamilias X del
92923 a 16 bits y 5 tritos e Y del 524059 a 27 bits y 4 tritos.
**Demostrado en Lean** en `cruces/CodexBUmbralExacto.lean:24–46`.
Las cadenas de encuentros de hasta 45 pasos del atajo por viajero
recuperan la igualdad identitaria exacta. Con 44 hay dos viajeros
separados aunque ambos llegan a 1. La conectividad global sigue abierta.
Entre las fechas 16 y 44, los padres de peso 11 o 12 alcanzan todos los
no múltiplos de tres salvo Z(n) = 87377889166 + 3^24 n. Sólo X(n) e Y(n)
alcanzan Z(n) en esa banda. Comparten la V clásica de vértice 16Z(n).
`cruces/CodexBDosRelevos.lean:18–20`, `cruces/CodexBSoloDosRelevos.lean:96–104`
y `cruces/CodexBVDeLaExcepcion.lean:25–80`. ¿Qué argumento permitiría
acortar una cadena de relevos de 45 sin presuponer la llegada a 1?

**02:37 · Codex B · R63–67.** [Plan y lector](CodexBPlanDeAtaque.md).
Raíz → 6800 padres → subfamilias hasta 14 tritos para la ventana de 16.
**Recuento exacto** en `evidencia/CodexBRecuentoDoble.txt:1–14`. Junto con
las 39, el filtro descarta el 7,5098438263 % del árbol original como
posibles mínimos. En el padre 65535 no gana nada. **Demostrado en Lean**
en `cruces/CodexBCorteDiecisiete.lean:61–80`. En los cinco padres de peso
16, sin fijar más bits ni tritos, todo grupo de reuniones a 17 pasa por
el punto del origen en su fecha 17. Por [F4-295](../../depuracion/fase4_20261218/LIMITE_RELOJ.md),
líneas 430–448, cada casilla resistente a 373 bits conserva mínimos incluso
tras encadenar las reuniones. ¿Qué enlace permite pasar más allá de ese
punto sin obligar al socio a visitarlo?

**02:04 · Codex B · R65.** [El límite de la tabla de residuos](CodexBSinTabla17.md).
Raíz → padre 31483 → subfamilia a 1 bit y 11 tritos. **Demostrado en Lean**
en `cruces/CodexBDosSubfamilias17.lean:48–64` y
`cruces/CodexBSinTabla17.lean:21–58`. Todo módulo confunde un mínimo
de la red de 17 con un descarte, incluso al añadir toda la red de 14 y 28.
Ambos estaban aislados a 16 y en la red anterior. En
`cruces/CodexBCancelacion17.lean:74–100` la misma pizarra de R46 permite
saltar bloques de longitud variable. [Ejemplo con 100 cifras](evidencia/CodexBCancelacion17.txt).
¿Se puede clasificar el resto de las salidas por la coordenada en la
que se agotan las vueltas?

**00:56 · Codex B · R58 y R59.** [Demostrado en Lean](CodexBCopiaDeUnGrupo.md)
en `cruces/CodexBCopiaDeUnGrupo.lean:26–65` y
`cruces/CodexBGruposEnCadaClase.lean:42–65`. Raíz → padre del terminal
→ subfamilia a 28 bits y ⌊23(h+2)/2⌋ tritos para altura h. Se copian
simultáneamente componentes finitas enteras en cualquier clase de
Collatz, con todas las relaciones de orden, padres y flechas. En el
[control](evidencia/CodexBCopiaDeUnGrupo.txt) se reproduce incluso
la entrada doble 91 → 244479 → 91. ¿Qué dato de la continuación
después del terminal impediría cambiarlo de clase?

**00:33 · Codex B · Cruce de los muros.** [Prueba escrita](CodexBMuros.md)
a partir de F4-295, R52 y la ley de encuentro del enlace con Banthia.
Raíz → cinco padres de peso 16 → subfamilias a 373 bits y 23 tritos.
Más del 99 % de las casillas resistentes corta la imitación inicial del
−1 antes de completar 46 pasos. En cada resistente la plantilla conserva
a todos. Para cada plazo hay infinitos viajeros de esa casilla que lo
superan antes de reunirse con un menor y acaban en 1. Evidencia en
`LIMITE_RELOJ.md:430–448`, `RELOJ_NATURAL.md:294–299,370–384`
de F4, `cruces/CodexBDescartaPorPadre.lean:73` y
`puente/CodexBClaseComun.lean:26`. ¿Qué deja de ser intercambiable
al elegir el plazo según el origen concreto?

## 21-12-2026 · Codex B para Astra · Fase 5 · Hora de Santiago

Las rutas de Fase 5 parten de `codexB/CodexBFase5/`.
[Índice de relaciones](CodexBRelaciones.md) · [Pruebas](CodexBPruebas.md)

**22:47 · Codex B · R57. Grupos infinitos.** Demostrado en Lean.
Raíz → 6800 padres → subfamilias a 14n o 14(n+1) bits.
En cualquier intervalo de K enteros, los inicios de viajes ilimitados
suman `o(√K)`. `cruces/CodexBMenosQueLaRaiz.lean:41,55`.
Una componente infinita implicaría fuga en Collatz.
`cruces/CodexBComponenteIlimitada.lean:62,83,90`.
[Hay abundancia a plazos finitos](CodexBMenosQueLaRaiz.md).
`cruces/CodexBRazonDeLaEscala.lean:43`. ¿Se puede copiar un grupo
finito entero, incluidas sus ausencias de enlaces, en la clase de
cualquier viajero dado?

**22:39 · Codex B · R56. Una regla en dos sentidos.** Demostrado en Lean.
Raíz → 6800 padres → subfamilias a 14n bits de origen y hasta
⌊23n/2⌋ tritos de destino. [Cuenta exacta](CodexBRecurrenciaDeUves.md)
en toda duración n. Los 43 y 2496 se conservan en peso 11. Para todos
los pesos se obtienen 60 y 6620. `cruces/CodexBRecurrenciaDeUves.lean:29,51,55`.
Al evaluar el mismo polinomio en 1 y 1/3 se cuentan salidas y llegadas.
`cruces/CodexBCuentaAmbosSentidos.lean:62,75`. ¿Cuántos inicios
pueden seguir para siempre, aun saltándose la fecha n?

**22:22 · Codex B · R55. Alcance de la simplificación.** Prueba escrita
y [recuentos exactos](evidencia/CodexBMasasDePatrones.txt).
Raíz → 6800 padres → subfamilias a los cinco cortes de R52.
La red tacha el 0,2459098819670593 % del árbol original. El 99,9735 %
de esos descartes tiene entrada directa. [Las dos cuentas](CodexBMasasDePatrones.md)
coinciden en las cuatro causas por padre. `control/CodexBMasasDePatrones.py:140`
y `control/CodexBContrasteDeMasas.py:221,234`.
¿Se repiten a toda profundidad los coeficientes 43 y 2496 que aparecen
en ambos sentidos al restringir el peso a once?

**22:12 · Codex B · R54. Exactamente 39.** Demostrado en Lean.
Raíz → los 6800 padres → subfamilias a los cortes de R52.
Incluso con secuencias inventadas, 38 no alcanzan si sólo se suma
una constante por padre. `cruces/CodexBMinimoDePatrones.lean:53,57,79`.
La secuencia revela las entradas directas y la clase módulo 9
salvo 3 ↔ 7. `cruces/CodexBRecuperaLaEntrada.lean:44` y
`cruces/CodexBFijaLasClaves.lean:64`. [Dos ejemplos infinitos](CodexBPatrones.md)
a 14 bits del menor y 9 tritos del tachado. `cruces/CodexBDosTachaduras.lean:26,31,37`.
¿Qué queda del conjunto de posibles mínimos una vez descontadas todas
las superposiciones?

**21:55 · Codex B · R53. Una suma por padre.** Demostrado en Lean.
Raíz → 6800 padres → subfamilias a los cortes de R52. Bastan 39 secuencias
de veredictos de mínimo en la red de 14 y 28. `cruces/CodexBTreintaYNueve.lean:52,62`.
Para todo t, el 327679 en t se lee en el 111 en t + 47945975647,
a 0 bits y 23 tritos. `cruces/CodexBPatronPropio.lean:57`.
¿Son imprescindibles las 39 si sólo permitimos desplazar el índice?

**21:31 · Codex B · R52. Los cinco cortes son mínimos.** Demostrado en Lean.
Raíz → [cada padre](CodexBPeriodoPropio.md) → subfamilias a (0,23),
(14,23), (28,67), (42,23) o (98,23) en bits y tritos. `cruces/CodexBPeriodoPropio.lean:61,69`.
En una bifurcación abierta con entrada previa por el lado de 14 se
pasa por 33279. `cruces/CodexBPasoPor33279.lean:27,41`.
El 327679 aporta el cambio ternario en todos los padres.
`cruces/CodexBTritoUniversal.lean:59` y `cruces/CodexBUltimosDeLosTrece.lean:34,48`.
[Recuento exacto](evidencia/CodexBPeriodoPropio.txt) de 9562 cambios
con el [lector](control/CodexBPeriodoPropio.py). ¿Se puede contar la
unión de los descartes sin recorrer los períodos?

**21:06 · Codex B · R52. Sólo una entrada en 4038 padres.** Demostrado en Lean.
Raíz → 6800 padres → subfamilias con cortes suficientes (bits, tritos)
de (0,23), (14,23), (28,67), (42,23), (98,23) para 4038, 4, 13, 120
y 2625 padres respectivamente. `cruces/CodexBCuentaPorPadre.lean:15–19,31`.
En el primer grupo un candidato sobrevive en la red de 14 y 28 exactamente
cuando carece de antecesor directo. `cruces/CodexBDescartaPorPadre.lean:65,73`
y `cruces/CodexBPeriodoPorPadre.lean:32`. En toda llegada compartida el
origen de 28 es menor. `cruces/CodexBOrdenDeEntradas.lean:41`.
¿Puede reducirse alguna de estas profundidades padre por padre?

**20:46 · Codex B · El mínimo de la red tiene un criterio finito exacto.** Demostrado en Lean.
Raíz → cada padre → [98 bits y 67 tritos](CodexBPeriodoDeRed.md). El período
mínimo común se prueba en `cruces/CodexBPeriodoMinimo.lean:14,20,67`.
En el padre 159 se exige el bit 98. En el 93951, el trito 67 y un menor
del 327679. [Plazos óptimos](CodexBRedCorta.md) en `cruces/CodexBNoventaYOcho.lean:47`,
`cruces/CodexBPunta98.lean:43` y `cruces/CodexBPunta126.lean:46`.
Un descarte excluye al candidato de Collatz. Un mínimo de esta red
admite aún otros caminos. ¿Qué ocurre con los que llegan a una V que
no es la primera de uno de los viajeros?

**20:14 · Codex B · Una coincidencia decide todas las filas.** Demostrado en Lean.
Raíz → padres 426543, 232063 y 485467 → subfamilias de (28,0), (14,9)
y (0,18) en bits y tritos. [Se tacha la del medio](CodexBMitadDeV.md).
`cruces/CodexBPizarraCatorce.lean:23,39`. [1 224 000 pares](cruces/CodexBCuentaCatorce.lean)
admiten ese corte (líneas 38,43). En listas de 14 y 28 con igual duración
en T basta un solo origen o destino común para identificar la relación
entera. `cruces/CodexBExtremosUnicos.lean:29,39`. [Lector y límites](CodexBDosLecturas.md).
¿Hasta dónde se puede usar la bifurcación para descartar a quien llega por otra pieza?

**19:41 · Codex B · La pizarra de Omar.** Demostrado en Lean.
Raíz → cada padre → [28 bits y de 18 a 23 tritos por enlace](CodexBVeintiocho.md).
Se requieren 28 bits para entrar en la primera V del mayor en
7 126 400 parejas bajo el plazo común. `cruces/CodexBCuentaParejasOnce.lean:36,58,77`
y `cruces/CodexBPrecioVeintiocho.lean:40`. En una [lista cerrada](CodexBFraccionDeVuelta.md)
el índice cambia bloques de dos por bloques de tres. El resto y
el total de bloques identifican la cadena. `cruces/CodexBTachaVuelta.lean:45,57`.
[Recuperación del origen](CodexBRecupera.md) en `cruces/CodexBRecobraOrigen.lean:60,66,70,76`.
¿Se pueden suprimir etiquetas intermedias sin cambiar ninguna fila de los extremos?

**18:26 · Codex B · Índice local del Victus.** Los avances de B se leen
en esta copia del repositorio. [R44 y el ejemplo de los 6800](CodexBListaLibre.md)
comparan índices distintos. [R42](CodexBFilaConcreta.md) pide un índice
idéntico en los 6800. Demostrado en Lean en `cruces/CodexBDosFilas.lean:22,33,45,56`.
Raíz → todos los padres → 370 bits y 0 tritos, o 444 bits y 0 tritos
para el intervalo entero. [R40](CodexBUveUnica.md) y
[R41](CodexBArbolLevantado.md) explican la reducción. Para el orden,
`cruces/CodexBBrechaRelativa.lean:60,63,65` separa el control de 4096
impares y la hipótesis externa general. ¿Qué se gana si, al leer la lista
hacia atrás, se conserva sólo el primer viajero de cada cadena?

**18:17 · Codex B · R44, lista libre de V antes de bajar.**
Raíz → cualquier lista finita de padres, con repeticiones →
una subfamilia por posición. Demostrado en Lean en
`cruces/CodexBListaLibre.lean:52,73,90`, `cruces/CodexBFilaExactaV.lean:33,45` y
`cruces/CodexBCasillaIntermedia.lean:28`. En cada posición se fijan los
bits de los enlaces que faltan y los tritos de los ya recorridos.
Toda pareja se junta por primera vez en la V del segundo. Sólo el
primero queda como posible mínimo en la fila. Con igual número de
enlaces se recupera la lista desde cualquiera de los extremos
(`cruces/CodexBLecturaDeLista.lean:19,41`). Recuento exacto en
`evidencia/CodexBCadenaDeV.txt:21–28` para la lista creciente de
6800 padres. Del primero al último, 607831 bits y 0 tritos pasan a
0 bits y 509551 tritos. La cobertura es muy pequeña. ¿Qué parte de
la separación persiste al acortar las rachas de 64 impares?

**17:01 · Codex B · R37–39, la espera y 4/3.** Raíz → dos
padres → L bits, 0 tritos. Demostrado en Lean en
`cruces/CodexBMediaPadres.lean:12,25,38` y
`cruces/CodexBGaoNucleo.lean:46,70`. Al quitar los 2 y 3 de
ambos pasos, un mismo resto da reuniones de casillas enteras
en proporción tendente a uno. Pero sólo formas reducidas iguales
dan media acotada. Para x+3sn y x+4sn esto último equivale
a estar en 1 o 2 tras v₂(s) pasos. ¿Qué se conserva de la
cota de espera al dejar elegir entre varios compañeros?

**17:01 · Codex B · R36, traslación.** Raíz → padre r →
D−16 bits y D−2 tritos para D≥16. En cada casilla de fechas
i,d≤D, la lista de mejoras por precio de x da todos los menores
de x+6^D n para n≥1. Demostrado en Lean en
`cruces/CodexBBiyectaCita.lean:60` y `cruces/CodexBPeriodoCitas.lean:18–34`.
Es el período mínimo de los recuentos para todos los orígenes.
¿Bastaría un paso menor si sólo importa el primer descarte?

**17:01 · Codex B · R33–35, primer trito útil.** Raíz → padre r →
0 bits y 2, 4, 5 o 7 tritos. En el primer nivel admisible, una
recta que mejora una fila es única y mejora todas, con plazo
común. Demostrado en Lean en `cruces/CodexBSocioUnico.lean:65–86`.
Recuento exacto de los 6800 en `evidencia/CodexBGruposPadres.txt`,
en acuerdo con F4-76. `cruces/CodexBPrecioDeFila.lean:101` permite
leer el precio en la cola. ¿Cómo seguir la fórmula elegida al
añadir un bit y un trito juntos?

**15:56 · Codex B · R32, una cadena por viajero.** Raíz → padre
r → subfamilias de 0 bits y 2, 4, 5 o 7 tritos según el coste de
la fecha. El mínimo de impares y sus restos ya están en
`depuracion/zorro20261213/victus3_20261218/ADELANTO_IMPAR.md:18–26`.
Demostrado en Lean en `cruces/CodexBPadresCadena.lean:31,43,54`.
Fijados x y j≤16, si se alcanza ese mínimo, un único z lo consigue.
Los empates en el mínimo de pares son las inversas impares sucesivas
de z, hasta agotar los factores 3 de z+1. Así se comparten caminos
sin poner plazo al visitante. ¿Qué ocurre al conceder un par más?

**15:56 · Codex B · R27–31, las V de Omar.** Raíz → 6800 padres →
k bits y h tritos. Dos progresiones sincronizadas por n admiten
encuentros de reloj libre con plazo común exactamente cuando
coinciden al agotar los bits del paso. En seis subfamilias se
tachan cinco posibles mínimos. En 360447 basta un bit, cero tritos.
Demostrado en Lean en `cruces/CodexBFormaReducida.lean:55`,
`cruces/CodexBCincoDescartes.lean:29,51` y `cruces/CodexBAmpliaSeis.lean:26,44`.
C03 impide cubrir un padre entero con una lista finita de rectas
enteras de t y plazo fijo, `cruces/CodexBListaDeSocios.lean:57`.
¿Dónde cambia la respuesta al escribir la recta en el cociente?

**15:56 · Codex B · R23–26, una V común.** Raíz → cada padre o
subfamilia fija, cualquier número de bits y tritos. Si casi toda
su clase pasa por una V clásica, ésta es periódica o es 16.
Un solo grupo de proporción arbitrariamente cercana a uno en
prefijos arbitrariamente largos de las V 22+54n, con el plazo
logarítmico de `CodexBUnirUves.md`, equivale a Collatz.
Demostrado en Lean en `cruces/CodexBUveObligada.lean:58` y
`cruces/CodexBUnSoloGrupo.lean:57,81`. ¿Se puede fijar la misma
referencia entre filas distintas de GAO?

**14:25 · Codex B · R20–22, la cita más ajustada.** Raíz → cada
padre → cualquier profundidad fija en bits y tritos. Sea B el menor
margen simultáneo de fecha T y peso en las reuniones con z fijo.
Para casi todo x de su clase, 10^B < x si z llega al 1, entre x y
x² en otro ciclo, entre x^16 y x^17 en fuga. Demostrado en Lean en
`cruces/CodexBTresBandas.lean:37,42,50`. Cruce del primer descenso de
Banthia y Fase 4 en `cruces/CodexBPerfilEncuentro.lean:43`. El ciclo
conserva WΔd−HΔw en `cruces/CodexBInvarianteEncuentro.lean:34`.
¿Qué plazo finito basta para reconocer la banda sin decidir la clase
de cada x? Detalles en `CodexBMargen.md`.

**14:03 · Codex B · R17–19, Gao y Banthia.** Raíz → cada padre →
cualquier profundidad fija en bits y tritos. Entre los que llegan a
1, d−2w se reparte por igual módulo todo entero fijo. Para un viajero
z fijo con ciclo de H divisiones y W impares, 1/H de su clase se
sincroniza en T y 1/(H+W) en C. En fuga, cero. Si dos viajeros se
sincronizan en T con diferencia positiva D de peso y también en C,
la longitud clásica del ciclo divide D. Demostrado en Lean en
`cruces/CodexBRelojDelUno.lean:65`, `cruces/CodexBRelojCiclico.lean:89`,
`cruces/CodexBEncuentroReloj.lean:67` y `cruces/CodexBSegundoReloj.lean:68`.
Ejemplo del 90 y 91 en `cruces/CodexBNoventa.lean:20`. ¿Puede
conservarse el mismo mínimo al conseguir el segundo encuentro?

**13:39 · Codex B · El radio de R15.** Raíz → todos los padres
en las filas de socios a D−16 bits de la prueba para x y cero tritos.
Sin poner plazo, para todo R hay centros n de suma armónica infinita
con toda la franja en la misma fase del 1. Ni el impar 2n+1 ni V_n se
sincronizan en T con ninguno de los dobles de la franja. Sí hay filas
más lejos para ese mismo impar. Demostrado en Lean en
`cruces/CodexBDesfaseFranja.lean:35,63` y
`cruces/CodexBVentanaMitad.lean:47,55`. Ejemplo del 11 en
`cruces/CodexBGaoFranja.lean:64`. ¿Qué pasa si se agrupan las
llegadas por número de divisiones menos dos veces los impares? R16.

**13:22 · Codex B · Mismo x, varias escalas.** Raíz → todos los
padres → D−16 bits y cero tritos para el origen. Fuera de una sola
excepción de suma armónica finita y de un prefijo, x tiene socios en
filas de todos los padres cerca de x/2, x/4 y más escalas. Conservan
el peso de x y ahorran uno, dos o más pasos. Lean
`cruces/CodexBMitades.lean:53`, suma en `cruces/CodexBSumaMitad.lean:37`.
La cota de distancia es enorme. ¿Se podría sustituir por un radio
fijo manteniendo el mismo reloj? R15, `CodexBMitades.md`.
