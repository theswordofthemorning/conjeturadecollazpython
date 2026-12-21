# Codex B · Índice interno de las 365 tandas de fase 4

Corte en F4-365. Las categorías se reproducen de la planilla original. El rótulo «demostrado» incluye pruebas escritas y no implica por sí solo una verificación en Lean. Las rutas son relativas a `depuracion/fase4_20261218/`.

## F4-365 · medido 

 ¿Cuál es el primer K de aumento común en los mínimos que tienen en cuenta las visitas? 

 En los 446 de F4-362 el primer K de aumento simultáneo desde 373 para cada uno de los tres mínimos de cierre finito, espera no acotada y cola de orden máximo es 526 si b está entre cero y cuatro y 520 si b está entre cinco y catorce. Los extremos son 98047 y 3943. 

 `RECIBO_16.md`, `control/plazosPendientes.py`, `control/comprobarPlazosPendientes.sh`, `evidencia/recibo16/plazos.csv`, `evidencia/recibo16/reservas.csv`, `FECHA_DOBLE.md`, `lean/PlazosPendientes.lean` 

## F4-364 · demostrado 

 ¿Pueden los socios del mismo origen adelantar el extremo del plazo con signo? 

 Para todo q natural los inicios 1776647942143 más 2 elevado a 526 por q se reúnen en fecha 526 con 1440862894823 más 2 elevado a nueve por 3 elevado a 326 por q en fecha nueve. En 5507163782911 más 3 elevado a siete por q ya hay visita en fecha cero. 

 `RECIBO_16.md`, `lean/PlazosPendientes.lean`, `evidencia/recibo16/axiomas.txt`, `control/formalPlazosPendientes.py`, `control/comprobarPlazosPendientes.sh` 

## F4-363 · medido 

 ¿Qué plazos de signo siguen activos en el bloque de los 446? 

 En los 446 de F4-362 el primer aumento común del mínimo de la criba con signo desde 373 es en K igual a 528, en 143359. En las 6690 entradas los tres mínimos de F4-275 y F4-302 coinciden en 373, con 495 pares distintos de padre y parámetro. 

 `RECIBO_16.md`, `evidencia/recibo16/pendientes.csv`, `evidencia/minimos373.csv`, `evidencia/siguientes/plazos.csv`, `evidencia/siguientes/primeros.csv`, `evidencia/dobles/primeroH.csv`, `control/plazosPendientes.py` 

## F4-362 · medido 

 ¿Cuántos padres sobrepasan la meta con el saldo de dieciséis tritos internos? 

 Con las cotas de Codex B el peor supera 99,999952893626 % en 373 bits y 99,999955747328 % con 14 tritos. Pasan 6340 y 6354 padres. A catorce son doce más que en F4-218 y la media equiponderada de B supera 99,999996228052 %. 

 `RECIBO_16.md`, `evidencia/recibo16/balance.csv`, `evidencia/recibo16/cruces.csv`, `evidencia/recibo16/pendientes.csv`, `evidencia/recibo16/fuentesB.sha256`, `control/recibirDieciseis.py`, `control/comprobarRecibo16.sh` 

## F4-361 · demostrado 

 ¿Qué reloj individual se recupera de la densidad al afinar bits y tritos? 

 Para cada x positivo y j no negativo la densidad relativa de H mayor que j en x más 2 elevado a k por 3 elevado a u por los naturales tiende al indicador de primer precio posterior a j cuando u crece, uniformemente para k al menos j. Al crecer ambas precisiones la ley se concentra en el primer reloj de precio de x, incluido infinito. 

 `PRIMER_PRECIO.md`, `CIMAS_PRECIO.md`, `RELOJ_NATURAL.md`, `lean/CimaCiclo.lean`, `lean/CentroCima.lean`, `lean/ColaInversa.lean` 

## F4-360 · demostrado 

 ¿Cuántos inicios pueden discrepar en algún instante al usar los dos órdenes? 

 Hasta U los inicios donde el primer reloj físico difiere del primer reloj de precio son O de U elevado a beta sobre raíz de 1 más log U. Sus potencias de exponente menos gamma son sumables para todo gamma mayor que beta, donde beta es la entropía binaria de log₃ 2. 

 `PRIMER_PRECIO.md`, `RELOJ_NATURAL.md`, `lean/RelojPrecio.lean`, `lean/UltimosAltos.lean` 

## F4-359 · demostrado 

 ¿Cómo comparar el orden físico y el de precio con los dos relojes libres? 

 Si ningún origen entre 1 y 2788009000 conserva altura hasta 448, para todo x de 214322 a 2788009000 y toda fecha j la ausencia de visita de un menor equivale a la ausencia de mejora por precio e implica j menor que 448. 

 `PRIMER_PRECIO.md`, `lean/BrechaDoble.lean`, `lean/RelojPrecio.lean`, `lean/BordePrecio.lean`, `control/formalPrimerPrecio.py`, `evidencia/primerPrecio/axiomas.txt`, `PRIMER_GLOBAL.md` 

## F4-358 · medido 

 ¿Qué primera llegada se ve al comparar orden y precio en el mismo entero? 

 En 2 a 600000 coinciden el primer reloj de visita de un menor y el de derrota por precio. También coinciden en la primera cita el menor visitante y el ganador por precio. La máxima espera es 167 y el máximo reloj del dueño es 166. 

 `PRIMER_PRECIO.md`, `control/duenoSitio.py`, `control/ganadorPrecio.py`, `control/balanceDuenos.py`, `evidencia/primerPrecio/recuento.txt`, `control/comprobarPrimerPrecio.sh` 

## F4-357 · demostrado 

 ¿Qué obligaría a observar un mínimo verdadero situado en una casilla? 

 Si una casilla de los padres contiene un mínimo real mayor que 1, en infinitas escalas s hay al menos 2 elevado a s menos O de t al cuadrado parejas de intervalos de longitud 2^t con una clase interna en cada uno, mínimos de dentro y fuera, H idéntico posición a posición y los mismos plazos mínimos del visitante hasta la fecha 64t. Se puede tomar t igual al techo de log₂(s+2). 

 `INTERVALOS_GEMELOS.md`, `CLASE_Y_RELOJ.md`, `PUENTE_ESCALA.md`, `lean/PrimerCorte.lean` 

## F4-356 · demostrado 

 ¿Cómo controlar el error de los plazos justo en los dos intervalos elegidos? 

 En las escalas de F4-356 para casi todo parámetro real desde cierto punto toda lista con marcas distintas produce en el primer cambio de estado dos bloques con marcas distintas y las dos listas de relojes correctas. Se permite una lista prefijada de 2 elevado a O de t al cuadrado comienzos. 

 `INTERVALOS_GEMELOS.md`, `lean/PrimerCorte.lean`, `lean/TritosCorte.lean`, `RELOJ_NATURAL.md` 

## F4-355 · demostrado 

 ¿Qué lista de relojes se puede prescribir a un intervalo que se reúne internamente? 

 Hay progresiones de comienzos de bloques de longitud 2^t, de paso 2 elevado a O de t al cuadrado, con fusión interna a plazo O de t al cuadrado. Admiten una lista común prevista de H hasta 64t con suma de probabilidades de error a lo sumo 2 elevado a menos 6t. Hasta t menos techo de raíz de t se reproducen las colas de espera de las progresiones de orden máximo elegidas. 

 `INTERVALOS_GEMELOS.md`, `RELOJ_NATURAL.md`, `CLASE_Y_RELOJ.md`, `../zorro20261213/cruce20261218/LISTAS.md` 

## F4-354 · demostrado 

 ¿Se puede elegir un vecino tras observar los estados y aun recorrer uniformemente los tritos? 

 En una lista con dos estados como máximo, el primer cambio de estado separa marcas si éstas no son constantes y respetan la igualdad de estado. Para inicios en progresión a fecha k el índice elegido se conserva al avanzar el índice inicial en 2^k. Cada extremo recorre entonces exactamente una vez cada resto módulo 3^v por vuelta. 

 `INTERVALOS_GEMELOS.md`, `lean/PrimerCorte.lean`, `lean/TritosCorte.lean`, `control/formalGemelos.py`, `evidencia/gemelos/axiomas.txt` 

## F4-353 · medido 

 ¿Se conserva toda una lista de relojes al cambiar la primera entrada bajo un umbral? 

 En seis pares de intervalos de cinco a ocho posiciones coinciden las listas de H con visitante libre, se reúnen las posiciones dentro de cada intervalo y cambian las primeras entradas en [1,100]. Los 84 orígenes llegan a 1. 

 `INTERVALOS_GEMELOS.md`, `control/intervalosGemelos.py`, `evidencia/gemelos/controles.csv` 

## F4-352 · demostrado 

 ¿En qué progresiones se detectaría un mínimo situado en una casilla fija? 

 En cada progresión fija y cada partición finita de los mínimos, las aristas no orientadas entre grupos distintos observados en dos términos consecutivos con suma de recíprocos infinita conectan todos los grupos ocupados. Para dos grupos las dos orientaciones tienen serie infinita. 

 `PUENTE_ESCALA.md`, `CLASE_Y_RELOJ.md`, `lean/DosProgresiones.lean` 

## F4-351 · demostrado 

 ¿Cuánto cuesta forzar la reunión de dos progresiones al cambiar de escala? 

 Para módulo M=2^j a con a impar, p el techo del logaritmo binario de a, l=10j+2p+14 y S=2^l a, dos clases cualesquiera tienen representantes positivos X hasta S e Y hasta 2S que dan igualdad de sitio y peso en l y l+1 desde X+Sq e Y+2Sq para todo q natural. 

 `PUENTE_ESCALA.md`, `lean/PuenteEscala.lean`, `lean/DosProgresiones.lean`, `control/formalPuente.py`, `evidencia/puenteEscala/axiomas.txt` 

## F4-350 · medido 

 ¿Cómo enlazar al doblar el tamaño siete casillas que contienen mínimos de la criba? 

 Para los 49 pares ordenados en el paso 2^389 por 3^16 se hallaron visitas del primer miembro al segundo con una fecha de diferencia. Reducidas las rutas, 14 caen en casillas ya cerradas y 35 dan subfamilias disjuntas de cinco celdas abiertas, con fechas del origen entre 449 y 949. 

 `PUENTE_ESCALA.md`, `control/puenteEscala.py`, `control/contrastarPuente.py`, `evidencia/puenteEscala/familias.csv`, `evidencia/puenteEscala/reducidas.csv`, `evidencia/siguientes/primeros.csv` 

## F4-349 · demostrado 

 ¿Qué clases se observan al ir tomando las cifras altas de un solo real? 

 Para casi todo u en [1,2), los pisos de 2^s u visitan infinitas veces cada clase real y cada pareja de clase y reloj de masa positiva en cada progresión fija. En toda agrupación finita el grafo dirigido por cambios de x a 3x+2 de serie armónica infinita es fuertemente conexo sobre los grupos ocupados. Todo subárbol diádico de la profundidad creciente de F4-349 queda finalmente en dos clases como máximo. 

 `CLASE_Y_RELOJ.md`, `../zorro20261213/cruce20261218/LISTAS.md`, `../zorro20261213/Reinicios.lean` 

## F4-348 · demostrado 

 ¿Sigue valiendo el producto al cambiar las esperas condicionadas en cada octava? 

 En una octava de escala X la ley del mínimo condicionada por un filtro periódico y una función de respuestas H mayor que un plazo tiende a la ley común en variación total si son o de log X el mayor plazo y los logaritmos del período, el número de pruebas más uno y la densidad inversa. 

 `CLASE_Y_RELOJ.md`, `RELOJ_NATURAL.md`, `ATOMOS.md`, `../zorro20261213/cruce20261218/PROGRESIONES.md` 

## F4-347 · demostrado 

 ¿En qué cambia la ley del mínimo si se conoce el primer reloj con visitante libre? 

 En cada progresión fija la ley natural conjunta del mínimo de clase y de H es el producto de sus marginales. Vale también para un vector finito de relojes en formas afines positivas, sin pedir independencia entre esos relojes. 

 `CLASE_Y_RELOJ.md`, `RELOJ_NATURAL.md`, `../zorro20261213/cruce20261218/LEY.md` 

## F4-346 · demostrado 

 ¿Hasta dónde se mantienen los relojes si hay infinitos intercambios? 

 Para una lista numerable de progresiones de cola máxima se pueden crear mínimos distintos en cada una, con razón de imágenes tendiendo a uno y coincidencia final en cada módulo. Los orígenes con H alterado hasta X son O de X elevado a beta por logaritmo de dos más log X dividido por la raíz de uno más log X. 

 `CAMBIO_FLECHAS.md`, `REGRESOS.md`, `lean/RelojLocal.lean` 

## F4-345 · demostrado 

 ¿Distinguen todas las leyes de H en progresiones qué casillas tienen mínimos? 

 Para una lista finita de progresiones de cola máxima se puede crear simultáneamente un mínimo de periodo arbitrariamente grande en cada una permutando imágenes de impares. Se conservan las órbitas de un tramo inicial prescrito, todas las congruencias de salida para un módulo fijo, un error relativo arbitrariamente pequeño y todos los plazos de encuentro salvo en finitos orígenes. 

 `CAMBIO_FLECHAS.md`, `lean/CerrarVisita.lean`, `LIMITE_RELOJ.md`, `../zorro20261213/cruce20261218/TRONCO.md` 

## F4-344 · demostrado 

 ¿Qué frecuencia de bloques se observa realmente al condicionar por una espera grande? 

 En toda progresión de cola de espera de orden máximo, para H mayor que n las frecuencias de cada bloque fijo en las primeras n paridades se concentran en las probabilidades de bits independientes de parámetro logaritmo de 2 en base 3. Para desviación fija el error en densidad condicionada es exponencialmente pequeño, incluso en todas las subventanas de longitud proporcional. 

 `CAMBIO_FLECHAS.md`, `RELOJ_NATURAL.md`, `LIMITE_RELOJ.md` 

## F4-343 · demostrado 

 ¿Qué ocurre para todo par de plazos al cambiar flechas cuyos destinos quedan por debajo del origen? 

 Dos funciones de positivos que sólo difieren donde ambas imágenes son menores que x dan en x los mismos sucesos de visita con dos plazos y la misma primera fecha con visitante libre. Una transposición que cierra un prefijo evitado por todos los menores crea un mínimo sin afectar las órbitas de esos menores bajo las condiciones de F4-343. 

 `CAMBIO_FLECHAS.md`, `lean/RelojLocal.lean`, `lean/CerrarVisita.lean`, `lean/PilotoCambio.lean`, `control/formalCambio.py`, `evidencia/cambio/axiomas.txt` 

## F4-342 · medido 

 ¿Qué plazos cambian al permutar dos imágenes de impares? 

 En cinco intercambios se modifican 8, 1, 3, 1 y 2 fechas de encuentro entre los primeros 1024 orígenes. Se cotejaron 371712 consultas de dos plazos por mapa. Los intercambios elegidos para 27 y 1200991791 dan periodos 27 y 84. 

 `CAMBIO_FLECHAS.md`, `control/pilotoCambio.py`, `evidencia/cambio/cambios.csv`, `evidencia/cambio/ejemplos.csv`, `evidencia/primerGlobal/citas.csv` 

## F4-341 · demostrado 

 ¿Se ahorra una potencia en cualquier intervalo de fechas con independencia de su comienzo? 

 En X fechas consecutivas desde J≥16 la media del mayor de m_H(J) y m_todos(J) dividido por 2^J es O(X^(−1/64)). En X cortes consecutivos desde K≥0 la media del máximo entre los 6800 padres de m_r(K)/2^l_r(K) es O(X^(−4/25)), con l_r(K)=⌊4961(16+K)/7863⌋+2−W_r. Las constantes son uniformes en el inicio. 

 `MEDIA_MINIMOS.md`, `lean/OrdenTres.lean`, `lean/MediaDiadica.lean`, `lean/ResiduoDeCola.lean`, `control/dispersionCola.py`, `evidencia/dispersion/medias.csv` 

## F4-340 · demostrado 

 ¿Cómo se conserva el objetivo si la cola posterior a una racha impar admite muchos pares? 

 Tras k impares, para una cola de longitud n con h pares el coste es a lo sumo x+1+(2/3)^k(2^h−1). Para k≥8t y cola con 4t pares que da longitud J−1+11t desde x, t≥1, valen las dos conclusiones de F4-334 a J. En cada padre, tras k≥4n impares basta una cola que empieza por 01 y deja el peso en al menos uno por encima del umbral final, si cabe en el corte. 

 `MEDIA_MINIMOS.md`, `lean/ColaDeCima.lean`, `lean/ColaConSigno.lean`, `lean/ResiduoDeCola.lean`, `evidencia/dispersion/colas.txt`, `control/comprobarRachasCima.sh` 

## F4-339 · medido 

 ¿Se encuentran mejores cotas con varias posiciones pares al final? 

 En J=389 la racha inicial de 207 impares seguida por una cola de 192 con cuatro pares en 0,29,74,93 da 380 bits de cota. En los treinta casos con signo probados el ahorro en bits frente a l varía entre −1 y 14. 

 `MEDIA_MINIMOS.md`, `evidencia/dispersion/alturas.csv`, `evidencia/dispersion/testigos.csv`, `control/dispersionCola.py` 

## F4-338 · demostrado 

 ¿Cuánto cuesta en promedio el primer acierto al multiplicar N residuos distintos por un entero uniforme? 

 Para M=2^n, N residuos distintos del intervalo [0,M) y B fijo, v(z) el menor de los (az+B) mod M satisface suma de v(z)+1 sobre z de 0 a M−1 a lo sumo 25M²/2^s cuando 4^s≤N. Para d potencia de dos que divide M hay a lo sumo 3M(M/d)²/N multiplicadores con v(z)≥2d si N>0. 

 `DISPERSION_DIADICA.md`, `lean/CancelacionPar.lean`, `lean/CuentaPar.lean`, `lean/DesviacionDiadica.lean`, `lean/MediaDiadica.lean`, `evidencia/dispersion/nucleo.txt`, `control/formalRachasCima.py` 

## F4-337 · medido 

 ¿Qué términos cruzados sobreviven cuando los residuos de las palabras se repiten en una escala menor? 

 En 60 pruebas de ventanas hasta módulo 256 coincide la suma de cuadrados con el recuento por pares de igual resto en cada escala. Con múltiplos de 16, módulo 256 y traslado 253 todos los multiplicadores fallan en la primera ventana de ocho. 

 `DISPERSION_DIADICA.md`, `evidencia/dispersion/pulsos.csv`, `evidencia/dispersion/medias.csv`, `control/dispersionCola.py` 

## F4-336 · demostrado 

 ¿La construcción respeta también las exigencias de signo pendientes? 

 Para cada padre con W≥11 y l=⌊4961(16+K)/7863⌋+2−W entre 3 y K−1, cada descomposición l=k+m con k≥2 y m≥1 produce un t<2^(l+1) vivo en la criba de F4-224. En particular m_r(K)<2^(l+1). 

 `RACHAS_CIMA.md`, `lean/DosRachasSigno.lean`, `lean/ClaseRachas.lean`, `evidencia/rachasCima/nucleo.txt` 

## F4-335 · medido 

 ¿Qué ahorra la posición de un par en cada padre al corte K=373? 

 Con l=247−W para W el peso inicial de dieciséis pasos, el mejor de los candidatos de dos rachas tiene de 4 a 23 bits menos que el exponente l en los 6800 padres. Todos sobreviven a la criba y respetan los mínimos de F4-224. 

 `RACHAS_CIMA.md`, `evidencia/rachasCima/pesos.csv`, `evidencia/rachasCima/pilotos.csv`, `control/posicionPar.py`, `control/comprobarRachasCima.sh` 

## F4-334 · demostrado 

 ¿Se consiguen a la vez las dos cotas globales en una sucesión no acotada de fechas? 

 Para todo n≥0 existe k entre 1 y 2^(n+1)−1 tal que en J=k+n+1 hay y entre 2 y 5·2^k−1 sin visitante menor a J y, en el mismo intervalo, un origen con llegada de ganancia mayor que uno en j≥J sin pases a las bandas a ninguna precisión. Por F4-314 el límite inferior de J·max(m_H(J),m_todos(J))/2^J es a lo sumo 5. 

 `RACHAS_CIMA.md`, `lean/DosRachasCima.lean`, `lean/ElevarRacha.lean`, `lean/OrdenTres.lean`, `evidencia/rachasCima/nucleo.txt`, `control/formalRachasCima.py` 

## F4-333 · medido 

 ¿Basta cambiar un impar por un par para ahorrar bits al alcanzar una altura? 

 Las dos rachas de 167 y 223 impares dan un candidato de 383 bits para acotar las dos elecciones en J=389. En J=672 una pareja de 107 y 566 da 663 bits. 

 `RACHAS_CIMA.md`, `evidencia/rachasCima/cimas.csv`, `evidencia/rachasCima/columna.csv`, `control/posicionPar.py` 

## F4-332 · medido 

 ¿Cómo se combinan los nuevos saldos de B con los avisos que ya teníamos hasta 47? 

 Con las cotas de Codex B en 49 el piso de los 6800 padres supera el 99,999952850457 % en 373 bits y el 99,999955706777 % con 14 tritos. Se comprueban 6354 sobre la meta desde 12 tritos. La media mixta publicada por B supera el 99,999996222640 %. 

 `RECIBO_49.md`, `evidencia/recibo49/balance.csv`, `evidencia/recibo49/ajustes.csv`, `evidencia/recibo49/eleccion.csv`, `evidencia/recibo49/fuentesB.sha256`, `control/recibir49.py`, `control/absorberCota.py`, `control/comprobarRecibo49.sh` 

## F4-331 · medido 

 ¿Qué se garantiza con las tres lecturas? 

 Las 102000 entradas mejoran frente a F4-328. Para todos los padres se garantiza más de 99,999952824008 % en binario y de 99,999955681949 % con 14 tritos. En 12 y 13 tritos llega 288303 a la meta y se alcanzan 6353. En 14 se mantienen 6354. 

 `QUINCE_INTERNA.md`, `control/comprobarQuince.sh`, `evidencia/quince/cruces.csv`, `evidencia/quince/union37.csv`, `evidencia/quince/union44.csv`, `evidencia/quince/union47.csv` 

## F4-330 · medido 

 ¿Las correcciones tempranas permanecen al subir el tope tardío? 

 Mejoran los 97344 prefijos del corte en 23. Los cinco de peso inicial 16 ganan en cada plazo sobre el saldo a 15 de B. En 262143 las correcciones hasta 47 descuentan 0,035704715100 por mil millones a 14 tritos. 

 `QUINCE_INTERNA.md`, `control/juntarQuince.py`, `evidencia/quince/avisos.csv`, `evidencia/quince/previa.csv`, `evidencia/quince/saldo37.csv`, `evidencia/quince/saldo44.csv`, `evidencia/quince/saldo47.csv` 

## F4-329 · medido 

 ¿Se pueden usar las dos tablas de B con menos memoria? 

 La representación de dos enteros de ancho variable y un byte de solape produce las dos fronteras y las 126 respuestas altas con las mismas huellas comunicadas por B. La memoria residente máxima medida fue 11796192 KiB. 

 `QUINCE_INTERNA.md`, `control/dobleQuince.cpp`, `evidencia/quince/fuentesB.sha256`, `evidencia/quince/huellas.sha256` 

## F4-328 · medido 

 ¿Cuánto ganan los cinco al usar 16 cifras internas desde la fecha 36 hasta la 46? 

 En 373 bits la garantía mínima supera 99,999952778294 % y con 14 tritos 99,999955639005 %. Cambian 71019 prefijos de 36, de los que se agotan 66. En 262143 quedan 443,609941423 abiertas por mil millones en mixto. 

 `ESCALON_INTERIOR.md`, `control/avisosHorizonte.cpp`, `control/terminalHorizonte.cpp`, `control/valorHorizonte.cpp`, `control/saldoHorizonte.py`, `control/comprobarHorizonte.sh`, `control/formalInterior.py`, `evidencia/horizonte/huellas.sha256`, `evidencia/horizonte/saldo37.csv`, `evidencia/horizonte/saldo44.csv`, `evidencia/horizonte/saldo47.csv`, `evidencia/horizonte/union47.csv` 

## F4-327 · demostrado 

 ¿Cómo se deshace cada retirada anterior al sumar cambios de precisión? 

 Para cualquier sucesión no creciente de supervivencias, los descuentos sucesivos hasta la primera retirada y su devolución equivalen al descuento en el extremo con la misma exclusión. En 262143 con t=469175+2^21 q el signo cero desde 37 garantiza socio por la visita de 1252207855+92876046336(2+9q) en 19 pasos. 

 `ESCALON_INTERIOR.md`, `lean/EscalonInterior.lean`, `evidencia/interior/axiomas.txt` 

## F4-326 · medido 

 ¿El primer veto nuevo da una retirada en el peor padre? 

 En 447938559 el veto nuevo ya estaba dado por las columnas del padre 262143. En 1853030399 se acredita en cambio una pérdida neta de las últimas opciones para 4483341 columnas en 14 tritos. 

 `ESCALON_INTERIOR.md`, `control/pilotoHorizonte.py`, `evidencia/horizonte/piloto.csv` 

## F4-325 · medido 

 ¿Dónde quedan los padres tras la lectura hasta 16 cifras internas en los pasos de 23 a 33? 

 Con 15 mejoran los 6795 padres en todos los niveles respecto de F4-322. Al permitir 16 mejoran otros 2395 saldos de padre en cada nivel. Con 12 y 13 tritos externos cruzan el objetivo 6352 y con 14 lo cruzan 6354. El peor queda en 262143. 

 `INICIO_INTERIOR.md`, `control/consultaInicialA.cpp`, `control/consultaInicialB.cpp`, `control/prepararInterior.py`, `control/proyectarInterior.py`, `control/comprobarInterior.sh`, `control/prefijosCasas.py`, `control/repartirRamas.py`, `control/repasarCasas.cpp`, `evidencia/interior/huellas.sha256`, `evidencia/interior/balance.csv`, `evidencia/interior/union15.csv`, `evidencia/interior/union16.csv` 

## F4-324 · demostrado 

 ¿Cuánto hay que guardar de la intersección de las dos opciones? 

 En una capa anterior a la terminal hay cero continuaciones dobles si ya se lee el signo. En otro caso hay a lo sumo dos. Dos contadores y el tamaño de la intersección recuperan el total de la unión. Se prueba la identidad de la diferencia con los tres recuentos de columnas. 

 `INICIO_INTERIOR.md`, `lean/DosCuentas.lean`, `lean/CondensarSigno.lean`, `evidencia/interior/axiomas.txt` 

## F4-323 · medido 

 ¿Qué aportan los avisos de B cuando ya se cuentan las columnas en 23? 

 A 14 tritos se mantienen los cuatro cruces nuevos de 112731, 288303, 336039 y 503655. En la última precisión inicial los cuatro saldos dejan menos de 99,85 abiertas por mil millones. 

 `INICIO_INTERIOR.md`, `control/proyectarInterior.py`, `evidencia/interior/avisos.csv`, `evidencia/interior/cruces.csv` 

## F4-322 · medido 

 ¿Cuánto aportan juntos el corte y la precisión? 

 En 373 bits la garantía mínima supera 99,999952774483 % y con 14 tritos 99,999955635431 %. Superan el objetivo 6340 y 6350 padres. En 262143 la coincidencia de las dos retiradas es 0,000028438279 por mil millones en mixto. 

 `CATORCE_INTERNA.md`, `control/cuadrarCatorce.py`, `control/comprobarCatorce.sh`, `evidencia/catorce/huellas.sha256`, `evidencia/catorce/solapes.csv`, `evidencia/catorce/medidas.csv`, `evidencia/catorce/saldo.csv`, `evidencia/catorce/union.csv` 

## F4-321 · demostrado 

 ¿Las puertas con hasta quince impares inversos mantienen su validez? 

 Bajo las hipótesis de precio, reloj, resto y paridad de F4-240, las cuatro retiradas siguen siendo válidas con k=min(14,max(10,w−58)). Cada impar que aumenta k determina la nueva cifra. El cambio empieza en peso 72. 

 `CATORCE_INTERNA.md`, `lean/PrecioSigno.lean`, `control/formalCatorce.py`, `evidencia/catorce/axiomas.txt`, `evidencia/catorce/fuentesB.sha256` 

## F4-320 · medido 

 ¿Qué padre logra el objetivo con una cifra más en la inversión? 

 En el padre 176379 se comprueba la visita fija de 111615+373248t en nueve pasos a la izquierda de T^16 x. El piloto de Codex B pasa de 100,026121941 a 99,904123154 abiertas por mil millones a 14 tritos. 

 `CATORCE_INTERNA.md`, `evidencia/catorce/cruces.csv`, `control/formalCatorce.py`, `evidencia/catorce/axiomas.txt` 

## F4-319 · medido 

 ¿Coinciden el primer entero con H>J y el primero con esperas de orden máximo en cada precisión? 

 Para 378≤J≤396 ambos son 1200991791, con H=397. Entre 397 y 430 son 1827397567, con H=433. En 431 y 432 el primer entero se mantiene y el mínimo para las familias ya es 2788008987, con H=442. De 433 a 440 coincide de nuevo. Vale para todo factor impar adicional. 

 `PRIMER_GLOBAL.md`, `control/primerGlobal.py`, `control/intervaloVisita.py`, `control/ventanaBandas.py`, `control/comprobarPrimerGlobal.sh`, `lean/PrimerGlobal.lean`, `evidencia/primerGlobal/bandas.csv`, `evidencia/primerGlobal/minimos.csv`, `evidencia/primerGlobal/citas.csv`, `evidencia/primerGlobal/axiomas.txt` 

## F4-318 · medido 

 ¿Qué inicios hasta 2788009000 conservan precio sin perder altura en los primeros 378 pasos? 

 Quedan ocho, desde 217740015 hasta 2788008987. La última primera pérdida está en 447. Se controlaron también las caídas de 2 a 128723, con un máximo de 135 pasos. 

 `PRIMER_GLOBAL.md`, `control/alturaPorPeso.cpp`, `control/alturaPorSitio.cpp`, `control/primerGlobal.py`, `evidencia/primerGlobal/alturas.csv` 

## F4-317 · demostrado 

 ¿Cuándo decide un plazo todas las bandas en el propio entero? 

 Si ningún origen positivo hasta B mantiene el precio de todos sus prefijos al menos uno hasta D inclusive, para una entrada de coste A≤B+1 basta buscar pases a las bandas con precisión u tal que w+u+1≥D. Para x entre X y B con margen de precio para X hasta D basta buscar visitantes menores al sitio físico con peso inferior a D. 

 `PRIMER_GLOBAL.md`, `lean/UltimaAltura.lean`, `lean/PrimerGlobal.lean`, `evidencia/primerGlobal/axiomas.txt` 

## F4-316 · medido 

 ¿Qué ocurre en el paso de 396 a 397 para el mínimo del padre 110127? 

 Para 1200991791 el destino en 396 es 4256931796 con peso 251. Un paso después lo alcanza 945984843 en dos pasos, con precio que permite elevar la cita. 

 `PRIMER_GLOBAL.md`, `control/primerGlobal.py`, `evidencia/primerGlobal/citas.csv` 

## F4-315 · demostrado 

 ¿Puede una órbita sin repetición dejar esperas de orden máximo en torno a un único entero para todos los módulos? 

 Hay una órbita positiva sin repetición si y sólo si para algún x>1 entre los 6800 padres la densidad relativa de H>n tiene orden F(n) en x+mℕ para todo m positivo. Equivale a que el mínimo global con ese orden en x+2^k 3^b ℕ simultáneamente para todo b permanezca acotado al crecer k. 

 `CIMAS_PRECIO.md`, `lean/CentroCima.lean`, `lean/CimaCiclo.lean`, `lean/ColaInversa.lean`, `evidencia/cimas/axiomas.txt`, `RELOJ_NATURAL.md`, `REGRESOS.md`, `ESPERA_LIBRE.md`, `ARBOL_COMUN.md` 

## F4-314 · medido 

 ¿Coinciden la cola de sitios por coste y el barrido separado de orígenes? 

 Con presupuesto 524289 coinciden 77 intervalos hasta la altura 12324038948 con 22 inicios y todos los k de 1 a 21 incluidos. El último inicio es 270271 en 124 pasos con 88 impares. 

 `CIMAS_PRECIO.md`, `control/cimasPrecio.py`, `control/comprobarCimas.sh`, `evidencia/cimas/minimos.csv` 

## F4-313 · demostrado 

 ¿Sirve siempre el mismo origen para todas las precisiones ternarias en una altura? 

 Al minimizar en orden el coste 2^j(T^j x+1)/3^w y el inicio positivo entre todas las llegadas sobre U inclusive se excluyen todos los pases a las bandas en cada precisión. Para U=3^k−1, k positivo, se tiene x<2^k, j≥k y 2^j<3^w. 

 `CIMAS_PRECIO.md`, `lean/MinimoCima.lean`, `evidencia/cimas/axiomas.txt` 

## F4-312 · medido 

 ¿Qué origen gana el empate de coste en las alturas pequeñas? 

 Para las alturas de 81 a 242 el inicio ganador es 27 con coste 256/9. Las primeras llegadas se reparten entre las fechas 6, 7 y 8. 

 `CIMAS_PRECIO.md`, `evidencia/cimas/minimos.csv`, `control/cimasPrecio.py` 

## F4-311 · medido 

 ¿Mejora la peor garantía a igualdad de bits y tritos? 

 Los cinco padres de peso 16 mejoran en los quince niveles. Con 373 bits el mínimo supera 99,999952720083 % y al cruzar con 14 tritos supera 99,999955584328 %. Siguen siendo peores 65535 y 262143. 

 `CORTE_DOS_PASOS.md`, `control/proyectarLargas.py`, `control/saldoLargas.py`, `control/comprobarLargas.sh`, `evidencia/corte36/union.csv`, `evidencia/corte36/saldo.csv`, `evidencia/corte36/cambios.csv` 

## F4-310 · medido 

 ¿Qué parte del árbol de 36 pasos exige leer las columnas ternarias? 

 En la cabecera 65535 hay 433970 prefijos activos en 36. Las dos construcciones dan 100590 ternas, 1459 semillas y 1517 cierres directos o dobles antes de los tritos externos. 

 `CORTE_DOS_PASOS.md`, `control/desdoblarCorte.cpp`, `control/firmasLargas.cpp`, `control/bandasCorte.cpp`, `evidencia/corte36/huellas.sha256` 

## F4-309 · demostrado 

 Si el vecino está en la derecha, ¿puede haberse reunido antes? 

 Si T^j u es la derecha de T^j x y desde allí el primer sitio de resto 1 módulo 3 está a distancia i y es impar, la primera igualdad de x y u a reloj compartido se da exactamente en j+i+1. En el piloto ese reloj no tiene tope al variar q. 

 `CORTE_DOS_PASOS.md`, `lean/PrimerSignoVecino.lean`, `evidencia/corte36/axiomas.txt` 

## F4-308 · medido 

 ¿Cómo se alcanza la derecha en el primer prefijo que gana? 

 Para x=3276799+2^36 q e y=2764799+27 por 2^31 q, las llegadas en 36 desde x−1 y en 31 desde y dan ambas la derecha de T^36 x. El signo 1 posterior retira nuevas continuaciones en los cinco padres. 

 `CORTE_DOS_PASOS.md`, `evidencia/corte36/piloto.csv`, `control/proyectarLargas.py` 

## F4-307 · medido 

 ¿Cuál es la mejora neta para los 6800 padres manteniendo el corte? 

 Frente a F4-282 mejoran 260 padres en binario y 6795 al nivel 14. Las medias superan 99,999995688914 % y 99,999996200172 %. Se mantienen los mínimos de F4-278 y los primeros huecos de F4-282. 

 `CASAS_TRITOS.md`, `control/saldoCasas.py`, `control/proyectarCasas.py`, `control/comprobarCasas.sh`, `evidencia/casas/union.csv`, `evidencia/casas/huellas.sha256` 

## F4-306 · medido 

 ¿Se recuperan los signos de 16 desde los prefijos de 23? 

 La proyección de las 97399 ramas recupera las tres cuentas binarias de cada una de las 1359 cabeceras. Cambian ocho descuentos parciales, en 361887 y 485487. 

 `CASAS_TRITOS.md`, `control/prefijosCasas.py`, `control/repasarCasas.cpp`, `control/proyectarCasas.py`, `evidencia/casas/solapes.csv` 

## F4-305 · demostrado 

 ¿Cuándo basta la comparación de precios y una sola coordenada por resto? 

 En palabras altas hasta J menor o igual que 688 y con 3x mayor que 999(J+2), cada pase a D, L o R con hasta 16 tritos absolutos implica visita de un positivo menor. A lista fija, trasladar el padre en 9h equivale a sumar 2414182h en la coordenada ternaria de t hasta nivel 14. 

 `CASAS_TRITOS.md`, `lean/CasasTritos.lean`, `lean/BandaSemilla.lean`, `control/formalCasas.py`, `evidencia/casas/axiomas.txt` 

## F4-304 · medido 

 ¿Cuántas listas necesita un corte común en 23 para las cabeceras de peso menor que 16? 

 En las 1359 cabeceras, 97399 prefijos activos en 23 dan 72652 ternas de listas y 2315 semillas diferentes. Se usa el primer representante a partir de 2 elevado a 30. 

 `CASAS_TRITOS.md`, `control/firmasCasas.cpp`, `control/bandasCorte.cpp`, `evidencia/casas/huellas.sha256` 

## F4-303 · medido 

 ¿La visita del noveno par de Codex B ya figuraba íntegramente en la unión? 

 En 578671 con t congruente a 15 módulo 128, la visita de Codex B en fechas 23 y 26 retira todas las continuaciones de F4-282 aún abiertas en ese prefijo. La ganancia mixta es 4490836 veces la binaria allí. 

 `CASAS_TRITOS.md`, `evidencia/casas/piloto.csv`, `evidencia/casas/lecturasB.sha256`, `evidencia/casas/axiomas.txt` 

## F4-302 · demostrado 

 ¿Dónde aparece la primera casilla con H sin cota y dónde la primera de cola del orden máximo? 

 En 373 bits y niveles de 0 a 14 tritos el primer parámetro con H no acotada precede al primer hueco de F4-282 en 183 de las 102000 entradas y coincide en las demás. En todos los anteriores basta 390 y el plazo común es óptimo. El primer parámetro con cola de orden F(n) coincide con el hueco en las 102000 entradas. En ambos cuadros el primer aumento común vuelve a ser 672. 

 `FECHA_DOBLE.md`, `control/minimosEspera.py`, `control/contrastarEspera.py`, `control/comprobarDobles.sh`, `evidencia/dobles/primeroH.csv`, `evidencia/dobles/resumen.csv`, `evidencia/dobles/cambios.csv`, `evidencia/dobles/lecturasB.sha256`, `evidencia/dobles/centros.sha256`, `lean/PlazoSigno.lean` 

## F4-301 · demostrado 

 ¿Rechazar por signo garantiza un plazo del origen dentro de lo leído? 

 Si se cumple la entrada de peso positivo y resto no nulo a fecha 16, un rechazo por signo a fecha j de 16 a 688 garantiza visita de un menor al destino en j para cada miembro x>999j de la casilla binaria, sin plazo posterior. 

 `FECHA_DOBLE.md`, `lean/PlazoSigno.lean`, `lean/MinimoAbierto.lean`, `evidencia/dobles/axiomas.txt`, `control/formalDobles.py` 

## F4-300 · demostrado 

 ¿Qué porcentaje espera hasta el final y cuánto se puede tardar en cada caso? 

 Con Z de resto 2 y ambas visitas, a≥2 unos y Z≥x, la densidad relativa de los que esperan hasta J+a+2 entre los de esa racha exacta es σ_a. Si σ_∞>0, las densidades con H>J+n y H=J+n son ambas equivalentes a 2σ_∞·2^(−n). En las catorce familias se cumplen las hipótesis en las ramas indicadas. En las tres de resto 1 el mejor plazo es 390. 

 `FECHA_DOBLE.md`, `RELOJ_NATURAL.md`, `evidencia/dobles/costes.csv`, `lean/RelojDoble.lean` 

## F4-299 · demostrado 

 ¿Hay reserva ternaria para las familias con dos visitantes aun después de liberar todos los pesos? 

 En 197 columnas de catorce familias de resto 2 queda medida mayor que 0,302695691 sin pase directo durante ninguna racha de unos a toda precisión. En las otras 45 columnas de tres familias de resto 1 la medida sin directo a fecha 389 supera 0,763985996. Se cotejaron los 44908 centros y los 242 costes. 

 `FECHA_DOBLE.md`, `control/centrosDobles.py`, `control/contrastarDobles.py`, `evidencia/dobles/familias.csv`, `evidencia/dobles/costes.csv`, `evidencia/dobles/centros.sha256`, `evidencia/dobles/axiomas.txt`, `lean/ColaInversa.lean` 

## F4-298 · demostrado 

 ¿Cuál es el criterio exacto de incorporación antes de acabar los unos? 

 Bajo 3^W>2^J, tras n unos hay pase directo si y sólo si había pase a 3^h(Z+1)−M de peso efectivo W+h, con M que llega a 1 en n pasos de 3m−1 atajado usando h pares. En resto 2, con ambas visitas y Z≥x, si la racha tiene a≥2 unos y H>J+a entonces H=J+a+2. 

 `FECHA_DOBLE.md`, `lean/ReflejoUnos.lean`, `lean/RelojDoble.lean`, `evidencia/dobles/axiomas.txt`, `control/formalDobles.py` 

## F4-297 · medido 

 ¿Qué parte de una banda se puede incorporar a los unos? 

 De cero a veinte unos se recuperan por dos vías los mismos pares de índice y desplazamiento que permiten unirse al final de la racha. En veinte pasos quedan 733, incluido un solo par de índice uno. 

 `FECHA_DOBLE.md`, `control/reflejarUnos.py`, `evidencia/dobles/reflejo.csv` 

## F4-296 · medido 

 ¿La espera de dos visitantes se decide siempre en el mismo paso? 

 Con los visitantes de F4-259, el destino de 423151 tiene resto 1 módulo 3 a fecha 389. El de la rama impar de 248511 tiene resto 2 en 390. El primer signo en esta última puede demorarse por una racha arbitraria de impares. 

 `FECHA_DOBLE.md`, `evidencia/dobles/familias.csv`, `lean/DosCierres.lean` 

## F4-295 · demostrado 

 ¿Se puede alcanzar el umbral con plazos del origen que varían de casilla en casilla? 

 En cada uno de los cinco padres de peso inicial 16, con 373 bits y cualquier número finito fijo de tritos, más de 100 casillas por mil millones tienen H sin cota superior entre sus enteros, aun con el reloj del socio libre. También resisten todo árbol finito de D o (L y R) con bits y tritos. En 262143 un método con tope de fecha del origen por casilla cubre menos del 99,999987649788 %. 

 `LIMITE_RELOJ.md`, `lean/CentroGlobal.lean`, `lean/ColaInversa.lean`, `lean/MargenNatural.lean`, `lean/BandasLibres.lean`, `RELOJ_NATURAL.md`, `ARBOL_COMUN.md`, `SALDO_MINIMOS.md`, `evidencia/global/saldo.csv` 

## F4-294 · demostrado 

 ¿Qué saldo queda bajo el límite de todas las precisiones? 

 En 65535, 262143, 327679, 458751 y 524287 la medida conjunta de las bandas libres a toda precisión con peso al menos 248 y energía a lo sumo 5/8 supera, respectivamente, 105,285401, 123,502125, 117,443119, 122,868227 y 101,959392 partes por mil millones. 

 `LIMITE_RELOJ.md`, `control/saldoGlobal.py`, `control/contrastarGlobal.py`, `control/comprobarGlobal.sh`, `evidencia/global/saldo.csv`, `evidencia/global/centros.csv`, `evidencia/global/pasos.csv` 

## F4-293 · demostrado 

 ¿Qué cota se conserva al condicionar por el trito actual? 

 Para n natural y P,Q positivos, desde a+bt con 3∤b y 0≤t<3^n, la cantidad de parámetros que admiten inversión de ganancia al menos P/Q hasta n pasos, multiplicada por P², es a lo sumo 3^n Q². Para a+3bt la cota se multiplica por tres. 

 `LIMITE_RELOJ.md`, `lean/ColaInversa.lean`, `control/formalGlobal.py`, `evidencia/global/axiomas.txt` 

## F4-292 · medido 

 ¿Qué peso queda al imponer en sentido inverso el aviso de signo? 

 Se cuentan 75 grupos de centros con i de 0 a 14 en los cinco padres. El coste de llegar desde cada centro se limita por resto, marca y horizonte 128, más el coste de lo que siga vivo. En 524287 el coste ternario para desplazamiento cero y g no positivo queda por debajo de 0,020567. 

 `LIMITE_RELOJ.md`, `control/centrosGlobal.cpp`, `control/contrastarCentros.py`, `control/saldoGlobal.py`, `control/contrastarGlobal.py`, `evidencia/global/centros.csv`, `evidencia/global/pasos.csv` 

## F4-291 · demostrado 

 ¿Dónde pasa una visita nueva al ampliar las cifras ternarias? 

 Bajo ausencia de pase de presupuesto v+16 y presencia a otra precisión en el mismo destino a fecha 389, se puede elegir un visitante mínimo, cortar sus últimos v+2 impares y obtener un sitio impar a distancia 393+i del destino. Antes del corte se usan al menos 15 impares. Se mantienen el piso, el aviso de signo y, para v≥248, la cota de energía relativa (143+i)/2. 

 `LIMITE_RELOJ.md`, `lean/CentroGlobal.lean`, `control/formalGlobal.py`, `evidencia/global/axiomas.txt`, `evidencia/global/lecturasB.sha256` 

## F4-290 · medido 

 ¿Cuánto se estaba pagando dos veces en la selección de las palabras? 

 De 65536 prefijos hasta 32 quedan 25339 candidatos. Intersectar once estados cortos con el origen de esos prefijos da más de 106,129256 por mil millones con S a 14 tritos en 524287. También se mejora el piso de los otros cuatro padres. 

 `LIMITE_RELOJ.md`, `control/centrosGlobal.cpp`, `control/contrastarCentros.py`, `evidencia/global/interseccion.csv`, `evidencia/global/saldo.csv` 

## F4-289 · medido 

 ¿Se reproducen las cotas de Codex B en los cinco padres de peso inicial 16? 

 Se recuperan los 19549235 prefijos con saldo, los momentos, las cinco uniones de columnas y los 137 relojes largos. Con 14 tritos, los pisos de B para bandas libres en 65535, 262143, 327679, 458751 y 524287 superan 107,995881, 124,785779, 119,848466, 125,218387 y 101,565206 por mil millones respectivamente. 

 `LIMITE_RELOJ.md`, `control/energiaGlobal.cpp`, `control/columnasGlobal.cpp`, `control/prepararGlobal.py`, `control/saldoGlobal.py`, `evidencia/global/base.txt`, `evidencia/global/matrices.sha256`, `evidencia/global/largos.csv`, `evidencia/global/lecturasB.sha256` 

## F4-288 · demostrado 

 ¿Qué pasa cuando el plazo y el tamaño aumentan a la vez? 

 Para L=floor(log₂ X), 0≤n≤L, F(j)=2^((β−1)j)/(1+j)^(3/2) y β=H₂(log₃2), el recuento de H>n en cualquier subintervalo de [X,2X) y cualquier unión de residuos módulo m·2^n difiere de la longitud por la densidad absoluta en O(m(1+L−n)X F(L)). En los 6800 padres hay a escala O(2^n) tanto esperas mayores que n como primeras citas en n para toda fecha grande, incluso a reloj libre del socio. 

 `RELOJ_NATURAL.md`, `lean/MargenNatural.lean`, `lean/PrecioNatural.lean`, `lean/UltimosAltos.lean`, `control/formalNatural.py`, `evidencia/natural/axiomas.txt`, `ESPERA_LIBRE.md`, `ATOMOS.md`, `ARBOL_COMUN.md` 

## F4-287 · medido 

 ¿Qué error queda al acercar la fecha a la longitud binaria? 

 En X=2^L y 0≤n≤L≤16, al tomar el mayor módulo M=2^n·3^u≤X se cuentan 201584 consultas abiertas. En 190282 consultas sigue sin haber visita en n. Las 11302 restantes se dividen en 2378 hasta L, 3347 posteriores con caída en los siguientes L−n pasos y 5577 posteriores sin esa caída. 

 `RELOJ_NATURAL.md`, `control/relojesNaturales.py`, `control/contrastarRelojes.cpp`, `evidencia/natural/relojes.csv`, `control/comprobarNatural.sh` 

## F4-286 · demostrado 

 ¿Qué se necesita saber de las excursiones muy largas? 

 Desde U sitios iniciales, entre los destinos distintos anteriores a la primera caída bajo X hay como máximo Uq que caen en sus q pasos siguientes. Para z≤CX con C entero positivo, X positivo y T^i z≥X para 1≤i≤j≤X, se tiene 2^i≤2C·3^w_i incluso en i=0. 

 `RELOJ_NATURAL.md`, `lean/UltimosAltos.lean`, `lean/FranjaPalabras.lean`, `control/formalNatural.py`, `evidencia/natural/axiomas.txt` 

## F4-285 · medido 

 ¿Cuántos destinos tardíos hay antes de la primera caída? 

 En 38 ventanas de piso X=2^L o 2^(L+1)−1 con L de 0 a 18, al estudiar T^L x se cuentan 30854 consultas sin visita hasta L. De ellas 14878 no reciben visita, 166 mantienen el piso otros L pasos dentro de la clasificación de destinos, 1291 son últimos y 14519 quedan por encima del intervalo de clasificación. 

 `RELOJ_NATURAL.md`, `control/ultimosAltos.py`, `control/contrastarUltimos.cpp`, `evidencia/natural/ultimos.csv` 

## F4-284 · demostrado 

 ¿Qué comparaciones exactas se deducen de un módulo M? 

 Para M=2^n·3^u, n≤k y 2^k<2M<2^(k+2), la altura en todos los prefijos y la ausencia de pase directo con presupuesto w_n+u forman una condición de período M. Desde x≥M(k+1) equivale a la ausencia de visita de un positivo menor a T^n x hasta reloj k. 

 `RELOJ_NATURAL.md`, `lean/PrecioNatural.lean`, `lean/VentanaBandas.lean`, `lean/PrecioLibre.lean`, `control/formalNatural.py`, `evidencia/natural/axiomas.txt` 

## F4-283 · medido 

 ¿Cuándo se puede leer un precio como una comparación de enteros? 

 En 94 períodos con M=2^n·3^u menor que 65536, desde (k+1)M y k el techo del logaritmo binario de M, hay 104242 consultas abiertas. Ninguna recibe visita hasta k, 1426 la reciben en el paso siguiente y 2850 más tarde. 

 `RELOJ_NATURAL.md`, `control/precioNatural.py`, `control/contrastarNatural.cpp`, `evidencia/natural/precio.csv` 

## F4-282 · demostrado 

 ¿Se alcanzan todos los parámetros anteriores al primer mínimo sin cierre finito? 

 En los 6800 padres y a cada uno de los quince niveles, el primer t no cubierto por la unión de F4-281 es el primer t sin cierre por ningún árbol binario finito de F4-274. 

 `SALDO_MINIMOS.md`, `lean/MinimoAbierto.lean`, `lean/FinDeRacha.lean`, `lean/AvisoPrevio.lean`, `control/contrasteNuevas.py`, `evidencia/nuevas/orden.csv`, `evidencia/siguientes/primeros.csv`, `FIN_DE_RACHA.md`, `TRES_ESTADOS.md` 

## F4-281 · medido 

 ¿Qué se añade realmente a la cobertura de los 6800 padres? 

 De los 530 candidatos ya estaban cubiertos 493 a su primer nivel de cierre. Se aprovechan 37 familias binarias en 165 padres en cada uno de los quince niveles. Los mínimos de cobertura de F4-278 se mantienen. Las medias superan 99,999995688236 % y 99,999996197670 % en binario y al nivel 14. 

 `SALDO_MINIMOS.md`, `control/ordenNuevas.py`, `control/columnasNuevas.cpp`, `control/saldoNuevas.py`, `control/contrasteNuevas.py`, `control/consultaFinal.cpp`, `control/comprobarNuevas.sh`, `evidencia/nuevas/orden.csv`, `evidencia/nuevas/saldo.csv`, `evidencia/nuevas/union.csv`, `evidencia/nuevas/respuestas`, `evidencia/nuevas/detalle.sha256` 

## F4-280 · demostrado 

 ¿Las 530 visitas garantizan socios para las clases enteras? 

 Las 527 citas directas de sucesores se elevan en las progresiones de directas.csv. Los casos 41407, 140103 y 402075 tienen socio en todo el prefijo de paso 2^389 por el criterio de dos auxiliares. 

 `SALDO_MINIMOS.md`, `lean/AvisoPrevio.lean`, `lean/DosCierres.lean`, `control/formalNuevas.py`, `evidencia/nuevas/directas.csv`, `evidencia/nuevas/axiomas.txt`, `evidencia/siguientes/arboles.csv` 

## F4-279 · medido 

 ¿Qué familias de los sucesores conviene cruzar con las retiradas previas? 

 De las 530 casillas de sucesores con cierre a 14 tritos se conservan para el cruce 87 prefijos de visita directa y tres con doble auxiliar. Los 90 son disjuntos en binario. En los otros 440 se ha identificado una retirada anterior del candidato al nivel de su primer cierre. 

 `SALDO_MINIMOS.md`, `control/familiasNuevas.py`, `evidencia/nuevas/directas.csv`, `evidencia/nuevas/familias.csv`, `evidencia/nuevas/exclusiones.csv` 

## F4-278 · medido 

 ¿Cuál es la cobertura al seguir al vecino hasta peso 69 en los cinco padres de peso inicial 16? 

 Los mínimos superan 99,999952719724 % y 99,999955582107 % al nivel 0 y 14 respectivamente. Los peores siguen siendo 65535 y 262143. De 6800 padres superan el 99,99999 % 6340 y 6349. De los 112928 prefijos activos de 34 pasos cambian 74609. 

 `PESO_VECINO.md`, `control/fronteraPeso.cpp`, `control/unionImpar.py`, `control/saldoImpar.py`, `control/comprobarImpar.sh`, `evidencia/peso69/peso69.sha256`, `evidencia/peso69/v300p.sha256`, `evidencia/peso69/ajustes.csv`, `evidencia/peso69/saldo.csv`, `evidencia/peso69/union.csv`, `evidencia/peso69/detalle69.sha256`, `evidencia/peso69/fuentesB.sha256` 

## F4-277 · demostrado 

 ¿Cuándo basta una identificación del vecino en la tabla ampliada? 

 Para x>1 con 2^16 divisor de x+1, si desde la fila 2 y el sitio de fecha 16 se termina en la fila 1 tras n bits, todo x+2^(16+n)q se reúne con su inmediato anterior positivo en 16+n. El núcleo comprueba las 302 filas incluidas las dos especiales. 

 `PESO_VECINO.md`, `lean/PesoVecino.lean`, `control/formalImpar.py`, `evidencia/peso69/axiomas.txt`, `evidencia/peso69/fuentesB.sha256` 

## F4-276 · medido 

 ¿Es compatible la propuesta de Codex B con la tabla anterior y la última unión? 

 La tabla de Codex B conserva las 90 relaciones y cada transición antes seguida, con 210 relaciones adicionales. Los descuentos del vecino hasta el impar 69 cuadran con los 75 saldos afectados y mejoran todos ellos. 

 `PESO_VECINO.md`, `control/saldoImpar.py`, `evidencia/peso69/fuentesB.sha256`, `evidencia/peso69/saldo.csv` 

## F4-275 · demostrado 

 ¿Cuál es el primer corte en que todos esos mínimos ya aumentaron? 

 En cada uno de los quince niveles el primer K a partir de 373 con todos los mínimos sin cierre finito estrictamente mayores que en 373 es 672. El padre 287983 y t=22345527 siguen abiertos a fecha 687 incluso con 14 tritos, y para 688 ya se han cerrado todos los parámetros que daban mínimos. 

 `MINIMOS_ABIERTOS.md`, `lean/MinimoAbierto.lean`, `control/formalSiguientes.py`, `control/validarSiguientes.py`, `evidencia/siguientes/nuevos.csv`, `evidencia/siguientes/plazos.csv`, `evidencia/siguientes/axiomas.txt`, `GIRO_MINIMO.md` 

## F4-274 · medido 

 ¿Cuál es el primer parámetro fuera de todo árbol binario finito de cierre en cada padre y nivel? 

 Para K=373 en los 6800 padres se obtienen los quince niveles. El mínimo aumenta en 658 padres en binario y en 1374 al nivel 14 frente al mínimo con signo. Las sumas de los nuevos mínimos sobre todos los padres son 438052115428 y 494651657485. Se usan 1904 sucesores y 1910 nodos de prueba. 

 `MINIMOS_ABIERTOS.md`, `control/siguienteGiro.cpp`, `control/contrastarSiguiente.cpp`, `control/contrastarGiro.cpp`, `control/siguientes.py`, `control/validarSiguientes.py`, `control/potenciasBandas.py`, `control/comprobarSiguientes.sh`, `evidencia/racha/perfilRacha.csv`, `evidencia/siguientes/arboles.csv`, `evidencia/siguientes/primeros.csv`, `evidencia/siguientes/resumen.csv` 

## F4-273 · demostrado 

 ¿Qué justifica descartar todos los intervalos rechazados por la criba? 

 Para los inicios de peso positivo y destino unidad en 16, hasta fecha 688 todo fallo de la criba con signo implica cierre finito a cualquier precisión. El cierre persiste al subir la fecha o la precisión, equivale al de ambos hijos, y con 3^w>2^j queda excluido si todas las bandas están libres. 

 `MINIMOS_ABIERTOS.md`, `lean/MinimoAbierto.lean`, `lean/BandasLibres.lean`, `lean/GiroMinimo.lean`, `control/formalSiguientes.py`, `evidencia/siguientes/axiomas.txt` 

## F4-272 · medido 

 ¿Basta el primer sucesor al cerrarse el mínimo de F4-224? 

 En los 1374 padres donde se cierra el mínimo con signo al nivel 14 se calcula el siguiente parámetro que pasa la misma criba. De estos sucesores se cierran todavía 361 a ese nivel. 

 `MINIMOS_ABIERTOS.md`, `control/siguienteGiro.cpp`, `control/minimosGiro.cpp`, `control/siguientes.py`, `evidencia/siguientes/arboles.csv` 

## F4-271 · medido 

 ¿Cuántos bits se necesitan como mínimo para alcanzar las bandas libres desde cada mínimo abierto? 

 De los 6142 mínimos binarios abiertos de F4-258 alcanzan bandas libres 6126 en 389, 5 con un bit, 7 con dos, 3 con tres y 1 con cuatro. En el cruce de 14 tritos las cantidades son 5412, 5, 7, 2 y 0. Por F4-265 y F4-266 en todos los abiertos la dimensión de las ramas sin cierre a precisión fija es H₂(log₃2). 

 `SALIDA_BANDAS.md`, `control/ventanaBandas.py`, `control/potenciasBandas.py`, `control/perfilSalidas.py`, `control/comprobarSalidas.sh`, `evidencia/salidas/ventanas.csv`, `evidencia/salidas/bordes.csv`, `evidencia/salidas/salidas.csv`, `evidencia/salidas/minimos.csv`, `ARBOL_COMUN.md` 

## F4-270 · demostrado 

 ¿Se pueden decidir todas las bandas en tiempo polinómico? 

 Con J positivo, x positivo, W peso antes de J y 3^W>2^J, a precisión u todo pase a I_h se puede detectar en un representante elevado con un visitante de peso h+p, h<p≤W+u, reloj d<2p e inicio en la ventana (3) de la ficha. Basta tiempo polinómico en J, u y la longitud de x. 

 `SALIDA_BANDAS.md`, `lean/VentanaBandas.lean`, `lean/IntervaloVisita.lean`, `lean/PrecioLibre.lean`, `control/formalSalidas.py`, `evidencia/salidas/axiomas.txt` 

## F4-269 · medido 

 ¿Cuántos de los mínimos binarios abiertos tienen alguna visita de banda ya en 389? 

 Entre las 6142 casillas binarias abiertas de los mínimos, en 16 se halla una visita a alguna banda de índice positivo en la fecha 389. En las demás no se detecta ninguna. Los primeros índices positivos observados son 1, 2, 3 y 4. 

 `SALIDA_BANDAS.md`, `control/ventanaBandas.py`, `evidencia/salidas/ventanas.csv` 

## F4-268 · demostrado 

 ¿Qué visitas a las bandas son posibles justo después de 00 o 01? 

 A fecha j+n y peso w+n+1, con Z par y 3^(n+2) divisor de Z+1, bajo (1) de Salida de bandas, tras 0a todas las bandas de índice positivo están libres. Hay pase directo si y sólo si antes había D o el auxiliar seleccionado por a. Para los inicios de F4-258 bastan 264 unos antes de la salida, a precisión u≤16. 

 `SALIDA_BANDAS.md`, `lean/DosBits.lean`, `lean/SalidaBandas.lean`, `lean/FrentePositivo.lean`, `control/formalSalidas.py`, `evidencia/salidas/axiomas.txt` 

## F4-267 · medido 

 ¿Qué lado falta en cada casilla abierta tras una racha larga? 

 En la cola de 416 unos de F4-258 al nivel 14, para 4695 de las 5426 casillas abiertas faltan ambos auxiliares, para 729 sólo el derecho y para 2 sólo el izquierdo, siempre con ausencia directa. 

 `SALIDA_BANDAS.md`, `evidencia/racha/perfilRacha.csv`, `FIN_DE_RACHA.md` 

## F4-266 · demostrado 

 ¿Existe un árbol grande que evite simultáneamente el cierre a cualquier precisión en los 6800 padres? 

 Para todo ε positivo existe B≥2 y un conjunto de tritos de v de medida al menos 1−ε en x=a_r+2^16 3^B v, con un mismo árbol de paridades tras 16 en los 6800 padres sin cierre D o L y R a ninguna precisión. En cada nodo hay del orden de 2^(βm)/(1+m)^(3/2) continuaciones de longitud m y dimensión de Hausdorff β=H₂(log₃2). A B=373 basta excluir menos de 0,0024. En la versión de precisión fija u=B no hace falta excluir tritos. 

 `ARBOL_COMUN.md`, `control/comunTernario.py`, `control/comprobarComun.sh`, `COSTE_RESERVA.md`, `evidencia/cotas.csv`, `evidencia/centros.csv`, `evidencia/precios28.csv`, `evidencia/118.csv`, `ESPERA_LIBRE.md` 

## F4-265 · demostrado 

 ¿Cómo recuperar la ausencia de pases a todas las bandas en muchos extremos simultáneos? 

 Para una lista finita de prefijos a la misma fecha con ganancia mayor que uno, dados b y η positiva, hay una preparación común y al menos c N_m palabras por cada m grande que llevan las bandas libres a bandas libres incluso al añadir cualquier bloque de hasta b bits. Basta una sola exclusión de tritos de medida a lo sumo η. A precisión fija no hay exclusión. 

 `ARBOL_COMUN.md`, `lean/CorteComun.lean`, `VENTAJAS.md`, `ESPERA_LIBRE.md`, `evidencia/comun/axiomas.txt` 

## F4-264 · demostrado 

 ¿Se pueden elegir muchas palabras que controlen las inversiones sobre todos los desplazamientos diádicos? 

 Fijada una cota para el bloque final arbitrario, en cada longitud m grande se seleccionan al menos c N_m palabras críticas. Sobre cada destino desplazado por 2^E y μ entre 1 y 2^E se limita la ganancia hasta s impares por 2^(h+E) y el aditivo al llegar al impar s en m+j−E pasos por 2^E Q(6/5)^max(j,0), con c,h,Q independientes de m,E,j. 

 `ARBOL_COMUN.md`, `lean/CorteComun.lean`, `lean/Diadica.lean`, `control/formalComun.py`, `evidencia/comun/axiomas.txt`, `ATOMOS.md` 

## F4-263 · medido 

 ¿Cómo controlar el sumando aditivo cuando se alarga el corte del visitante? 

 Coinciden los recuentos y las sumas de potencias hasta el orden siete del numerador aditivo en 412 combinaciones de longitud, desplazamiento y reloj, 369 no vacías. En 142 se contrasta también palabra a palabra. A m=373 la mayor media del cuadrado normalizado está entre 858,558236 y 858,558237. 

 `ARBOL_COMUN.md`, `control/momentoDirecto.py`, `control/momentoInverso.py`, `control/momentosAltos.py`, `evidencia/comun/momentos.csv`, `evidencia/comun/altos.csv`, `evidencia/comun/resumen.csv` 

## F4-262 · medido 

 ¿Cuántas casillas de 373 bits garantiza mantener abiertas la regla de los ceros separados? 

 La regla de F4-261 da en cada uno de los 6800 padres al menos 87331653035512793 casillas binarias y 3205755530514 mixtas de nivel 14 sin cierre D o L y R por ningún árbol binario finito a su precisión respectiva. En los cinco de peso 16 da 1625851179247940219497 y 3377994771206347. 

 `CEROS_AISLADOS.md`, `control/renovacionAislada.py`, `control/palabrasAisladas.py`, `control/bordesAislados.py`, `control/comprobarAisladas.sh`, `evidencia/aisladas/resumen.csv`, `evidencia/aisladas/grupos.csv`, `evidencia/aisladas/bordes.csv` 

## F4-261 · demostrado 

 ¿Cuándo conserva un cero las bandas sin pase del prefijo? 

 A fecha j+n con peso w+n, 2^j≤3^w, n>0, si Z es par, 3^n divide Z+1, 3^u<2^(u+c+1), j+c≤w+s, s≥1 y 2^(n+s)<3^n, la ausencia de pase a todas las bandas I_h(Z) se conserva al leer el cero. En los impares basta que la ganancia antes del paso supere 1. 

 `CEROS_AISLADOS.md`, `lean/CeroAislado.lean`, `lean/FrentePositivo.lean`, `lean/BandasLibres.lean`, `lean/Diadica.lean`, `control/formalAisladas.py`, `evidencia/aisladas/axiomas.txt` 

## F4-260 · medido 

 ¿Qué separación inicial entre ceros ensayar en las cinco cabeceras de peso 16? 

 Para 14 tritos en los cinco padres de peso 16, la prueba de precio sobre pares usa un descuento inicial de 16 unos. La separación inicial calculada permite un cero inmediato y exige 18 unos nuevos antes del segundo. 

 `CEROS_AISLADOS.md`, `control/palabrasAisladas.py`, `evidencia/aisladas/grupos.csv` 

## F4-259 · medido 

 ¿Qué nuevas visitas de F4-258 mejoran el saldo de los 6800 padres? 

 Las familias binarias de 248511 y 423151 añaden 10 casillas binarias y 42244141 mixtas de nivel 14 tras F4-255. Mejoran diez padres sin modificar los extremos de peor cobertura. 

 `FIN_DE_RACHA.md`, `lean/DosCierres.lean`, `control/saldoRacha.py`, `control/contrastarRacha.py`, `control/comprobarRacha.sh`, `evidencia/racha/saldoRacha.csv`, `evidencia/racha/unionRacha.csv`, `evidencia/racha/detalle.sha256`, `evidencia/racha/axiomas.txt` 

## F4-258 · medido 

 ¿Cuántas casillas de mínimos admiten cierre por algún árbol binario finito de las tres visitas? 

 En el mismo corte de 373 bits, admiten cierre por D o por L y R con árbol binario finito 658 de las 6800 casillas de mínimos en binario y 1374 en el nivel 14. Sin extender el corte se obtenían 657 y 1373. La adición en cada nivel es 248511. 

 `FIN_DE_RACHA.md`, `control/perfilRacha.py`, `control/prolongarVisitas.py`, `control/separarVisitas.py`, `control/comprobarRacha.sh`, `evidencia/racha/clasesRacha.csv`, `evidencia/racha/visitas.sha256`, `evidencia/racha/perfilRacha.csv` 

## F4-257 · demostrado 

 ¿Cuándo obliga una gran potencia de tres del destino más uno a que el visitante termine por impar? 

 Si T^k y+1 es múltiplo de 3^k, el último bit del visitante es cero y hay a lo sumo s ceros, entonces k<q+s siempre que 2^(6(q+s))(2q+1)<64·3^(6q). Para s=153 sirve q=263. Con u≤16 y j=389, w≥246 o j=390, w≥247, cada pase a D, L o R permanece fijo después de 416 unos. 

 `FIN_DE_RACHA.md`, `lean/UltimoImpar.lean`, `lean/PrecioLibre.lean`, `lean/FinDeRacha.lean`, `control/formalRacha.py`, `evidencia/racha/axiomas.txt` 

## F4-256 · medido 

 ¿Qué cambia al prolongar por 416 unos las casillas de los 6800 mínimos con signo? 

 En las visitas D o L y R juntas, con peso del visitante a lo sumo el de la fila más 2+b, el primer nivel de cierre entre 0 y 14 cambia sólo en 138399 y 248511 al prolongar los 389 bits por 416 unos. 

 `FIN_DE_RACHA.md`, `control/prolongarVisitas.py`, `evidencia/racha/visitas.sha256`, `evidencia/racha/perfilRacha.csv` 

## F4-255 · medido 

 ¿Qué queda al trasladar los tres destinos a 34 en la cabecera 65535? 

 En 373 bits el peor de los 6800 padres supera el 99,999952635252 %, y al cruzar con 14 cifras ternarias el 99,999955502776 %. El primer peor es 65535 en binario y 262143 en mixto. Los cinco de peso 16 mejoran en los quince niveles. La media mixta supera el 99,999996197611 %. 

 `CORTE_TERNARIO.md`, `control/corteVecino.cpp`, `control/firmasCorte.cpp`, `control/semillasCorte.cpp`, `control/bandasCorte.cpp`, `control/columnasCorte.cpp`, `control/contrasteCorte.cpp`, `control/unirCorte.py`, `control/comprobarCorte.sh`, `evidencia/corte34/v34a.sha256`, `evidencia/corte34/clases34.sha256`, `evidencia/corte34/firmas34.sha256`, `evidencia/corte34/ternA34.sha256`, `evidencia/corte34/corte.csv`, `evidencia/corte34/union.csv`, `evidencia/corte34/detalle.sha256` 

## F4-254 · demostrado 

 ¿Cuánto puede apartarse la semilla de la potencia de dos correspondiente? 

 Para un prefijo alto hasta j, peso W, y un destino D, L o R de peso efectivo v, al invertir hasta gastar v impares sin pendiente inferior a 1, toda semilla a fecha j+e vale 2^e x+h con −2^e(v+6)≤3h≤2^e(W+2). Si se mejora la pendiente en a lo sumo 16 impares adicionales entonces e≤9. 

 `CORTE_TERNARIO.md`, `lean/BandaSemilla.lean`, `lean/UnSigno.lean`, `control/formalCorte.py`, `evidencia/corte34/axiomas.txt` 

## F4-253 · medido 

 ¿Cuántos traslados distintos requiere cambiar a la fecha 31 en los cinco padres de peso 16? 

 En 31, 14793 prefijos admiten alguna continuación de F4-241. Bastan 3538 ternas de listas y 968 traslaciones distintas al gastar el peso efectivo. El mínimo mixto pasa a 262143 y supera el 99,999955499132 %. 

 `CORTE_TERNARIO.md`, `control/firmasCorte.cpp`, `control/corteVecino.cpp`, `control/unirCorte.py`, `evidencia/corte34/v31a.sha256`, `evidencia/corte34/clases31.sha256`, `evidencia/corte34/firmas31.sha256`, `evidencia/corte34/ternA31.sha256`, `evidencia/corte34/union31.csv` 

## F4-252 · medido 

 ¿Qué ganan frente a F4-241 las doce visitas fuera del recuadro de F4-226? 

 Las nueve visitas binarias mejoran 45 padres y las tres ternarias añaden tres padres al nivel 14. Los dos mínimos de cobertura de F4-241 se mantienen. Coinciden los 3070548 conteos reutilizables en la fila de 68. 

 `CORTE_TERNARIO.md`, `control/saldoIntervalo.py`, `control/citasPuerto.py`, `control/puertoSigno.cpp`, `control/consulta68.cpp`, `control/unSigno.cpp`, `control/palabrasSigno.cpp`, `control/comprobarCorte.sh`, `evidencia/corte34/tabla68A.sha256`, `evidencia/corte34/pLargas.sha256`, `evidencia/corte34/pFichas.csv.sha256`, `evidencia/corte34/respuestaPA.sha256`, `evidencia/corte34/respuestas251.sha256`, `evidencia/saldoIntervalo.csv`, `evidencia/unionIntervalo.csv` 

## F4-251 · medido 

 ¿Cuántos de los 6800 mínimos reciben un socio afín hasta 389 si se quita la restricción de 49 pasos? 

 Con W impares del origen a fecha 389, el presupuesto P=W+2+b da 644 visitas para b=0 y 1361 para b=14. Frente a las 635 y 1349 de F4-226 se obtienen doce familias adicionales, nueve binarias y tres de 9, 12 y 14 tritos. 

 `INTERVALO_VISITA.md`, `control/intervaloVisita.py`, `control/potenciasVisita.py`, `control/contrastarIntervalo.py`, `control/formalIntervalo.py`, `control/comprobarIntervalo.sh`, `lean/IntervaloVisita.lean`, `lean/AvisoPrevio.lean`, `evidencia/intervaloAxiomas.txt`, `evidencia/visitasCompletas.csv`, `evidencia/sociosCompletos.csv` 

## F4-250 · demostrado 

 ¿Se puede decidir toda visita a Z por un menor de x con a lo sumo P impares? 

 Para Z≥x≥1 y P≥0, si hay un visitante, existe uno impar y<x con 2x≤3y+1, p≤l<2p, 1≤p≤P y y+1/3≤2^l Z/3^p≤y+p/3, donde p es su peso a fecha l. Si p<x+3 queda a lo sumo un reloj por peso. La búsqueda es polinómica en el valor de P y en las longitudes binarias de x y Z. 

 `INTERVALO_VISITA.md`, `lean/IntervaloVisita.lean`, `lean/FranjaPalabras.lean`, `control/formalIntervalo.py`, `evidencia/intervaloAxiomas.txt` 

## F4-249 · medido 

 ¿Cuántos candidatos deja la ventana en las excepciones pequeñas? 

 Para 1≤x≤128, 1≤Z≤256 y 0≤P≤9 las ventanas devuelven el mismo testigo, o su ausencia, que recorrer todos los menores de x hasta el límite grosero. Se cotejan 327680 triples en tres tamaños de bloque. 

 `INTERVALO_VISITA.md`, `control/contrastarIntervalo.py`, `control/intervaloVisita.py`, `control/comprobarIntervalo.sh` 

## F4-248 · demostrado 

 ¿Se puede superar toda potencia fija de ahorro logarítmico con esta reducción? 

 Sea A la entropía natural de log₃ 2 y C=3(π²(log₂ 3−1)A²/8)^(1/3). Bajo 2^h, la longitud de un tramo de sitios distintos y la suma de los períodos primitivos de ciclos completos quedan acotadas por exp(Ah−C h^(1/3)+O(h^(1/6)√ln h)). 

 `FRANJA_ALTURA.md`, `lean/FranjaTramo.lean`, `lean/FranjaVisitas.lean`, `control/franjaA.py`, `control/franjaB.py`, `evidencia/franjas.csv` 

## F4-247 · medido 

 ¿Cuánto se reduce el techo numérico de C176 en el mismo dominio? 

 Se cotejan 2172 filas para 28 techos de 1 a 1024 bits. En 389, 512 y 1024 bits las cotas de C176 para tramos superan respectivamente 3,680, 3,698 y 13,691 veces las nuevas. El núcleo comprueba además las cotas de tramos y de la unión de ciclos para 32 y 64 bits. 

 `FRANJA_ALTURA.md`, `control/franjaA.py`, `control/franjaB.py`, `control/comprobarFranja.sh`, `control/formalFranja.py`, `evidencia/franjas.csv`, `evidencia/capasFranja.csv`, `evidencia/franjaAxiomas.txt` 

## F4-246 · demostrado 

 ¿Vale la misma reducción para tramos y para la suma de períodos? 

 En un conjunto E de positivos bajo 2^h, conservar flechas inyectivas internas salvo b orígenes. Si V(H) cuenta los puntos bajo 2^H, para 1≤d≤k≤H≤h se tiene V(H)≤H(b+V(H−k))+V(H−d)+la suma de palabras de las k capas de (3). Se admite b=1 para un tramo y b=0 para la unión de ciclos. 

 `FRANJA_ALTURA.md`, `lean/FranjaVisitas.lean`, `lean/FranjaPalabras.lean`, `lean/FranjaTramo.lean`, `control/formalFranja.py`, `evidencia/franjaAxiomas.txt` 

## F4-245 · medido 

 ¿Mejora la cota finita al separar los inicios por altura de salida y por posibles caídas? 

 En el ensayo para tramos de sitios distintos menores que 2^389 se obtiene una cota más de tres veces menor que la de C176 con su elección de peso. 

 `FRANJA_ALTURA.md`, `control/franjaA.py`, `evidencia/franjas.csv`, `evidencia/capasFranja.csv` 

## F4-244 · medido 

 ¿Pueden los cuatro controles con hasta 16 impares internos ganar el siguiente nueve a fuerza de avanzar el reloj? 

 En el padre 327679, con las retiradas de F4-238 y los cuatro controles estrictos desde 16 con k≤16 y k+1≤17, más de 121,048569 casillas por mil millones en 373 bits y 113,915389 al cruzar con 14 tritos admiten prolongaciones a cualquier fecha finita. Ese filtro no puede dejar menos de 100 por mil millones. 

 `RESERVA_SIGNO.md`, `control/cotaSigno.py`, `control/unSigno.cpp`, `control/palabrasSigno.cpp`, `lean/ReservaSigno.lean`, `evidencia/ramas/reserva.csv`, `evidencia/derecha.csv`, `evidencia/avisos.csv`, `control/comprobarRamas.sh` 

## F4-243 · demostrado 

 ¿Esa concesión sirve simultáneamente para todas las cifras superiores y admite colas de largo arbitrario? 

 En destinos congruentes módulo 3^m se puede copiar una inversión de hasta m+a impares hasta gastar m, perdiendo a lo sumo 2902a de precio. Si no se gasta m no hay pérdida. Con 16 impares, o 17 en las filas ampliadas, desde S>68000 se puede limpiar el aviso y seguir 110 indefinidamente. Cada tramo finito se realiza en la casilla de paso 2^j por un impar. 

 `RESERVA_SIGNO.md`, `lean/ReservaSigno.lean`, `control/formalSigno.py`, `evidencia/ramas/axiomas.txt`, `control/comprobarRamas.sh` 

## F4-242 · medido 

 ¿Sigue habiendo un resto apreciable si cinco tritos desconocidos se adjudican siempre al mejor visitante? 

 El ensayo a once tritos internos, concediendo cinco impares más al agotar la precisión, deja más de 138,709912 prefijos por mil millones en la cabecera 65535 antes de restar las parejas. Se incluye una consulta hasta margen 68000. 

 `RESERVA_SIGNO.md`, `control/unSigno.cpp`, `evidencia/ramas/reserva.csv`, `control/comprobarRamas.sh` 

## F4-241 · medido 

 ¿Cuánto deja abierto la inversión con k=min(13,max(10,w−58)) en cada padre? 

 Mejoran los 6800 padres en cada nivel respecto de F4-238. La cobertura en los mismos 373 bits supera el 99,999952634852 % por padre. Con 14 tritos adicionales de t supera el 99,999955425997 % y la media el 99,999996197556 %. 

 `TRES_ESTADOS.md`, `control/unSigno.cpp`, `control/palabrasSigno.cpp`, `control/repartirRamas.py`, `control/cruceRamas.py`, `control/contrastarRamas.py`, `evidencia/ramas/10/respuestas.sha256`, `evidencia/ramas/13/respuestas.sha256`, `evidencia/ramas/13/ramasBinarias.csv`, `evidencia/ramas/13/ramasMixtas.csv`, `evidencia/ramas/13/unionRamas.csv`, `evidencia/ramas/13/porRama14.sha256`, `control/comprobarRamas.sh` 

## F4-240 · demostrado 

 ¿Qué comparación garantiza una visita al aumentar el número de impares inversos sin cambiar la frontera? 

 Sea x≥65536 y j≤392. En cada una de las cuatro filas de altura con los requisitos de paridad y signo correspondientes, la ventaja estricta 7863(p−w−g)+4961(j+e−l)>0 con p≤14 y l≤393 garantiza socio. La condensación del aviso es compatible con la transición de diez estados en toda ficha coherente viva. 

 `TRES_ESTADOS.md`, `lean/PrecioSigno.lean`, `lean/UnSigno.lean`, `lean/CondensarSigno.lean`, `control/formalSigno.py`, `evidencia/ramas/axiomas.txt`, `control/comprobarRamas.sh` 

## F4-239 · medido 

 ¿Se puede desprender el autómata del vecino sin perder las prohibiciones de signo? 

 Para los cinco padres de cabecera 65535 coinciden a fecha 68 las 652007 multiplicidades no nulas por peso, sitio módulo 59049 y marca condensada tras las retiradas de F4-229. Suman 696397475836692 prefijos. 

 `TRES_ESTADOS.md`, `control/puente68.cpp`, `control/puenteSeparado.cpp`, `control/saldoVueltaA.cpp`, `evidencia/ramas/puente68.sha256`, `lean/CondensarSigno.lean`, `control/comprobarRamas.sh` 

## F4-238 · medido 

 ¿Cuánto se gana con esas columnas en el módulo fijo de F4-229? 

 A 14 tritos de t y 373 bits mejoran 6795 padres y la media supera el 99,999996178523 %. La cobertura mínima sigue por encima del 99,999955220248 % con el mismo resto máximo. En el módulo binario se conserva la cuenta de F4-229. 

 `UN_SIGNO.md`, `control/cruceRamas.py`, `control/repartirRamas.py`, `control/contrastarRamas.py`, `control/consultasAltura.cpp`, `evidencia/ramas/10/ramasBinarias.csv`, `evidencia/ramas/10/ramasMixtas.csv`, `evidencia/ramas/10/unionRamas.csv`, `evidencia/ramas/10/porRama14.sha256`, `control/comprobarRamas.sh` 

## F4-237 · medido 

 ¿Se pueden clasificar conjuntamente las tres visitas del sitio 16 de cada padre a 14 cifras ternarias? 

 Se cotejan las máscaras por clase en los quince niveles de 0 a 14 tritos para los 6800 padres y en 36 restricciones de las 21 columnas adicionales. Las visitas directas a 14 superan en cada padre nueve copias de las de 12. 

 `UN_SIGNO.md`, `control/contarRamas.cpp`, `control/semillasRamas.cpp`, `control/progresionRamas.cpp`, `evidencia/ramas/columnas.sha256`, `control/comprobarRamas.sh` 

## F4-236 · demostrado 

 ¿El mismo bit selecciona un destino útil para las dos salidas en toda unidad módulo tres? 

 Para Z positivo con resto a no nulo módulo 3, sea i la primera fecha con resto 1. Existe una única elección de i y de la paridad allí leída. En i+1 se reúnen Z y la parte entera de Z/3 si el bit es 0, o Z y 3Z+a si es 1. Si llega un visitante menor del origen a cada destino se tiene socio. 

 `UN_SIGNO.md`, `lean/UnSigno.lean`, `control/formalSigno.py`, `evidencia/ramas/axiomas.txt`, `control/comprobarRamas.sh` 

## F4-235 · medido 

 ¿Cuántas cabeceras llevan ya un visitante a la izquierda de su sitio 16 sin pedir tritos adicionales? 

 En 610 de las 1360 cabeceras se obtiene un visitante de la parte entera de T^16(x)/3 con a lo más w_16−1 impares, plazo hasta 16 y pendiente a lo más uno. Se incluyen los 362 avisos de F4-228. 

 `UN_SIGNO.md`, `control/izquierdaInicial.py`, `evidencia/ramas/izquierdaInicial.csv`, `control/comprobarRamas.sh` 

## F4-234 · demostrado 

 ¿La selección de bits produce familias verificables dentro de las dos casillas de cada mínimo? 

 Para las 6800 filas de F4-224 se comprueban sendas progresiones en la casilla binaria y en la mixta con catorce tritos donde el origen se reúne con su vecino inferior a igual peso antes o en 389+155. Lean acredita los dos levantamientos fila por fila. 

 `HORMIGAS.md`, `lean/HormigasMuestra.lean`, `control/vecinoForzado.py`, `control/formalMuestra.py`, `evidencia/vecinosForzados.csv`, `evidencia/vecinosForzados.txt`, `evidencia/muestraAxiomas.txt`, `control/comprobarHormigas.sh` 

## F4-233 · demostrado 

 ¿Se puede prescribir el vecino x−1 después de cualquier prefijo de 389 bits? 

 Para x>1 y paso impar positivo a existe un l≤2035 y 0≤r<2^l tal que x+2^389 a(r+2^l q) y su vecino inferior se reúnen con igual peso en 389+l para todo q natural. Para x congruente con 65535 módulo 65536 bastan 1968 bits adicionales. 

 `HORMIGAS.md`, `lean/HormigasTorre.lean`, `lean/HormigasCasilla.lean`, `control/formalHormigas.py`, `evidencia/hormigasAxiomas.txt`, `control/vecinoForzado.py` 

## F4-232 · demostrado 

 ¿Qué intervalo completo de distancias admite primera reunión como máximo en un plazo dado? 

 Si 3^n |y−x|^5≤32^n y a es impar positivo, existe 0≤r<2^(n+10) tal que todos los pares positivos x+a(r+2^(n+10)q), y+a(r+2^(n+10)q) se reúnen en n+10 con igual peso para q natural. 

 `HORMIGAS.md`, `lean/HormigasCota.lean`, `lean/HormigasPaso.lean`, `lean/MascaraSaltos.lean`, `lean/HormigasLectura.lean`, `lean/HormigasRemate.lean`, `control/formalHormigas.py`, `evidencia/hormigasAxiomas.txt`, `control/comprobarHormigas.sh` 

## F4-231 · medido 

 ¿Bastan tablas locales con razones 1/5 y 3/16 y qué estados tienen remate en 23? 

 Se verifica la desigualdad de un paso de Hormigas en 1835008 casos para 1/5 y 27262976 para 3/16. El recuadro final de 719781 estados admite reunión equilibrada en 23 pasos. 

 `HORMIGAS.md`, `control/reglaHormigas.cpp`, `control/finalHormigas.cpp`, `control/cotejarHormigas.py`, `evidencia/reglaHormigas.txt`, `control/comprobarHormigas.sh` 

## F4-230 · medido 

 ¿Se pueden elegir las paridades de una pareja con una tabla de tamaño fijo? 

 En el ensayo con desnivel hasta 3 y cinco bits de la constante, las 128 filas se estabilizan en la pasada 29 con presupuesto 1/4. 

 `HORMIGAS.md`, `control/reglaHormigas.cpp`, `evidencia/reglaHormigas.txt` 

## F4-229 · medido 

 ¿Cuál es la ganancia neta en los mismos módulos después de F4-228? 

 Mejoran 630 padres en 373 bits y 649 al cruzar con 14 tritos. La cobertura supera en cada padre el 99,999952416219 % y el 99,999955220248 % respectivamente. La media mixta supera el 99,999996164717 %. 

 `AVISO_PREVIO.md`, `control/inicioDesdeCero.py`, `control/consultasAltura.cpp`, `evidencia/avisos.csv`, `evidencia/sociosMinimos.csv`, `evidencia/visitasMixtas.csv`, `evidencia/unionAvisos.csv`, `control/comprobarGiro.sh` 

## F4-228 · demostrado 

 ¿Qué condiciones anteriores a 16 y qué parejas concretas pueden levantarse? 

 Se certifican en Lean 362 cabeceras con aviso contra la salida 00 que llega activo al corte 16 y 151 parejas de progresiones con visitante positivo menor. De las parejas, 130 se trasladan a la cabecera binaria y 21 usan cifras ternarias. 

 `AVISO_PREVIO.md`, `lean/AvisoPrevio.lean`, `control/formalAvisos.py`, `evidencia/sociosMinimos.csv`, `evidencia/avAxiomas.txt`, `control/comprobarGiro.sh` 

## F4-227 · medido 

 ¿Por qué unas pocas citas aparecieron inmediatamente después de 16? 

 Seis citas binarias nuevas de F4-226 ocurren en 17, 18 o 19 en las cabeceras 18203, 50971 y 12135. Una racha iniciada antes de 16 termina con salida 00. 

 `AVISO_PREVIO.md`, `control/inicioDesdeCero.py`, `evidencia/visitas49.csv` 

## F4-226 · medido 

 ¿Cuántos mínimos de F4-224 tienen visitante menor con relojes hasta 389 y 49? 

 Entre los 6800 representantes se hallan 1404 con alguna visita de un positivo menor a esas profundidades. Se acreditan 635 con las condiciones de levantamiento binario y 1349 con las de catorce tritos. Los nuevos respecto de F4-222 son 130 y 135. 

 `AVISO_PREVIO.md`, `control/visitasMinimas.cpp`, `control/contrastarVisitas.cpp`, `control/leerVisitas.py`, `evidencia/visitas49.csv`, `evidencia/visitas49.txt`, `control/comprobarGiro.sh` 

## F4-225 · demostrado 

 ¿Cuál es la primera precisión en que ya cambiaron los 6800 mínimos de K=373? 

 Para los 6800 representantes de F4-224 Lean comprueba la fecha de rechazo y de primera caída entre 390 y 688 y el levantamiento respectivo. Con la minimalidad de F4-224, K=672 es el primer corte en que todos los m_r(K) superan m_r(373). 

 `GIRO_MINIMO.md`, `lean/GiroMinimo.lean`, `control/formalGiro.py`, `evidencia/giroAxiomas.txt`, `evidencia/minimos373.csv`, `control/comprobarGiro.sh` 

## F4-224 · medido 

 ¿Dónde cambia el mínimo de F4-57 en cada padre desde K=0 hasta K=373? 

 En los 6800 padres se registran 121638 mínimos por tramos, contando los iniciales. A 373 bits los extremos de t son 2036 y 888065197. Entre los últimos mínimos hay 2762 rechazos anteriores a la primera caída. 

 `GIRO_MINIMO.md`, `control/minimosGiro.cpp`, `control/contrastarGiro.cpp`, `control/leerMinimos.py`, `evidencia/cambios373.csv`, `evidencia/minimos373.csv`, `evidencia/minimos373.txt`, `control/comprobarGiro.sh` 

## F4-223 · medido 

 ¿Cómo compartir búsquedas sin alterar el orden de t? 

 Los 6800 padres tienen once tipos dados por el peso y el resto módulo tres en 16. Girar las paridades por A/3^(W+2) módulo 2^K, con A=T^16 r y W=w_16(r), recupera en el piloto m_212383(373)=98293300. 

 `GIRO_MINIMO.md`, `control/minimosGiro.cpp`, `evidencia/minimos373.csv` 

## F4-222 · medido 

 ¿Qué queda tras restar únicamente las continuaciones todavía abiertas de los cinco padres? 

 Se recupera más del 0,08952 % del resto de F4-218 en cada padre de peso 16. En los 6800 padres la cobertura mínima supera el 99,999952416219 % en 373 bits y el 99,999955220248 % con 14 tritos adicionales. 

 `VUELTA_VECINA.md`, `control/saldoVueltaA.cpp`, `control/saldoVueltaB.cpp`, `control/unirVueltas.py`, `evidencia/vueltas49.csv`, `evidencia/unionVueltas.csv`, `control/comprobarGiro.sh` 

## F4-221 · medido 

 ¿Cuántos prefijos recuperan un vecino de la lista desde 35 hasta 49? 

 En la cabecera 65535 quedan 113597 prefijos candidatos en 34. Al buscar las primeras citas nuevas entre 35 y 49 con los ocho vecinos de F4-220 se obtienen 5162173 prefijos disjuntos de longitudes variables. 

 `VUELTA_VECINA.md`, `control/vueltaA.cpp`, `control/vueltaB.cpp`, `evidencia/vueltas49.sha256`, `control/comprobarGiro.sh` 

## F4-220 · demostrado 

 ¿Cómo se levanta la primera cita y qué exponentes de la racha es suficiente examinar? 

 Todo x=21001404415+2^35 q, q natural, tiene primera igualdad con x−1 en 35, con peso común 23. En una racha inicial de al menos 16 unos basta examinar los e impares de 1 a 15 entre los socios positivos x+1−2^e con 1≤e≤16, permitiendo la salida de x−1. 

 `VUELTA_VECINA.md`, `lean/VueltaVecina.lean`, `control/formalGiro.py`, `evidencia/giroAxiomas.txt` 

## F4-219 · medido 

 ¿Puede volver un vecino que se salió de la tabla de 90 estados? 

 En la cabecera 65535 el origen 21001404415 y su vecino inferior se reúnen por primera vez en 35 con peso 23. La tabla pierde la pareja al llegar al estado (−4,−2). 

 `VUELTA_VECINA.md`, `lean/VueltaVecina.lean`, `lean/TablaVecino.lean` 

## F4-218 · medido 

 ¿Qué queda en cada padre después de combinar la altura, la salida y las igualdades del paso 34? 

 En cada uno de los 6800 padres se garantiza un socio positivo menor para todos los miembros de más del 99,99995237 % de las casillas de 373 bits. Al cruzar con 14 cifras ternarias de t se supera el 99,99995518 % en cada padre y el 99,99999614 % en media uniforme de padres. 

 `IGUALES.md`, `control/unirCierre.py`, `control/comprobarCierre.sh`, `control/cierreAltura.cpp`, `control/cotejarCierre.cpp`, `evidencia/extremosAltura.csv`, `evidencia/saldo34.csv`, `evidencia/unionCierre.csv` 

## F4-217 · medido 

 ¿Cuántos prefijos admiten un socio de igual peso y fecha al paso 34? 

 Entre 85906436 representantes de las 1360 cabeceras que pasan las pruebas indicadas antes del corte de 34, 433896 coinciden con un representante menor a peso y fecha iguales. Los dos archivos de mínimos por origen son idénticos. 

 `IGUALES.md`, `control/iguales34.cpp`, `control/dosMitades34.cpp`, `evidencia/pares34.sha256` 

## F4-216 · demostrado 

 ¿Se decide la existencia de un socio de igual peso y fecha sin conocer todos los bits del origen? 

 Para x=a+2^j u e y=b+2^j v con representantes a,b, coincidir en T^j y en peso equivale a que coincidan los representantes y u=v. Existe socio positivo menor de esa clase exactamente cuando existe para a, y entonces x−y<2^(j−w_j(x)). 

 `IGUALES.md`, `lean/EncuentroDeIguales.lean`, `lean/Precision.lean`, `evidencia/salidasEnunciados.txt` 

## F4-215 · demostrado 

 ¿Cuánta ambigüedad persiste bajo los controles una vez que se admite una casilla? 

 Para cada casilla binaria que supera F4-214, el número de continuaciones de n bits con alguna prolongación indefinida del filtro es de orden 2^(H₂(ρ)n)/(1+n)^(3/2), ρ=4961/7863. Las ramas admisibles tienen dimensión 2-ádica H₂(ρ) y medida nula en esa dimensión. 

 `CONTINUACIONES.md`, `REGRESOS.md`, `lean/SeguirAltura.lean`, `evidencia/salidasAltura.csv` 

## F4-214 · medido 

 ¿Qué estados a fecha 389 admiten continuación indefinida bajo estas pruebas? 

 En 5117580 estados de peso 246 a 258, resto unidad módulo 3^10 y diez indicadores, 4411356 superan la consulta de tres bits de F4-214. Son exactamente los que admiten un camino hasta margen 14 sin avisos a más tardar en 429. Los pesos mayores se saturan en 258 para esta decisión. 

 `CONTINUACIONES.md`, `control/cierreAltura.cpp`, `control/cotejarCierre.cpp`, `control/alturaVecino.cpp`, `control/directoAltura.cpp`, `evidencia/salidasAltura.csv` 

## F4-213 · demostrado 

 ¿Qué partes del filtro de altura siguen siendo necesarias después de 389? 

 Si x>1 es mínimo, j≥19, y positivo llega en l≤17 con peso p a un destino V de la tabla de F4-213 y se cumple la condición de reunión indicada, entonces p+piso(4961(j+e−l)/7863)+1≤w_j(x)+g. Una petición de signo pendiente con resto 2 módulo 3 obliga a terminar la racha con 01. 

 `CONTINUACIONES.md`, `lean/PrecioDeSalida.lean`, `lean/CuatroSalidas.lean`, `lean/SeguirAltura.lean`, `evidencia/salidasAxiomas.txt`, `evidencia/salidasEnunciados.txt` 

## F4-212 · demostrado 

 ¿Cuánto pesa el visitante si los relojes difieren en a lo sumo cuatrocientos pasos? 

 Con las hipótesis de F4-210 y 0<abs(h)≤400, la comparación 2^j 3^v<2^l 3^w_j(x) vale hasta v=2·10^28 y hasta 5·10^28 si h>0. Para h=0 y v≤5·10^28 se conserva d≥0. 

 `CICLOS_Y_ENCUENTROS.md`, `lean/CuatrocientasFechas.lean`, `lean/EncuentrosDePadres.lean`, `evidencia/margenCiclos.csv` 

## F4-211 · demostrado 

 ¿Qué límite de peso conserva la comparación estricta en la banda grande? 

 Con las hipótesis de F4-210, v≤10470000000000000 y −83130157078217<h<600251839738223, el desfase no nulo fuerza 2^j 3^v<2^l 3^w_j(x). Para h=0 se tiene d≥0. 

 `CICLOS_Y_ENCUENTROS.md`, `lean/BandaDeRelojes.lean`, `lean/PendienteAbierta.lean`, `evidencia/ciclosEnunciados.txt` 

## F4-210 · demostrado 

 ¿Hay una desigualdad lineal que se mantenga para dos relojes sin cota de longitud? 

 Con SmallDescent 64 y ReturnChecks, en una reunión como en F4-206, Q=4300088629776831, P=6815479227973696, se tiene Qh−Pd<19,33+637v/10^18. En particular Qj≤P w_j(x)+19 en todo prefijo de un mínimo x>1. 

 `CICLOS_Y_ENCUENTROS.md`, `lean/EntradaAlta.lean`, `lean/PrecioAbierto.lean`, `lean/EncuentroAbierto.lean`, `control/margenCiclos.py`, `evidencia/margenCiclos.csv` 

## F4-209 · demostrado 

 ¿Cómo traducir los controles de altura de una vuelta a una fecha arbitraria de un camino abierto? 

 Con las hipótesis completas de F4-208 y un mínimo x>1, en la notación de F4-209 para a=T x, Q=4300088629776831, se tiene Q(b_j−b₀)+8w_j(a)<8334000000000000 en toda fecha j. 

 `CICLOS_Y_ENCUENTROS.md`, `lean/FechasDeControl.lean`, `lean/EntreFechas.lean`, `evidencia/margenCiclos.csv` 

## F4-208 · demostrado 

 ¿Cuánto se puede alargar el bloque de exponentes usando la cota externa de ciclos? 

 Bajo SmallDescent 64 y ReturnChecks de Banthia, F4-88 se aplica con X=2^64 y R=4300088629776831 impares. Collatz equivale a la mayoría estricta de la prueba conjunta para cada m≥X de los 6800 padres, con las fechas y el umbral de F4-208. 

 `CICLOS_Y_ENCUENTROS.md`, `lean/ConexionCiclos.lean`, `lean/BloqueDeCiclos.lean`, `control/ciclosBanthia.py`, `evidencia/ciclosAxiomas.txt`, `evidencia/ciclosEnunciados.txt`, `EXPONENTES.md` 

## F4-207 · demostrado 

 ¿Se necesita una diferencia proporcional entre las dos fechas? 

 En las condiciones de F4-206, si −83130157078217<h<600251839738223 y h≠0 se cumple 2^j 3^v<2^l 3^w_j(x). En h=0 se tiene d≥0. 

 `CICLOS_Y_ENCUENTROS.md`, `lean/PendienteCercana.lean`, `lean/PotenciasCercanas.lean`, `lean/RelojInverso.lean`, `evidencia/ciclosAxiomas.txt` 

## F4-206 · demostrado 

 ¿Qué impone el precio del primer impar en una reunión con otro origen? 

 Para un mínimo x>1 de su clase y un visitante positivo y con T^j x=T^l y, poner h=j−l, v=w_l(y), d=w_j(x)−v. Con descenso bajo 2^48 y lote A de Banthia, v≤519686666000000 implica Q₀h−P₀d≤1, donde Q₀=431166034846567 y P₀=683381996816440. 

 `CICLOS_Y_ENCUENTROS.md`, `lean/PrecioVisitante.lean`, `lean/RelojesCercanos.lean`, `control/margenCiclos.py`, `evidencia/margenCiclos.csv` 

## F4-205 · demostrado 

 ¿Qué proporción de los orígenes de desviación moderada de Winkler conserva la cota simultánea? 

 Usando el teorema 1 de Winkler, depósito 25106985, entre los impares de (1,X] cuya primera llegada a 1 tiene proporción de impares ≥0,50016 en el reloj de T, la fracción que puede fallar F4-204 es O_r(X^(−1/2000000)). 

 `RACHAS_Y_RELOJ.md`, `VISITAS_CRITICAS.md`, `PESO.md` 

## F4-204 · demostrado 

 ¿Cuántas subidas no se pueden concentrar en unas pocas rachas después del corte? 

 Para r fijo, ε>0, fuera de la excepción de F4-203 y para todo prefijo que alcance o rebase el corte sin usar 1 como entrada, P≥1,115m y LA+ΣeB_e≤(L−1+ε)P−0,64m, con las letras de F4-201 y m=techo(log₂ X) suficientemente grande. 

 `RACHAS_Y_RELOJ.md`, `lean/SumaDeRachas.lean`, `evidencia/rachasAxiomas.txt`, `evidencia/rachasEnunciados.txt`, `control/pruebasDiciembre.py`, `RACHAS_MIXTAS.md` 

## F4-203 · demostrado 

 ¿Se puede elegir un corte tardío anterior a toda visita pequeña para casi todos los impares? 

 Con m=techo(log₂ X) y r fijo, salvo O_r(X^0,9999895) impares entre 1 y X, se llega a un corte impar con log₂(T^b x+1)≤0,01m+O(1), sin bajar de 2^(0,007m), tras al menos 1,115m subidas. Hasta r rachas elegidas en el prefijo ocupan a lo sumo 26m/50000 pasos de T. 

 `RACHAS_Y_RELOJ.md`, `lean/MargenDeRachas.lean`, `lean/SumaDeRachas.lean`, `control/rachas.py`, `evidencia/rachas.csv`, `PESO.md` 

## F4-202 · demostrado 

 ¿Se obtiene la desigualdad pedida en la observación 10.3 de Cerdá? 

 Para ciclos positivos distintos del de 1 con periodo mínimo de n pasos de U, al crecer n, toda selección fija en número de rachas cumple LA+Σ_{e≥2}eB_e≤(L−1)N₁+o_r(N₁), L=log₂3, N₁ el total de pasos de valoración uno. En particular LA+2B₂≤(L−1)N₁+o_r(N₁). 

 `RACHAS_MIXTAS.md`, `control/cotejarCerda.py`, `lean/MultiplicidadCerda.lean`, `evidencia/cerda.txt`, `PRODUCTO.md` 

## F4-201 · demostrado 

 ¿Es uniforme la cuenta para rachas de cualquier exponente en un camino abierto? 

 En un prefijo de U desde x sin usar 1 como entrada, P cuenta los pasos de exponente 1. Para a lo sumo r intervalos disjuntos constantes con longitudes acumuladas A de unos y B_e de exponentes e≥2, L=log₂3, H=log₂(x+1), se cumple LA+ΣeB_e≤H+(L−1)P+o_r(H+P), incluso si los exponentes crecen. 

 `RACHAS_MIXTAS.md`, `control/rachas.py`, `evidencia/rachas.csv` 

## F4-200 · demostrado 

 ¿Cuánta parte de una órbita puede copiar tramos con extremos racionales pequeños? 

 En N pasos de T desde x, con H=log₂(x+1), marcar un número acotado de intervalos disjuntos. Si cada palabra marcada lleva un racional distinto de la entrada real a otro racional, ambos de altura logarítmica o(N+H), la longitud marcada total es ≤H+ΣG_i+o(N+H), con G_i el máximo logaritmo binario de la pendiente de un sufijo del hueco anterior. 

 `RACHAS_MIXTAS.md`, `control/rachas.py`, `evidencia/rachas.csv` 

## F4-199 · demostrado 

 ¿Qué impone la divisibilidad simultánea de los niveles y sus diferencias? 

 Para s y C fijos y R creciente, niveles enteros no nulos de módulo ≤2^(CR) divisibles por 2^f_i y diferencias 2^f_{i−1}3^t_i n_i como en F4-199 satisfacen f_s≤Σ log₂ b(n_i)+o(R), donde se retiran los factores de tres y b(0)=1. 

 `RACHAS_MIXTAS.md`, `lean/SumaDeCortes.lean`, `evidencia/rachasAxiomas.txt`, `evidencia/rachasEnunciados.txt` 

## F4-198 · demostrado 

 ¿Cómo comparar las fechas de dos bases si las diferencias se anulan o se vuelven dependientes? 

 En una lista de vectores racionales no nulos Y₀,…,Y_s, tomar diferencias sucesivas desde cero. La base I de diferencias en orden directo y la base J de niveles en orden inverso, añadiendo cada vector independiente, cumplen Σ_{j∈J} f_j ≥ f_s+Σ_{i∈I,i>0} f_{i−1} para toda lista de fechas crecientes en sentido amplio con f₀=0. 

 `RACHAS_MIXTAS.md`, `lean/SumaDeCortes.lean`, `lean/BasesPorCortes.lean`, `lean/TramosIndependientes.lean`, `lean/DobleBase.lean`, `control/rachas.py`, `evidencia/rachas.csv` 

## F4-197 · demostrado 

 ¿Pueden esos orígenes llegar a un impar elegido y compartir sus tres tiempos? 

 Bajo los insumos de F4-196 y el de total fijo de Weaver y Wren, para κ positivo suficientemente pequeño y τ impar fijo primo con tres, al menos una constante por X/(2^D 3^k) miembros de la selección satisfacen las cotas y llegan a τ. Tras perder un factor √log₂X se obtienen conjuntos de antepasados disjuntos y tres tiempos comunes de primera visita. 

 `DENSIDADES_DE_PADRES.md`, `DOS_MARCAS.md` 

## F4-196 · demostrado 

 ¿Cuánto puede aumentar la densidad de antepasados en una palabra prescrita? 

 Usando la ley de primera entrada de Weaver y las entradas de densidad indicadas en F4-196, tomar e fijo, k=piso(κ log₂X), 0<κ≤1/128, 16≤D≤k/8 y a lo sumo k/32 ceros desde a. Salvo una proporción O(exp(−√log₂X)) en la selección de F4-195 en (X,2X], la ganancia relativa de densidad de a a y es a lo sumo (3/2)^(−17k/32) exp(O_e(√log₂X)). Para patrón fijo Xd(a)=X^(κ log₂(3/2)+o(1)) y X(d(y)−d(a))=X^o(1). 

 `DENSIDADES_DE_PADRES.md`, `DOS_MARCAS.md`, `control/dosMarcas.py`, `evidencia/marcas.csv` 

## F4-195 · demostrado 

 ¿Puede fijarse además una clase ternaria previa dentro de una casilla de 373 bits? 

 Para cualquier patrón compatible de D≥16 bits de un padre y clase previa de x módulo 3^e con e≥2, fijar un bit para y=T^D x impar. La construcción de F4-195 da una subclase ternaria a=T^h x congruente con α módulo 3^k en la que todos los miembros tienen socio menor z con z+1<2^(j+2)(3/2)^(2−k)(x+1). Aquí h indica si 3 divide a x y k≥n+v+1 en la notación de la ficha. 

 `DENSIDADES_DE_PADRES.md`, `control/dosMarcas.py`, `evidencia/marcas.csv`, `DOS_MARCAS.md` 

## F4-194 · demostrado 

 ¿Cuántas palabras inversas evitan el final prescrito? 

 Con M y u de F4-193, β=T_M(−1), S≥K>longitud de M, hay hasta 2^(S−K) palabras de S bits, K unos, primer bit uno y entrada entera a β. Las que no terminan en u tienen entrada positiva y son a lo sumo piso(2^S(β+1)/3^K). 

 `DOS_MARCAS.md`, `lean/CuentaDeMarcas.lean`, `lean/SignoDeMarcas.lean`, `evidencia/marcasAxiomas.txt`, `evidencia/marcasEnunciados.txt`, `control/pruebasDiciembre.py` 

## F4-193 · demostrado 

 ¿Puede una entrada entera negativa imitar la llegada de una palabra con dos rachas largas sin copiar su final? 

 Para cualquier u con t ceros, A≥12(t+2), b≥3t, M=0 1^A 0 1^b u, toda palabra V del mismo largo con T_V(z)=T_M(−1) para algún entero negativo z termina en 0 1^b u. Las ramas son formales. 

 `DOS_MARCAS.md`, `lean/DosMarcas.lean`, `lean/PalabraTrasladada.lean`, `lean/SegundoCero.lean`, `lean/RachaDeCorte.lean`, `lean/SeparaCeros.lean`, `control/dosMarcas.py`, `evidencia/marcas.csv` 

## F4-192 · demostrado 

 ¿Cabe una cota uniforme sólo por X/a al llegar al umbral crítico? 

 Para todo k positivo hay un impar a entre 2k·3^k y 2(k+1)·3^k y k impares distintos en (a,2a) que lo alcanzan por primera vez en i pasos de Siracusa, uno para cada i=1,…,k. Cada visita usa piso((2−log₂3)i) pasos de valoración uno. Para θ≥2−log₂3 no hay cota finita uniforme en a que dependa solo de X/a y θ para la cuenta N1≤θi. 

 `FRANJA_CRITICA.md`, `lean/PrimeraFranja.lean`, `lean/FranjaCritica.lean`, `control/franjaCritica.py`, `evidencia/franjaCritica.csv`, `evidencia/criticaEnunciados.txt`, `evidencia/criticaAxiomas.txt` 

## F4-191 · demostrado 

 ¿Se pueden realizar todos los prefijos de la palabra de valoración crítica con entradas positivas? 

 Tomando s_i=techo(i log₂3), los pasos h_i=s_(i+1)−s_i valen uno o dos. Para todo k se realizan las primeras k relaciones 3x_(i+1)+1=2^h_i x_i en impares positivos con 2k·3^k<x_0<2(k+1)·3^k. 

 `FRANJA_CRITICA.md`, `lean/FranjaCritica.lean`, `control/franjaCritica.py`, `evidencia/franjaCritica.csv`, `evidencia/criticaAxiomas.txt` 

## F4-190 · demostrado 

 ¿Cuántas primeras visitas a destinos impares son escasas en valoración uno sin poner plazo? 

 Sea δ=2−log₂3. En Siracusa, para un conjunto de a lo sumo X^(249/500) destinos, los impares positivos x≤X que visitan por primera vez algún valor impar del conjunto en r pasos con N1≤δr+log₂(X)/200 son O(X^(499/500)). N1 cuenta los pasos de valoración uno. La constante es común, sin límite de tiempo ni altura intermedia. 

 `VISITAS_CRITICAS.md`, `lean/CuentaCritica.lean`, `lean/PerdidaInicial.lean`, `lean/VisitasBreves.lean`, `lean/RelojesCriticos.lean`, `lean/ColaTreinta.lean`, `control/comprobarCritica.sh`, `evidencia/criticaEnunciados.txt`, `evidencia/criticaAxiomas.txt` 

## F4-189 · demostrado 

 ¿Queda margen si terminan los bits de la ventana antes de acabar la visita? 

 En todo inicio regular de ancho m, si m≤2j y u_j≤m+500 entonces E⁺_j−u_j≥69m/10000−519. El gasto redondeado por exceso de las 19 filas deja saldo final 8744 por millón antes de tratar las salidas anticipadas. 

 `VISITAS_CRITICAS.md`, `lean/UsoVentanas.lean`, `lean/VentanaCritica.lean`, `lean/TablaCritica.lean`, `lean/TestMatriz.lean`, `lean/PotenciaDirigida.lean`, `control/ventanasCriticas.py`, `control/contrasteCritica.py`, `evidencia/ventanasCriticas.csv`, `evidencia/criticaAxiomas.txt` 

## F4-188 · demostrado 

 ¿Cuántos orígenes pueden incumplir al menos una desigualdad de ventana en los cortes hasta 19m? 

 En cualquier intervalo de 2^m naturales la fracción de orígenes que incumple la regularidad de las 21 reglas es a lo sumo 19^4 C(m+1)^5·2^(−201m/100000), en particular O(2^(−m/500)). C es una suma absoluta de las constantes de las reglas. 

 `VISITAS_CRITICAS.md`, `lean/FallosCortes.lean`, `lean/AnchoCorte.lean`, `lean/FallosVentana.lean`, `lean/PotenciaFallos.lean`, `evidencia/criticaEnunciados.txt`, `evidencia/criticaAxiomas.txt` 

## F4-187 · demostrado 

 ¿Cómo certificar desviaciones de los pares cuando sus posiciones se solapan? 

 Para las 19 filas y dos auxiliares de F4-189, con p=c′−c, la media de 2^(t(pq−E⁺_q+c u_q)) multiplicada por (17/10)^w/(27/20)^h del sufijo de h bits está acotada uniformemente en toda progresión consecutiva de longitud 2^L con q+h≤L. E⁺ incluye el par de borde. 

 `VISITAS_CRITICAS.md`, `lean/SufijoCritico.lean`, `lean/MatrizCritica.lean`, `lean/MediaSesgo.lean`, `lean/MediaMatriz.lean`, `evidencia/criticaAxiomas.txt` 

## F4-186 · demostrado 

 ¿Cómo leer las valoraciones de Siracusa en el atajo sin perder los pasos de borde? 

 Con δ=2−log₂3 y extremos impares tras j pasos de T, si r=w_j y N1 cuenta valoraciones uno en esos r pasos de Siracusa, N1−δr es E_j−u_j donde E_j cuenta los pares 00 y u_j=j−log₂(3)w_j. 

 `VISITAS_CRITICAS.md`, `lean/ParesCriticos.lean`, `lean/RelojesCriticos.lean`, `control/medirFibras.py`, `evidencia/criticaAxiomas.txt` 

## F4-185 · demostrado 

 ¿Se puede transportar una excepción sin perder una raíz en el exponente? 

 Si u_i=i−log₂(3)w_i alcanza en b el máximo hasta b y u_b≤m, la corrección de T^b respecto de 2^(−u_b)x es a lo sumo b/2. Para cada pareja fija de fecha y peso se transporta al intervalo de 2^m inicios una fracción excepcional q a escala 2^piso(m−u_b) con coste O((b+2)^2 q). 

 `PESO.md`, `lean/MaximoPerdida.lean`, `lean/AnchoCorte.lean`, `lean/FallosCortes.lean`, `control/medirFibras.py`, `evidencia/medirFibras.csv`, `evidencia/criticaAxiomas.txt` 

## F4-184 · demostrado 

 ¿Cuánta multiplicidad se admite si se conserva el peso junto con la imagen? 

 En todo subconjunto de un intervalo de 2^m enteros no negativos el número k(w,y) de inicios con peso w y destino y en m pasos cumple Σ 3^w k(w,y)^2 ≤ (1+m/2)4^m. Para destinos S_w la fracción del intervalo que llega a ellos tiene cuadrado a lo sumo (1+m/2)Σ card(S_w)/3^w. 

 `PESO.md`, `lean/FibrasPeso.lean`, `lean/CorreccionMedia.lean`, `evidencia/criticaAxiomas.txt`, `evidencia/criticaEnunciados.txt` 

## F4-183 · demostrado 

 ¿Cuánto aportan las sumas de uno sobre una palabra entera al variar el origen? 

 Para g=3^w y C=2^m T^m(x)−g x, con w impares en m pasos, en toda progresión de 2^m naturales de paso impar se cumplen Σg=4^m y 4ΣC=m4^m. 

 `PESO.md`, `lean/CorreccionMedia.lean`, `control/medirFibras.py`, `evidencia/medirFibras.csv`, `evidencia/criticaAxiomas.txt` 

## F4-182 · medido 

 ¿Hay primeras reuniones exactamente en 389 sin restricción sobre el visitante en esas dos mitades? 

 En cada mitad de la casilla elegida de cada padre, la densidad natural relativa de H=389 es al menos 704308 por millón. En la peor fila, 230491, no supera 739948 por millón. Con igual peso por fila la media está entre 856038 y 876502 por millón. 

 `LIBRE_197.md`, `control/solapa197.cpp`, `control/digitos197.cpp`, `control/cotas197.py`, `control/repaso197.py`, `evidencia/union197.csv`, `evidencia/cotas197.csv`, `evidencia/cortes197.csv`, `control/comprobarFinal.sh` 

## F4-181 · demostrado 

 ¿Cuánto puede perderse a partir de los cortes en 248 impares de longitud al menos 403? 

 En cada mitad elegida el coste conjunto en densidad de los cortes con q≥15 es menor que 0,002112. Se agrupan por los primeros trece bits del inicio impar del corte y se usa la diferencia entre las cotas 2 y 5 de la ruta final. 

 `LIBRE_197.md`, `control/cotas197.py`, `control/repaso197.py`, `ESPERA_LIBRE.md`, `RESERVA.md` 

## F4-180 · medido 

 ¿Qué plazos son los primeros posibles en el sitio 388 para esas casillas? 

 En 2723 filas el mínimo posible de L_388 es 394 y se alcanza en una clase de t módulo 9. En las otras 4077 es 397 y se alcanza en una o dos clases módulo 81. En todas las filas la primera reunión con reloj de visitante a lo sumo cinco pasos mayor se produce en 389. 

 `LIBRE_197.md`, `control/minimos197.py`, `control/ramas197.py`, `evidencia/minimos197.csv`, `evidencia/cortes197.csv` 

## F4-179 · medido 

 ¿Cómo controlar los visitantes de plazo libre en una casilla de F4-178 por padre? 

 Se corta al llegar a 248 impares inversos o al agotar el visitante. Ninguna de las 6800 filas elegidas da un menor con ganancia del corte al menos igual a la del origen. Con 248 impares y 392 a 402 pasos hay 1708192 triples de padre, desfase y desplazamiento. Coinciden uno a uno en dos recorridos. 

 `LIBRE_197.md`, `control/cortes197.cpp`, `control/preparar197.py`, `control/visitas197.cpp`, `evidencia/cortes197.csv`, `evidencia/relojes197.csv` 

## F4-178 · medido 

 ¿Cuántas casillas admiten una visita al sitio 388 en a lo sumo 388 pasos? 

 En las 27941115 casillas de F4-176 los únicos mínimos hasta 388 son 375,378,380,383,386 con 530,3230,38105,191520,874200 casillas. En las otras 26833530 se tiene L_388>388, luego la primera reunión sujeta a reloj del visitante no mayor que el del origen está en 389. 

 `CORTE_197.md`, `control/relojes197.cpp`, `control/huecos197.cpp`, `evidencia/relojes197.csv`, `control/repaso197.py`, `control/comprobarFinal.sh` 

## F4-177 · demostrado 

 ¿Qué reloj y qué tamaño se pueden garantizar antes de leer el bit 373? 

 Con las condiciones de altura y divisibilidad de F4-176 se obtiene un visitante positivo menor que x/10000 de plazo 298 en T^389 x. Para todo r positivo de peso inicial al menos 11, Lean prueba que hay una clase de 372 bits con esa propiedad para todos sus miembros. En las clases de F4-176 el mínimo L_389 es 2 si V es par y 64 si es impar. 

 `CORTE_197.md`, `lean/Corte197.lean`, `lean/Padres197.lean`, `lean/DobleDos.lean`, `control/repaso197.py`, `evidencia/finalAxiomas.txt` 

## F4-176 · medido 

 ¿Cuántas clases de 372 bits tienen peso 246 y destino V congruente con menos dos módulo 3^197 en 388? 

 Entre los 6800 padres hay 27941115 casillas de t módulo 2^372. Todos sus miembros tienen x>10^90, 3,7x<V y V+2<3,75x. No caen en ningún paso hasta 389 inclusive. 

 `CORTE_197.md`, `control/repaso197.py`, `evidencia/relojes197.csv`, `lean/Corte197.lean`, `lean/Padres197.lean` 

## F4-175 · medido 

 ¿Qué impares llegan a 2 en F con 197 impares y a lo sumo 142 pares? 

 Se obtienen 243 orígenes impares. Las cantidades para 137 a 142 pares son 2,3,5,20,52,161. No hay ruta más corta. Para 137 sirven 7296799 y 7546631. El producto sobre impares distintos reduce el censo a m≤553802658. 

 `CORTE_197.md`, `control/marcas197.cpp`, `control/bloques197.cpp`, `control/repaso197.py`, `evidencia/marcas197.csv`, `lean/Padres197.lean` 

## F4-174 · demostrado 

 ¿Se puede hacer tender a cero la razón del visitante al origen sin perder la tasa exponencial de la fecha exacta? 

 Si h tiende a infinito y h=o(j), dentro de cada padre se conserva la tasa exponencial R/2 en H=j al exigir T^j x>Ax, D>j y un visitante de plazo 3h+1 y tamaño menor que 3C_K(8/9)^h x. La cota inferior es c N_j R^(−28h)/2^j. 

 `AMBAS.md`, `FINAL_DOS.md`, `ATOMOS.md` 

## F4-173 · demostrado 

 ¿Cuántas clases de fecha j contienen un entero sin cita y cuántas pierden los dos hijos? 

 Si S_j cuenta clases de t módulo 2^(j−16) con algún miembro H>j, tanto S_j como 2S_(j−1)−S_j tienen orden N_j en cada padre. También tiene ese orden el número de clases de S_(j−1) sin hijos en S_j. 

 `AMBAS.md`, `ATOMOS.md`, `PENDIENTE.md` 

## F4-172 · demostrado 

 ¿Puede una clase binaria entera quedar cubierta al paso siguiente con primeras citas de densidad positiva en ambas mitades? 

 Para A>1 y 0<ξ,ε<1 fijos, dentro de cada padre se encuentran al menos c N_j clases de t módulo 2^(j−17) para todo j grande. Todos sus miembros se reúnen a más tardar en j sin caer hasta esa fecha, con T^j x>Ax y un visitante de reloj fijo menor que ξx. En cada mitad, fijando una reserva ternaria común, la densidad de H=j es al menos 1−ε. 

 `AMBAS.md`, `ATOMOS.md`, `FINAL_DOS.md` 

## F4-171 · demostrado 

 ¿Cuántas cifras del sitio V bastan para una misma pendiente de ambos visitantes? 

 Para h≥2 y V+2=3^(2h−1)u, la elección entre 8^h u−2^(h+2) en el par y 8^h u−5 en el impar llega a TV en 3h+1 pasos. El menor elegido es positivo y está por debajo de 3(8/9)^h(V+2). 

 `AMBAS.md`, `lean/DobleDos.lean`, `control/probarDoble.py`, `evidencia/finalAxiomas.txt` 

## F4-170 · demostrado 

 ¿Cómo entregar también un visitante cuando V es impar? 

 Si V+2=3^(3h+1)u y h,u≥1, los visitantes 2^(3h)u−1 y 2^(3h)3^(h+2)u−5 alcanzan (V−1)/3 y 3V+1 en 3h pasos. El primero si V es par y el segundo si V es impar alcanzan TV con reloj 3h+1. 

 `AMBAS.md`, `lean/AmbasDos.lean`, `control/probarDoble.py`, `evidencia/finalAxiomas.txt` 

## F4-169 · demostrado 

 ¿Cuál es el orden de la primera reunión en una fecha exacta j dentro de cada padre? 

 En cada padre la densidad natural de H=j tiene orden N_j/2^j para todo j suficientemente grande, el mismo orden que la cola de espera. Se conserva ese orden al exigir T^j x>A x, ninguna caída hasta j y un visitante de k impares consecutivos menor que ξx, para A>1 y 0<ξ<1 fijos y un mismo k elegido. 

 `ATOMOS.md`, `FINAL_DOS.md`, `ESPERA_LIBRE.md`, `DOS.md` 

## F4-168 · demostrado 

 ¿Cómo conservar una masa grande sin cita hasta V al añadir el final de longitud variable? 

 Para cada ε entre cero y uno se eligen una reserva ternaria y un prefijo comunes a los 6800 padres. Tras ellos se conservan al menos c N_m clases binarias con el final de F4-163 en cada una de las cuales la densidad de ausencia de cita hasta V es al menos 1−ε, incluso al fijar más bits. Las elecciones son independientes de k y m grandes. 

 `ATOMOS.md`, `lean/EmpateDos.lean`, `ESPERA_LIBRE.md`, `VENTAJAS.md`, `REPRESENTANTES.md`, `evidencia/finalAxiomas.txt` 

## F4-167 · demostrado 

 ¿Se pueden contar competidores del final compuesto con constantes independientes de k? 

 Se conservan al menos c N_m palabras seguidas del final de F4-163 con ganancia inversa acotada hasta el peso compuesto. Si se consume ese peso en la longitud compuesta más j pasos, la suma de cantidades de rutas es O((1+máx(j,0)) p^(−j) N_m). Los sumandos afines tienen suma O(N_m) en cada intervalo fijo de j. 

 `ATOMOS.md`, `FINAL_DOS.md`, `ESPERA_LIBRE.md` 

## F4-166 · demostrado 

 ¿Se conserva el control del cruce inverso si se permuta el residuo de lectura? 

 Con α=log₃2, p=1−α, R=α^(−α)p^(−p) y N_m=R^m/(m+1)^(3/2), de las palabras de peso techo de αm, prefijos de ganancia al menos uno y término normalizado acotado, O((1+h)p^h N_m) admiten cruce inverso de 2^h antes de superar ese peso en cualquier permutación afín fija con pendiente unidad módulo tres. 

 `ATOMOS.md`, `ESPERA_LIBRE.md`, `FINAL_DOS.md` 

## F4-165 · demostrado 

 ¿Cómo forzar la primera cita al dividir el sitio V por dos? 

 Se pueden imponer V par y 3^k divisor de V+2 con el final elegido. El visitante dado por y+1=2^k(V+2)/(2·3^k) alcanza V/2 en k pasos. Bajo la comparación estricta de tamaño y la ausencia de cita en V se obtiene la primera cita en el paso siguiente. 

 `FINAL_DOS.md`, `lean/EntregaDos.lean`, `lean/SiguienteDos.lean`, `evidencia/finalAxiomas.txt` 

## F4-164 · demostrado 

 ¿Cuántas rutas deshacen el peso del final elegido desde el mismo destino? 

 Toda ruta que deshace u=k+a impares desde V necesita al menos L=d+a pasos. A longitud L+q hay O(2^q) posibilidades, con constante absoluta. Al deshacer cada una la entrada alternativa es 2^q veces la inicial más una constante entera. 

 `FINAL_DOS.md`, `lean/ImponeDos.lean`, `lean/EmpateDos.lean`, `evidencia/finalAxiomas.txt` 

## F4-163 · demostrado 

 ¿Cómo fijar V congruente con menos dos módulo 3^k sin que crezca la ganancia al llegar a V? 

 Hay una ruta mínima de F hasta 2 con k impares y longitud d≤6k. Su ganancia tiende a cero. Para k grande se le anteponen a impares hasta obtener una ganancia entre 1 y 3/2 sin incluir 3/2, con sumando afín acotado uniformemente. 

 `FINAL_DOS.md`, `lean/GrupoDos.lean`, `HUELLAS.md`, `control/finalDos.py`, `control/avanceDos.py`, `evidencia/finalDos.csv`, `control/comprobarFinal.sh` 

## F4-162 · demostrado 

 ¿Qué cota de casillas tras 373 bits comprueba Lean con las tres cifras recuperadas? 

 Para r,t naturales y a positivo impar, sea U el número de restos de t módulo 2^373 en que algún x=r+2^16·a t mayor que 1 carece de socio positivo menor con relojes libres. Lean prueba 10^12 U<490992·2^373. La garantía en cada uno de los 6800 padres supera el 99,9999509 %. 

 `PENDIENTE.md`, `lean/MedioInverso.lean`, `lean/OrdenInverso.lean`, `lean/FondoInverso.lean`, `lean/CapaInversa.lean`, `lean/ExtremoInverso.lean`, `evidencia/inversaAxiomas.txt`, `control/comprobarInversa.sh`, `control/cuentaInversa.py`, `evidencia/tresInversa.csv` 

## F4-161 · demostrado 

 ¿Se puede reiniciar la lectura de las cifras en la fecha 68 y aprovecharla sin conocer el destino entero? 

 En la fecha 68 se inicia un registro de precisión cero. Cada impar añade una cifra ternaria hasta tres. Desde entonces las 27 rutas de RutasInversas dan un corte de peso de F4-160, incluso al final en 389. Lean verifica el alzamiento, la persistencia de todo mínimo y la identidad de la suma de continuaciones. 

 `PENDIENTE.md`, `lean/RutasInversas.lean`, `lean/RestoInverso.lean`, `lean/LecturaInversa.lean`, `lean/RamasInversas.lean`, `control/cuentaInversa.py`, `evidencia/tresInversa.csv`, `evidencia/inversaAxiomas.txt` 

## F4-160 · demostrado 

 ¿Hay un corte de peso al invertir desde cualquier fecha de un mínimo? 

 Sea x>1 mínimo de su clase por reunión, y>0, T^l y=T^j x, j>0 y 18l≤17j. Entonces w_j(x)≥w_l(y)+⌊4961(j−l)/7863⌋+1. Lean lo comprueba sin cota de fecha, con margen entero a partir de B=201326592. 

 `PENDIENTE.md`, `lean/PendienteInversa.lean`, `evidencia/inversaAxiomas.txt`, `control/comprobarInversa.sh` 

## F4-159 · medido 

 ¿Qué cota resulta al exigir juntos los diez tritos internos y las catorce cifras de columna? 

 En cada uno de los 6800 padres, con 373 bits y 14 cifras ternarias adicionales de t, quedan menos de 0,448568 casillas por millón tras F4-154 y F4-158, con máximo en 327679 y media menor que 0,041930 por millón. A 12 cifras el máximo queda bajo 0,449510 por millón. 

 `ALTURA.md`, `control/unionAltura.py`, `evidencia/unionAltura.csv`, `evidencia/derecha.csv`, `evidencia/unionDerecha.csv`, `evidencia/alturas.csv`, `control/comprobarAltura.sh` 

## F4-158 · medido 

 ¿Hasta dónde reduce la cuenta binaria el seguimiento con diez cifras internas? 

 Para cada progresión x=r+2^16·a t con r,t naturales y a positivo impar queda menos de 0,476656 por millón de clases de t módulo 2^373 que podrían contener algún x>1 sin socio menor. Dos recorridos externos coinciden en K=1,3,6,8,9,10. En K=10 se juntan 660105 estados y 698827269040550 prefijos al entrar en la fecha 68 en peso 16. 

 `ALTURA.md`, `control/alturaVecino.cpp`, `control/directoAltura.cpp`, `control/umbralesAltura.py`, `control/comprobarAltura.sh`, `evidencia/alturas.csv`, `evidencia/112.csv` 

## F4-157 · demostrado 

 ¿Cuántos estados adicionales se necesitan para conservar las prohibiciones de salida? 

 Junto a peso, resto, vecino y signo bastan cinco estados para las prohibiciones de F4-156. La exclusión simultánea de las dos salidas es válida incluso sin leer el fin de la racha. Desde peso ⌊390·4961/7863⌋+K+1 se pueden agrupar los pesos superiores preservando los demás datos. 

 `ALTURA.md`, `control/alturaVecino.cpp`, `control/directoAltura.cpp`, `control/umbralesAltura.py` 

## F4-156 · demostrado 

 ¿Qué otras pruebas de ganancia están disponibles en una lectura binaria? 

 Para un posible mínimo x>1, j de 16 a 389, Z=T^j x y Q=3^w_j/2^j, una ruta inversa a Z de ganancia mayor que Q lo excluye. Con Z impar se excluye también por ganancia mayor que 3Q en 3Z+1. En (Z−1)/2 y 3Z+2 superar Q/2 y 3Q impide respectivamente las salidas 00 y 01. Se usan hasta K,K+1,K,K+1 impares con 1≤K≤10. 

 `ALTURA.md`, `control/umbralesAltura.py`, `lean/ColumnasPar.lean`, `SALTO.md`, `CEROS.md` 

## F4-155 · medido 

 ¿Qué fracción de casillas mixtas pueden conservar los 6800 padres con las dos salidas? 

 Al cruzar F4-154 con F4-114, con 373 bits y 12 cifras ternarias adicionales queda menos de 0,471175 por millón en cada padre. Con 14 cifras queda menos de 0,470187 por millón. El peor filtro corresponde a 327679 en ambos casos. 

 `DERECHA.md`, `control/unirDerecha.py`, `evidencia/unionDerecha.csv`, `evidencia/derecha.csv`, `evidencia/114.csv`, `control/comprobarAltura.sh` 

## F4-154 · medido 

 ¿Qué clases ternarias se retiran al permitir también una visita al vecino derecho? 

 En los cinco padres de peso 16 se certifican columnas de t módulo 3^14 si un positivo menor que x alcanza T^16x o T^16(3x+2) por (1) de DERECHA. La unión da 932245,287481,281852,290693,991350 columnas en 65535,262143,327679,458751,524287 respectivamente. Coinciden 23914845 pares de indicadores. 

 `DERECHA.md`, `control/clasesDerecha.py`, `control/gananciaDerecha.cpp`, `lean/ColumnasPar.lean`, `evidencia/derecha.csv`, `evidencia/clasesDerecha.sha256`, `evidencia/reservaAxiomas.txt`, `control/comprobarAltura.sh` 

## F4-153 · demostrado 

 ¿Cómo se distribuye la primera cita en los cinco padres con 16 entradas impares? 

 Para cada s≥16 condicionado a ν₂(x+1)=s se obtienen los intervalos de CINCO en los cinco padres. En 65535 la densidad relativa de H=s+2 está entre 59,532 % y 59,845 %. En 524287 está entre 40,135 % y 40,565 % y la de H=0 entre 20,049 % y 20,361 %. 

 `CINCO.md`, `control/medirHuella.py`, `control/integrarHuella.py`, `evidencia/huellas.csv`, `control/comprobarHuella.sh` 

## F4-152 · medido 

 ¿Qué precisión se alcanza al integrar la cuenta de marcas en los cinco padres de peso 16? 

 Las dos rutas dan 5613 marcas con e<24, de las que 226 tienen e<16 y todas estas últimas j≤13. El coste incondicional directo omitido al usar e<16 es a lo sumo 1742757/17592186044416. Para K=10 y corte 768 coinciden 1889568 filas de intervalos en unidades de 10^(−12). 

 `CINCO.md`, `control/hijosHuella.py`, `control/primeraHuella.cpp`, `control/gananciaHuella.cpp`, `control/repasoHuella.cpp`, `control/redondeosHuella.py`, `control/cuadradosHuella.py`, `evidencia/marcas.sha256`, `evidencia/ganancias.sha256`, `control/comprobarHuella.sh` 

## F4-151 · demostrado 

 ¿Se puede quitar el tope de recorrido de una cuenta de ganancias? 

 Con K cifras ternarias fijadas, ganancia actual G y probabilidad P de llegar a ganancia mayor que uno, la función f=P/G² está entre cero y min(3^K,G^(−2)). Aun sin cruce, las ramas de CINCO acotan f por el máximo de sus dos contribuciones por abajo y su suma truncada por arriba. 

 `CINCO.md`, `HUELLAS.md`, `RESERVA.md` 

## F4-150 · demostrado 

 ¿Es necesaria alguna de las dos familias de marcas en la salida derecha? 

 Con x+1=2^s u, u impar, s≥2 y U=T^s x≡2 módulo 4, algún positivo menor que b≤x alcanza T^(s+2)x si y sólo si alcanza T^s x o T^s(3x+2). Lean lo expresa también por las dos familias de marcas. Si U≡0 módulo 4, x−1 basta para el umbral x. 

 `CINCO.md`, `lean/RamaPar.lean`, `lean/SaltoPar.lean`, `lean/InicioHuella.lean`, `evidencia/reservaAxiomas.txt` 

## F4-149 · demostrado 

 ¿Qué fechas pueden ser la primera reunión de un padre cuando el visitante no tiene límite? 

 En cada uno de los 6800 padres y para todo j≥76 hay densidad positiva de parámetros con H(P_r(t))=j. Para todo 0<ε<1 se puede elegir B≥2 común a los padres y fechas con densidad al menos (1−ε)3^(2−B)2^(17−j). 

 `DOS.md`, `ESPERA_LIBRE.md`, `RESERVA.md`, `evidencia/doble.csv`, `evidencia/recuentoDos.csv` 

## F4-148 · demostrado 

 ¿Qué ocurre antes de las dos salidas si se acotan las diferencias de reloj? 

 En cada fila original de DOS tomar x=a+2^d·3^B v, B≥2, s=ν₂(T^d x+1)≥2. La primera reunión con algún menor restringida a D−j≤3 ocurre exactamente en j=d+s+2. Toda reunión anterior exige D−j≥1+⌈B log₂3⌉. Las exclusiones de bandas se contrastan hasta a=8500045083. 

 `DOS.md`, `control/filtrarDos.cpp`, `control/progresionesDos.cpp`, `control/dosPorPadre.py`, `control/comprobarDoble.sh`, `evidencia/doble.csv`, `evidencia/recuentoDos.csv`, `evidencia/minimosDos.sha256` 

## F4-147 · demostrado 

 ¿Aparece una clase con las dos salidas en cada padre? 

 Para cada uno de los 6800 padres existe una clase de t módulo 2^b con b≤56 tal que todo P_r(t) de la clase tiene socio menor. Lean comprueba F4-146 en los primeros representantes, la igualdad de la lista de padres y la transmisión al mapa clásico. Hay 196 retrocesos a un representante anterior. 

 `DOS.md`, `lean/TodosDos.lean`, `lean/TablaDos.lean`, `lean/DosPar.lean`, `evidencia/doble.csv`, `evidencia/reservaAxiomas.txt` 

## F4-146 · demostrado 

 ¿Qué condición basta para tener dos salidas en una clase binaria? 

 Si X=T^d x, x<X<2x y un positivo y<x llega en l pasos a 3X+2, se obtiene socio menor para x. Si X par se baja en d+1. Si X impar se usa (X−1)/2 o y en la fecha d+ν₂(X+1)+2. Las desigualdades (1) de DOS extienden el criterio a toda la progresión de paso 2^d·9. 

 `DOS.md`, `lean/DosPar.lean`, `lean/SaltoPar.lean`, `evidencia/reservaAxiomas.txt` 

## F4-145 · demostrado 

 ¿Converge el momento con factor 9/4? 

 Para la ley de F4-144, Σ para j≥1 de (9/4)^j(p_j−p_(j−1)) es finita y p_∞−p_s=o((4/9)^s). También se obtiene un momento finito tras un prefijo fijo de pendiente mayor que uno en las progresiones indicadas en HUELLAS. 

 `HUELLAS.md`, `SOCIOS_LIBRES.md` 

## F4-144 · demostrado 

 ¿Cómo cambia la masa de citas al añadir un impar a la racha inicial? 

 Sea p_s la densidad de H(x)≤s condicionada a ν₂(x+1)=s y a cualquier clase de x módulo 3^a. En una misma variable ternaria los sucesos aumentan con s. Se cumple Σ para j≥1 de (16/9)^j(p_j−p_(j−1))<3^a/4. 

 `HUELLAS.md`, `SOCIOS_LIBRES.md`, `RESERVA.md` 

## F4-143 · demostrado 

 ¿Cómo se reconoce cada cita dentro de una racha sin imponer plazo al visitante? 

 Para 0<b≤X y 2^s divisor de X+1, algún 0<y<b alcanza T^s X si y sólo si llega a 2^e(X+1)−m para alguna marca impar m que llega por primera vez a 1 bajo F con e pares y j≤s impares. F divide por dos al par y aplica (3m−1)/2 al impar. La primera fecha de X es el menor j accesible. 

 `HUELLAS.md`, `lean/HuellaPar.lean`, `lean/InicioHuella.lean`, `evidencia/reservaAxiomas.txt` 

## F4-142 · demostrado 

 ¿Cuál es la menor diferencia de relojes antes del salto de F4-139? 

 En F4-139 toda cita con positivo menor en j≤s+1 exige D−j≥667. La igualdad corresponde exactamente a las dos fórmulas de SALTO con v en sendas clases módulo 3^48. Ambas satisfacen T^667y=x. Para cada s exacto la densidad relativa de H=0 es al menos 2/3^48. 

 `SALTO.md`, `lean/MinimoDoble.lean`, `lean/IngresosPar.lean`, `lean/AvancePar.lean`, `lean/BarreraDoble.lean`, `evidencia/visitasD.csv`, `evidencia/centrosD.csv`, `evidencia/etiquetaD.csv`, `evidencia/reservaAxiomas.txt` 

## F4-141 · demostrado 

 ¿Cuántos se reúnen por primera vez en s+2 en la familia de F4-139? 

 Para cada s≥16, en la familia de F4-139 condicionada a ν₂(x+1)=s, la densidad de H(x)=s+2 supera el 99,9999992 %. Se admite reloj libre para el visitante. La cota de H(x)≤s es 7720545/10^15. 

 `SALTO.md`, `control/costeSalto.py`, `control/comprobarEspera.sh`, `evidencia/etiquetaD.csv`, `evidencia/cotasD.csv`, `evidencia/resumenD.csv`, `evidencia/centrosD.csv` 

## F4-140 · demostrado 

 ¿Se recupera la barrera de la reserva permitiendo el extremo derecho en la banda? 

 Para a=524287, Y=T^16a, las bandas utilizables al omitir los extremos M=1 con h>0 quedan libres desde todo 0<z<a. En a≤z<2^16(Y+1)/3^16 sólo sirve el impacto de a en 16. En particular H(524287)=21. Lean cierra los orígenes menores por inducción. 

 `SALTO.md`, `lean/FueraUtil.lean`, `lean/UtilPar.lean`, `lean/VentanaUtil.lean`, `lean/BordeUtil.lean`, `control/porSalto.py`, `evidencia/porSalto.csv`, `evidencia/reservaAxiomas.txt` 

## F4-139 · demostrado 

 ¿Se conoce un socio para todos los parámetros de la salida derecha de 524287? 

 Para x=524287+2^16·3^373 v con v natural y s=ν₂(x+1) se cumple H(x)≤s+2. Si 4 divide T^s x sirve x−1 y en el otro caso sirve 459759+2^38·3^359 v, que llega en 22 pasos a 3x+2. Lean comprueba ambas salidas. 

 `SALTO.md`, `lean/SaltoPar.lean`, `evidencia/115.csv`, `evidencia/reservaAxiomas.txt` 

## F4-138 · demostrado 

 ¿Qué cambia en los dos pasos que siguen a una racha impar? 

 Si x+1=2^s u con u impar y s≥1, U=T^s x, entonces x−1 llega al mismo sitio que x en s+2 si U≡0 módulo 4 y 3x+2 lo hace si U≡2. Para s≥2 no hay primera cita H(x)=s+1. 

 `SALTO.md`, `lean/SaltoPar.lean`, `evidencia/reservaAxiomas.txt` 

## F4-137 · demostrado 

 ¿Cuántos encuentros da el tramo contado si se descartan los extremos incompatibles? 

 Entre las 75 coincidencias de F4-134 hay 27 incompatibles y 48 identidades en 20 padres. Con la elección de y y v de PUERTA tienen D−j igual a 645,648,651,653,656 en 1,9,31,4,3 filas. Para 25 de las parejas con ese desfase la igualdad empieza en j=0 y en las demás entre 1 y 11. 

 `PUERTA.md`, `control/identidadesPar.py`, `control/repasarCentros.py`, `evidencia/visitas.csv`, `evidencia/centros.csv`, `control/comprobarEspera.sh` 

## F4-136 · demostrado 

 ¿Es alcanzable el primer desfase que permiten los centros útiles? 

 En las progresiones de F4-135, todo T^D y=T^j x con 0<y<x y j≤16+n exige D−j≥645. La igualdad se da exactamente en la familia de PUERTA con r=a=489583 y v≡6818501580835830 módulo 3^34. Allí el y de la fórmula satisface T^645y=x. 

 `PUERTA.md`, `lean/MinimoPar.lean`, `lean/PuertaPar.lean`, `lean/CortePar.lean`, `lean/AvancePar.lean`, `evidencia/reservaAxiomas.txt`, `evidencia/centros.csv`, `evidencia/118.csv`, `evidencia/125.csv`, `evidencia/precios28.csv` 

## F4-135 · demostrado 

 ¿Qué parte alcanza un menor hasta el final de la racha con reserva 373? 

 Para cada a de F4-118 y cada n≥0 en x=a+2^16·3^373v, condicionado a 2^n divisor de T^16x+1, la densidad natural relativa de H(x)≤16+n es a lo sumo 489988974/10^15. La cota vale tras cualquier precisión binaria adicional compatible. 

 `COSTE_RESERVA.md`, `control/centrosReserva.py`, `control/repasarCentros.py`, `evidencia/cotas.csv`, `evidencia/centros.csv`, `RESERVA.md` 

## F4-134 · medido 

 ¿Qué centros aparecen al fijar B=373 y exigir cola menor que 49/10^8? 

 En los 6800 representantes F4-118 los primeros cortes entre 629 y 632 dejan 148926 intervalos desde L=608. Tras unir quedan 148663 intervalos y 64137839698 pares (L,z) con z impar. Coinciden dos recorridos en los 20796 pares con T^L z>2 y se registran 75 coincidencias con padres. 

 `COSTE_RESERVA.md`, `control/comprobarEspera.sh`, `control/precioReserva.cpp`, `control/precioPorAltura.cpp`, `control/ventanasReserva.py`, `control/limitesReserva.py`, `control/candidatosReserva.cpp`, `control/reservasPorGrupo.cpp`, `control/centrosReserva.py`, `control/repasarCentros.py`, `evidencia/precios28.csv`, `evidencia/resumen.csv`, `evidencia/centros.csv` 

## F4-133 · demostrado 

 ¿Cómo acotar los impares que pueden servir de centro sin limitar su altura? 

 Con la notación y etiqueta de COSTE_RESERVA, para λ_L=2^(L−16)/3^373 cada centro está en [λ_L(A−C_L),λ_L A). La suma de los costes λ_L^(−2) sobre centros impares con L≥d está acotada por C_(d+1)/λ_d+4/(3λ_d²). 

 `COSTE_RESERVA.md`, `lean/SeriePar.lean`, `lean/PrecioPar.lean`, `lean/VentanaPar.lean`, `lean/EtiquetasPar.lean`, `lean/ImparesPar.lean`, `evidencia/reservaAxiomas.txt` 

## F4-132 · demostrado 

 ¿Puede quedar casi toda una progresión esperando en muchas casillas a la vez? 

 Para cada 0<ε<1 se puede elegir un único B≥2 para todos los padres. En x=a+2^16·3^B v con a de F4-118, para todo n suficientemente grande hay al menos c(ε,r)R^n/(n+1)^(3/2) clases de v módulo 2^n en cada una de las cuales la densidad relativa de H(x)>16+n es al menos 1−ε, con c positivo y R de F4-131. 

 `ESPERA_LIBRE.md`, `VENTAJAS.md`, `RESERVA.md`, `REPRESENTANTES.md`, `evidencia/118.csv`, `evidencia/125.csv` 

## F4-131 · demostrado 

 ¿Cuál es el orden de la espera con reloj libre en un padre fijado? 

 Sea H(x) la primera fecha de x en un destino alcanzado por algún entero positivo menor a cualquier fecha. Para cada uno de los 6800 padres, en densidad natural relativa en t se tiene Pr(H(r+589824t)>16+n)=Θ((R/2)^n/(n+1)^(3/2)), α=log₃2 y R=α^(−α)(1−α)^(α−1). 

 `ESPERA_LIBRE.md`, `RESERVA.md`, `VENTAJAS.md`, `REPRESENTANTES.md`, `SOCIOS_LIBRES.md`, `evidencia/118.csv`, `evidencia/125.csv` 

## F4-130 · demostrado 

 ¿Qué densidad de citas hasta 16+n puede costar un conjunto de centros? 

 Con B≥2 en F4-126, la densidad natural relativa de reunión con menor hasta 16+n es a lo sumo la suma de λ_L^(−2) sobre los centros impares de F4-128. Se conserva la densidad al precisar cualquier subclase binaria. Para n fijo tiende a cero con B. Para cada ε>0, los B en que el supremo sobre n y las 6800 filas supera ε tienen densidad superior de Banach cero. 

 `RESERVA.md`, `ESPERA_LIBRE.md`, `SOCIOS_LIBRES.md`, `lean/CentroPar.lean`, `evidencia/118.csv`, `evidencia/125.csv` 

## F4-129 · demostrado 

 ¿Se pueden dar familias con la barrera y una bajada certificada a la vez? 

 A cada ejemplo de F4-127 se puede sumar 2^2099·3^373 q, q natural, conservando la reserva hasta 389 y una bajada en la fecha de la tabla. En 65535 el primer ejemplo tiene 975 bits, baja por primera vez en 1257 y llega por primera vez a 1 en 6015. Para heredar su bajada basta 2^1257·3^373 q. 

 `RESERVA.md`, `lean/HeredarPar.lean`, `lean/EjemploPar.lean`, `evidencia/127.csv`, `evidencia/reservaAxiomas.txt`, `control/ejemplosPar.py`, `control/rachasReserva.py` 

## F4-128 · demostrado 

 ¿Qué desfase exige la reserva si el visitante puede tomar cualquier tiempo? 

 En F4-126 cada encuentro con un menor antes o en 16+n exige D−j≥1+⌈B log₂3⌉. Al cortar el visitante se obtiene un centro impar (L,z) con escala 2^(L−16)/3^B≥1. En B=n=373 se sigue D≥982 si j=389. 

 `RESERVA.md`, `lean/PlazosPar.lean`, `lean/CentroSocio.lean`, `lean/CostoPar.lean`, `lean/CentroPar.lean`, `evidencia/reservaAxiomas.txt`, `evidencia/118.csv`, `evidencia/125.csv` 

## F4-127 · medido 

 ¿Qué hacen los 6800 primeros ejemplos de reserva B=n=373? 

 Para cada a de F4-118 se elige el menor v≥0 con 2^373 divisor de T^16(a+2^16·3^373v)+1. Los orígenes miden de 968 a 981 bits. Las primeras bajadas van de 1061 a 2099 y las primeras llegadas a 1 de 4922 a 7296 pasos. Los dos recorridos dan las mismas 6800 filas. 

 `RESERVA.md`, `control/ejemplosPar.py`, `control/rachasReserva.py`, `control/resumenReserva.py`, `evidencia/127.csv`, `control/comprobarReserva.sh` 

## F4-126 · demostrado 

 ¿Cuántos impares se exigen a un menor que alcance el bloque elegido? 

 Sea a representante de F4-118, x=a+2^16·3^B v con B,v,n naturales y 2^n divisor de T^16 x+1. Si 0<y<x y T^D y=T^j x con j≤16+n, entonces w_D(y)>w_j(x)+B. Existe una clase de v módulo 2^n con esa condición. Con B≥2 se conserva el padre. 

 `RESERVA.md`, `lean/ReservaPar.lean`, `lean/ImparesSocio.lean`, `lean/BandaPar.lean`, `lean/RestarPar.lean`, `lean/FamiliaPar.lean`, `lean/PadrePar.lean`, `evidencia/118.csv`, `evidencia/125.csv`, `evidencia/reservaAxiomas.txt` 

## F4-125 · medido 

 ¿Qué entradas pueden tocar la banda entre a y el extremo 2^16(Y+1)/3^W? 

 Para los 6800 representantes a de F4-118 con Y=T^16a y W=w₁₆(a), los 15060 inicios en a≤z<2^16(Y+1)/3^W se examinaron hasta 1. En cada padre sólo aparece el impacto z=a en la fecha 16 en la banda h=0. Se contaron 1418284 pasos. 

 `REPRESENTANTES.md`, `control/ampliarPar.py`, `control/ampliarPar.cpp`, `evidencia/125.csv`, `lean/PadrePar.lean`, `control/comprobarReserva.sh` 

## F4-124 · demostrado 

 ¿Cuántas casillas pueden resistir cualquier lista finita de ese tipo? 

 Fijar s=4961/7863 o log₃2 y Rₛ=s^(−s)(1−s)^(s−1). En cada padre, para toda lista de F4-123 con reloj del origen hasta 16+n, el número de casillas módulo 2^n con wᵢ>si de 16 a 16+n, signo admisible e infinitos parámetros sin cita por la lista es Θ(Rₛ^n/(n+1)^(3/2)), con constantes independientes de la lista. 

 `VENTAJAS.md`, `ESPERA_LIBRE.md`, `lean/EmpatesPar.lean`, `lean/RelojesPar.lean`, `evidencia/118.csv` 

## F4-123 · demostrado 

 ¿Qué restricción impone una coincidencia afín repetida infinitas veces? 

 En una lista finita de visitantes afines positivos menores sobre ramas de módulo impar, de paso a lo sumo el de su origen, restringir al representante de F4-118 y a un múltiplo común impar de los módulos. Cada fórmula a fechas fijas que acierta infinitas veces en una casilla obliga a un empate de una terna con 3ν≤5k+80 según VENTAJAS. 

 `VENTAJAS.md`, `lean/RelojesPar.lean`, `evidencia/118.csv` 

## F4-122 · demostrado 

 ¿Qué hipótesis permiten preparar todas las parejas a la vez? 

 En el estado de VENTAJAS, d=3^max(g,0)(Z+1)−3^max(−g,0)(X+1), suponer que si g≤0 entonces d>0 o d≤−2^(−g), con sólo finitos estados bajo cada techo de g. Para todo G y toda longitud mínima existen J,L comunes con los que 1^J 0 1^L deja ventaja al menos max(G,g−1) en toda la colección. Las ternas de F4-118 cumplen las hipótesis. 

 `VENTAJAS.md`, `lean/RelojesPar.lean`, `lean/VentajaPar.lean`, `lean/RachaPar.lean`, `lean/PrepararPar.lean`, `lean/FisicaPar.lean`, `lean/AlturasPar.lean`, `evidencia/reservaAxiomas.txt`, `evidencia/118.csv` 

## F4-121 · medido 

 ¿Sirven dos rachas de unos separadas por un cero para preparar varios empates? 

 En la selección de 27621 ternas de siete representantes con ν≤80, usando el k mínimo de la condición de pendiente, bastan J≤53,L≤19 en la palabra 1^J 0 1^L para preparar ventaja 12. 

 `VENTAJAS.md`, `control/preparacionPar.py`, `evidencia/121.csv`, `control/comprobarReserva.sh` 

## F4-120 · demostrado 

 ¿Qué cuesta exigir un empate a dos lecturas que preservan prefijos? 

 Sean Xᵢ,Yᵢ los pesos de dos palabras relacionadas por una biyección que preserva la coincidencia de prefijos en ambos sentidos. Con g entero positivo y Xₙ=w, las palabras que respetan cualquier suelo de Xᵢ y llegan a g+Xᵢ−Yᵢ=0 se inyectan en palabras del mismo suelo con peso final al menos w+g. Es aplicable a dos progresiones de paso impar con parámetro común. 

 `VENTAJAS.md`, `lean/EmpatesPar.lean`, `lean/PrefijosPar.lean`, `lean/SustituirPar.lean`, `lean/IndicesPar.lean`, `lean/CambioPar.lean`, `evidencia/reservaAxiomas.txt` 

## F4-119 · medido 

 ¿Permite el primer empate cambiar los bits sin perder la entrada? 

 Al comparar cinco parejas en longitudes 1, 2, 4, 9 y 14 se registran 3885 palabras admitidas y 66 empates. Se recuperan las entradas cambiadas y no hay colisiones a peso final fijado. 

 `VENTAJAS.md`, `control/injertoPar.py`, `evidencia/119.csv`, `control/comprobarReserva.sh` 

## F4-118 · medido 

 ¿Se recuperan las mismas entradas por dos censos? 

 Para a=r+589824t₀, Y=T^16 a, exigir que ningún 0<z<a llegue a [3^h(Y+1)−2^h,3^h(Y+1)) para ningún h≥0. El primer t₀ admisible es 0,1,2,3,4 en 5889,778,124,7,2 padres respectivamente. Los 6800 valores coinciden por clausura y descenso. 

 `REPRESENTANTES.md`, `control/representantesPar.py`, `control/representantesPar.cpp`, `evidencia/118.csv`, `control/comprobarReserva.sh` 

## F4-117 · medido 

 ¿Se mantiene la clase del padre al apartar los primeros impactos? 

 En los 6800 padres se encuentra algún t₀≤4 para el que ningún 0<z<a=r+589824t₀ visita las bandas de T^16 a. En 111007 y 533575 se necesita t₀=4. 

 `REPRESENTANTES.md`, `control/representantesPar.py`, `evidencia/118.csv` 

## F4-116 · demostrado 

 ¿Es exacta a toda fecha la exclusión en 65535? 

 Ningún 0<z<65535 toca a ninguna fecha una banda [3^h(Y+1)−2^h,3^h(Y+1)), h≥0, para Y=65535 ni para Y=T^16(65535)=43046720. Lean verifica los tramos hasta la primera bajada y cierra por inducción. 

 `REPRESENTANTES.md`, `lean/FueraBordes.lean`, `lean/BordesPar.lean`, `evidencia/reservaAxiomas.txt`, `control/comprobarReserva.sh` 

## F4-115 · medido 

 ¿Algún menor llega a una banda inicial en los cinco padres de peso 16? 

 Para Y=r y las bandas [3^h(Y+1)−2^h,3^h(Y+1)), h≥0, sólo el padre 524287 tiene un sitio visitado desde algún positivo menor. Es 1572863=3r+2, alcanzado en 22 desde 459759. La visita se levanta a todo x=r+589824·3^12 v, v natural. 

 `REPRESENTANTES.md`, `control/bordesPar.py`, `evidencia/115.csv`, `control/comprobarReserva.sh` 

## F4-114 · medido 

 ¿Cuántas casillas quedan tras el cruce de ambas mejoras binarias con doce cifras ternarias? 

 Con F4-111, F4-112 y F4-76 quedan menos de 0,498372 casillas por millón dentro de cada padre, con máximo en 65535. La media de los 6800 es inferior a 0,041965 por millón. 

 `VECINO.md`, `control/unionVecino.py`, `evidencia/114.csv`, `control/comprobarVecino.sh` 

## F4-113 · demostrado 

 ¿Qué cobertura común se prueba sólo con 373 bits? 

 Para todo r natural y a positivo impar, en r+2^16 a t menos de 0,499629 casillas por millón de t módulo 2^373 contienen algún entero mayor que 1 sin socio positivo menor. Lean certifica en particular más del 99,99995 % de cobertura en cada uno de los 6800 padres originales. 

 `VECINO.md`, `lean/MedioMillon.lean`, `lean/ExtremoPar.lean`, `lean/FilasPar.lean`, `lean/UnirCuentas.lean`, `lean/RamasPar.lean`, `lean/TramoPar.lean`, `lean/TablaVecino.lean`, `lean/EnlacePar.lean`, `lean/Devolver.lean`, `lean/CifrasVuelta.lean`, `evidencia/vecinoAxiomas.txt`, `control/comprobarVecino.sh` 

## F4-112 · medido 

 ¿Cuánto se gana siguiendo x−1 durante los primeros 52 bits tras los 16 impares? 

 Dos cálculos de un autómata con 90 estados de seguimiento coinciden en las 34 inicializaciones. En peso 16 y resto 2 retiran aproximadamente el 36,591 % de las casillas admitidas por F4-57 a fecha 389. 

 `VECINO.md`, `control/elegirVecino.py`, `control/cuentaVecino.py`, `evidencia/112.csv`, `control/comprobarVecino.sh` 

## F4-111 · medido 

 ¿Qué parte de los cinco padres de la palabra de 34 seguía indecisa en 389? 

 En 43687, 174759, 371367, 436903 y 567975 la palabra de F4-110 cubre unas 4,009339 partes por millón de las casillas aún abiertas en F4-57. La razón se mantiene al excluir las clases ternarias de F4-76. 

 `PATRON.md`, `control/cuatroEntradas.py`, `evidencia/111.csv`, `control/comprobarVecino.sh` 

## F4-110 · demostrado 

 ¿Las palabras de 32 y 34 describen casillas completas? 

 Lean prueba un encuentro en 32 con el vecino anterior para 3680763897+2^32 t. Para x=16906889895+2^34 t se evitan 100 y todo prefijo de pendiente a lo sumo uno. En 34 llegan x, x−1, x−2 y x−3 al mismo destino 30882430712+3^22 t con peso 22, para todo t natural. 

 `PATRON.md`, `lean/SinCien.lean`, `evidencia/vecinoAxiomas.txt`, `control/comprobarVecino.sh` 

## F4-109 · medido 

 ¿Puede haber una reunión con socio positivo menor al mismo paso y peso aunque no aparezca 100 en ninguna posición? 

 Dos cuentas de todas las palabras sin 100 hasta longitud 34 dan el primer caso en 32. Al exigir 3^w>2^j en cada prefijo j no vacío aparece en 34. Sólo una de las 4226418 palabras altas de esa longitud tiene socio de esta forma. 

 `PATRON.md`, `control/sinCien.py`, `control/sinCien.cpp`, `evidencia/109.csv`, `control/comprobarVecino.sh` 

## F4-108 · demostrado 

 ¿Cuántos destinos superan un umbral fijo al alargar el reloj? 

 Para t entre cero y uno, el número de destinos que admiten una primera llegada de a lo sumo d pasos con 1−1/P>t acaba siendo afín en d. Su pendiente cuenta las clases de fuga cuyo supremo supera estrictamente t. Admitir repeticiones conserva la pendiente límite. Con ellas el umbral 2/7 detecta puntualmente los destinos periódicos. Prueba escrita. 

 `FLUJO.md`, `PRODUCTO.md`, `INVERSA.md` 

## F4-107 · demostrado 

 ¿Qué mide el producto de todas las ventajas hasta 2^d? 

 La suma de log(2 M_d(y)/M_{d+1}(y)) en 1≤y≤2^d converge a la suma del coste logarítmico de una vuelta por ciclo más el supremo del coste total por cada clase sin repetición. Collatz equivale a que el producto tienda a 4/3. Prueba escrita. 

 `FLUJO.md`, `INVERSA.md`, `lean/PrecioInverso.lean`, `lean/ColaTreinta.lean` 

## F4-106 · medido 

 ¿Se suma un aporte por clase aunque haya varias entradas y se produzcan saltos tardíos? 

 Un modelo de dos ciclos y dos fugas reproduce hasta 256 el producto previsto desde d=6, con límite teórico 4459/1320. El umbral 1/10 muestra un aumento de tres al pasar de 161 a 162 pasos. 

 `FLUJO.md`, `control/contrasteFlujo.py`, `control/comprobarInversa.sh`, `evidencia/106.csv` 

## F4-105 · demostrado 

 ¿Basta hacer pequeña la ventaja de añadir un paso en el reloj inverso? 

 Con M_d(y) el mínimo de 3^w x entre las llegadas de d pasos, LeyDeOmar equivale a que para cada entero q>0 exista d con 2q M_d(y)≤(q+1) M_{d+1}(y) en todo y≥3. A fecha dada basta contrastar los impares x≥3 con 3x<q. Equivalencia y reducción finita demostradas en Lean sin hipótesis externas. 

 `INVERSA.md`, `lean/LeyInversa.lean`, `lean/VentajaInversa.lean`, `lean/PrecioInverso.lean`, `lean/PrecioCamino.lean`, `lean/ColaTreinta.lean`, `lean/CuentaTreinta.lean`, `control/comprobarMayoria.sh`, `evidencia/inversaAxiomas.txt` 

## F4-104 · medido 

 ¿Cuál es la primera fecha d que deja todos los aumentos relativos a lo sumo en 1/q fuera de 1 y 2? 

 Los q enteros entre 1 y 2^20 dan 25 tramos con primera fecha verificada. Entre 82 y 2109 basta d=63, y entre 1001452 y 1048576 el primer d es 192. Se incluyen todos los destinos desde 3. 

 `INVERSA.md`, `control/umbralInverso.py`, `control/verificarUmbral.py`, `control/comprobarInversa.sh`, `evidencia/104.csv`, `evidencia/cert104.json` 

## F4-103 · medido 

 ¿Sigue siendo viable evaluar todos los destinos de una ventana creciente? 

 Para d de 11 a 16 y y entre 1 y 2^d se cotejan los dos mínimos por palabras y por inversión. A d=16 aumentan 5402 destinos mayores que dos en la ventana y el factor máximo en ellos es 82/81. 

 `INVERSA.md`, `control/flujoInverso.py`, `control/comprobarInversa.sh`, `evidencia/103.csv` 

## F4-102 · medido 

 ¿Se puede medir cuánto cambia el mejor producto al permitir un paso más? 

 Para d de 1 a 10 y todos los y de 1 a 2^d coinciden los mínimos de 3^w x en las llegadas de longitud d y d+1 por inversión, palabras y recorrido de todos los orígenes posibles. 

 `INVERSA.md`, `control/flujoInverso.py`, `control/comprobarInversa.sh`, `evidencia/102.csv` 

## F4-101 · demostrado 

 ¿Puede incorporarse la criba de los prefijos al panel sin perder la equivalencia? 

 Para m≥2^71 bajo Altos, con techo(m/1000) filas distintas de B≥78 en la ventana, una mayoría estricta del test afín da un socio menor con ambos plazos. Con elección libre equivale a tener socio menor. Con la base externa bajo 2^71, Collatz equivale a lograr la mayoría en cada padre pendiente sobre ese piso para cualquier elección válida fijada de antemano. 

 `BANDAS.md`, `lean/LeyAltas.lean`, `lean/SumaAltas.lean`, `lean/CosteAltas.lean`, `lean/PalabrasAltas.lean`, `control/comprobarMayoria.sh`, `evidencia/bandasAxiomas.txt` 

## F4-100 · medido 

 ¿Cuántas palabras sobreviven en cada una de las dieciséis primeras bandas? 

 Con k=62+j en las bandas j de 1 a 16 se cotejan las palabras que empiezan en impar y satisfacen 10000·2^i≤10241·2^j·3^w_i para todo i≤k. Su coste ponderado con la cola de bandas es inferior a 1/2020 antes de los extremos. 

 `BANDAS.md`, `control/fasesAltas.py`, `control/comprobarProducto.sh`, `evidencia/100.csv` 

## F4-99 · demostrado 

 ¿Qué reducción de filas da el reparto geométrico de los centros? 

 Para m≥2^71 bajo la cota alta de F4-97, una mayoría estricta en el test afín de al menos techo(m/20) exponentes positivos distintos de la ventana de F4-98 obliga a un socio menor con los mismos plazos. Hay exponentes tras cualquier umbral con saltos a lo sumo 13606. 

 `BANDAS.md`, `lean/BandasPrecio.lean`, `lean/SumaBandas.lean`, `lean/PasosFase.lean`, `control/comprobarMayoria.sh`, `evidencia/bandasAxiomas.txt` 

## F4-98 · medido 

 ¿Cómo se eligen las potencias para apartar del origen los centros admisibles? 

 En B de 1 a 72000 se recorre la ventana 1,0241<3^B/2^a≤1,0243. El primer par es (277,439). Se verifican los saltos de (665,1054) y (13606,21565). 

 `BANDAS.md`, `control/fasesAltas.py`, `control/comprobarProducto.sh`, `evidencia/98.csv` 

## F4-97 · demostrado 

 ¿Existe un control uniforme de la parte aditiva en una trayectoria sin repetir entradas? 

 Si las d entradas de x son distintas y mayores que uno, 2^d T^d(x)/(3^W x)<1,391645. Si todas son al menos 2^71 basta 1,02408. El destino final puede repetir una entrada. Prueba escrita y controles locales. 

 `PRODUCTO.md`, `control/productoSimple.py`, `control/productoAtras.py`, `control/plazoProducto.cpp`, `control/rachasProducto.cpp`, `evidencia/94.txt`, `evidencia/95.csv`, `evidencia/96.txt` 

## F4-96 · medido 

 ¿Hasta qué piso se sostiene la cuenta local para cerrar la cota siete quintos? 

 Entre 3·2^35 y 3·2^39 exclusivo, los 20301615360 supervivientes del corte 27 llegan a 1 en a lo sumo 879 pasos de T. Las dos sumas de demoras dan 4691769897383. 

 `PRODUCTO.md`, `control/rachasProducto.cpp`, `control/plazoProducto.cpp`, `control/comprobarProducto.sh`, `evidencia/96.txt` 

## F4-95 · medido 

 ¿Cuánto cuesta la suma por bits de los mínimos de una palabra? 

 Con malla 256 y 320 capas se cotejan cuatro pisos. A partir de 2^71 la cota calculada del logaritmo es 0,023785889852669864. Bajo 2^20 el máximo del residuo a 1 se alcanza primero en 993, con 61 pasos y 32 impares. 

 `PRODUCTO.md`, `control/productoSimple.py`, `control/productoAtras.py`, `control/comprobarProducto.sh`, `evidencia/95.csv` 

## F4-94 · medido 

 ¿Se puede usar un desplazamiento grande para absorber una primera parte del sumando? 

 Entre 2^20 y 3·2^35 exclusivo, las 1762293 clases que mantienen el precio sobre uno hasta el paso 27 aportan 1353427258 orígenes. El mayor plazo hasta 1 en ellos es 756 pasos de T. Coinciden dos recorridos. 

 `PRODUCTO.md`, `control/plazoProducto.cpp`, `control/rachasProducto.cpp`, `control/comprobarProducto.sh`, `evidencia/94.txt` 

## F4-93 · demostrado 

 ¿Qué se recupera con la ley ternaria cuando ambos relojes quedan libres? 

 Con una sola Z de Haar en los enteros ternarios, casi seguramente para todo m positivo el ínfimo de los inversos afines en los centros con las condiciones 1 a 3 de la prueba afín y plazos ilimitados es exactamente su mínimo de clase para todo B suficientemente grande según m y Z. 

 `AFIN.md`, `ESTABILIDAD.md`, `lean/PrimeraAfin.lean`, `lean/CuentaAfin.lean` 

## F4-92 · demostrado 

 ¿Se puede recuperar la existencia de un socio menor de cada m por mayoría? 

 Para m≥3 tener socio menor equivale a superar la mitad de un panel afín de m+3 potencias consecutivas positivas con inicio y plazos elegibles. Equivale a que desde alguna potencia todas las casillas pasen con dos plazos comunes. Una mayoría da un socio con los dos mismos topes. Globalmente se puede fijar el inicio del panel y restringir a los padres restantes. 

 `AFIN.md`, `lean/LeyAfin.lean`, `lean/PanelAfin.lean`, `lean/PrimeraAfin.lean`, `lean/CuentaAfin.lean`, `control/comprobarMayoria.sh`, `evidencia/afinAxiomas.txt` 

## F4-91 · medido 

 ¿Dos orígenes con igual primera fila pueden tener respuestas distintas? 

 Dos métodos por clases coinciden en 126 paneles afines con J hasta 13. A H=0, J=7, los orígenes 7 y 13 dan 10/27 en B=1, y 1/27 y 415/432 al promediar m+3 filas desde B=1. Sólo el segundo tiene visita menor en esos plazos. 

 `AFIN.md`, `control/panelAfin.py`, `evidencia/91.csv` 

## F4-90 · medido 

 ¿El test con el sumando exacto se puede cotejar directamente en las casillas? 

 Se contaron 705570 casillas físicas de 180 paneles con m entre 3 y 27. Coinciden el método literal y los dos métodos por clases. Hay paneles de reloj cero. 

 `AFIN.md`, `control/panelAfin.py`, `evidencia/90.csv` 

## F4-89 · demostrado 

 ¿Se conservan las ganancias grandes al prolongar todas las fechas de un origen? 

 Para m positivo y ε>0, bajo una sola Z uniforme ternaria, las listas de palabras de precio al menos ε T^h(m) en los destinos T^h(m)+3^(w_h+B)2^(−h)Z coinciden con las enteras para todo h simultáneamente con probabilidad que tiende a uno. Para m inyectivo se suman las probabilidades de error en B. Para un permanente, la suma de las coberturas ordinarias con H en supremo es ≤1+m/Q∞(m). 

 `ESTABILIDAD.md`, `MAYORIA.md`, `REGRESOS.md`, `SOCIOS_LIBRES.md`, `lean/CitasProporcionales.lean` 

## F4-88 · demostrado 

 ¿Una sola cuenta puede repartir el coste de los centros entre potencias? 

 Un centro compartido por B distintos fuerza una vuelta con su diferencia de impares. En los 6800 padres desde 589824, Collatz equivale a mayoría conjunta con 2301 filas y cuota suelo de la raíz de 18 K por el número de filas. Desde 1236950581248 sirve un bloque de 10781274 filas bajo la hipótesis del censo F4-70. 

 `EXPONENTES.md`, `lean/LeyConjunta.lean`, `lean/PesosDistintos.lean`, `lean/SeparacionPesos.lean`, `control/comprobarMayoria.sh`, `evidencia/mayoriaAxiomas.txt` 

## F4-87 · medido 

 ¿Qué tamaño de bloque preserva exponentes distintos al haber ciclos? 

 Los vecinos racionales verificados para los pisos 589824 y 1236950581248 dan respectivamente 2301 y 10781274 impares como cotas inferiores para una vuelta en esos pisos. 

 `EXPONENTES.md`, `control/distancias.py`, `evidencia/87.csv` 

## F4-86 · demostrado 

 ¿Qué obliga a que la mayoría del panel tenga socio suficientemente pequeño? 

 Para m≥3 y B≥1, más de la mitad de los 3^J parámetros desplazados que cumplen el test de cuota entera suelo de raíz de 18 suelo((m−1)/2) implica un socio positivo menor de m con los mismos topes H,J. Exigirlo para todos los orígenes es equivalente a LeyDeOmar. La versión restringida a los padres equivale a Collatz. 

 `MAYORIA.md`, `lean/LeyMayoritaria.lean`, `lean/Mayoria.lean`, `lean/CuentaRamas.lean`, `lean/CitasProporcionales.lean`, `control/comprobarMayoria.sh`, `evidencia/mayoriaAxiomas.txt` 

## F4-85 · medido 

 ¿Se puede superar la mitad por unión de testigos individuales pequeños? 

 Para m=141, B=1, H=6 y cuota 35, la unión pasa de 265343/531441 en J=19 a 88811/177147 en J=20. Ninguna clase individual supera un tercio. Coinciden dos cálculos en 63 paneles. 

 `MAYORIA.md`, `control/variable.py`, `evidencia/85.csv` 

## F4-84 · medido 

 ¿Coincide la decisión por clases con la llegada real al entero prolongado? 

 En 84 paneles de cuota fija con J=7 se contrastaron las 183708 prolongaciones enteras con ambas cuentas por clases. Los numeradores coinciden. 

 `MAYORIA.md`, `control/fisicas.py`, `control/proporciones.py`, `control/centrosProporciones.py`, `evidencia/84.csv` 

## F4-83 · medido 

 ¿Cómo cambia la cuenta si se exige 3 M T^h(m)<4 T^h(n)? 

 En 300 paneles de cuota fija coinciden la cuenta inversa y la de centros. Para m=27, B=1 y J=20 se pasa de 64/1594323 en H=68 a 1 en H=69. 

 `MAYORIA.md`, `control/proporciones.py`, `control/centrosProporciones.py`, `evidencia/83.csv` 

## F4-82 · medido 

 ¿Se puede exigir al visitante un precio al menos igual al centro? 

 Dos recuentos de 231 paneles coinciden hasta D=20 con identidad admitida y umbral T^h(m). 

 `MAYORIA.md`, `control/proporciones.py`, `control/centrosProporciones.py`, `evidencia/82.csv` 

## F4-81 · demostrado 

 ¿Decae al crecer B la parte que consigue reunirse durante la racha? 

 La media de p*(B)=sup_H p(B,H) en cualesquiera N≥2 exponentes positivos consecutivos es O(1/log(2N)), y O(N^(−0,082)) con la separación diofántica citada. Un límite superior positivo equivale a infinitas visitas distintas de alguna ruta positiva al conjunto de la sección 4. 

 `SOCIOS_LIBRES.md`, `RELOJ_SOCIO.md`, `REGRESOS.md` 

## F4-80 · medido 

 ¿Cuánto puede cubrir la espera ilimitada del socio con cien factores de tres? 

 Los recuentos de centros impares para B=100 hasta L=188 y la cota geométrica posterior dan p(100,H)<7764/10^12 para toda longitud fija H≥1 de la racha inicial. 

 `SOCIOS_LIBRES.md`, `control/masaCentros.py`, `control/masaCentros.cpp`, `evidencia/80.txt`, `evidencia/80.csv`, `control/comprobarFechas.sh` 

## F4-79 · demostrado 

 ¿Puede un centro de longitud menor que 174 alcanzar alguna racha si 3^100 divide el origen? 

 Para B=100 todo centro tiene longitud al menos 174. Para cada H>0, existe algún x=3^100 X>0 con 2^H dividiendo x+1 y un positivo m<x con T^(P+H) m=T^H x si y sólo si P≥201. 

 `SOCIOS_LIBRES.md`, `lean/Cien.lean`, `lean/CompruebaCentro.lean`, `control/emiteCien.py`, `evidencia/fechaAxiomas.txt` 

## F4-78 · demostrado 

 ¿Existe la densidad de quienes reciben algún socio menor durante la racha sin tope en el reloj de ese socio? 

 En los x=3^B X con 2^H dividiendo x+1, B,H positivos, existe la densidad natural relativa p(B,H) de los que admiten T^D m=T^H x con 0<m<x y D libre. Crece en sentido amplio en H y su supremo está entre las cotas (1) de SOCIOS_LIBRES.md. 

 `SOCIOS_LIBRES.md`, `RELOJ_SOCIO.md`, `REGRESOS.md`, `lean/FechaSocio.lean` 

## F4-77 · demostrado 

 ¿Queda una garantía uniforme aunque se fijen de antemano todos los bits que se quiera? 

 Para cada padre r y naturales h,c existe z<2187 tal que para todo q natural el origen x=r+589824(c+2^h(z+2187q)) recibe en T x a un socio positivo menor en no más de 15 pasos del socio. 

 `CIFRAS.md`, `lean/CincoClases.lean`, `evidencia/fechaAxiomas.txt` 

## F4-76 · medido 

 ¿Cuántas extensiones ternarias se resuelven dentro de cada prefijo binario restante? 

 Con 12 cifras ternarias de t y visitas afines en 16 se recuperan al menos 1337 de cada 531441 clases en cada padre. En el piloto se recuperan 108682. Junto con la criba a fecha 389 queda como máximo 0,785964267 por millón en cada padre. 

 `CIFRAS.md`, `control/digitosPadres.py`, `control/digitosPadres.cpp`, `evidencia/76.csv`, `evidencia/76_total.csv` 

## F4-75 · demostrado 

 ¿Qué orígenes concretos de la racha admiten el encuentro más ajustado? 

 Para x=3^19 X>0 con 2^H dividiendo x+1, el menor desfase posible sobre la familia es 57 en H=1 y 55 en H≥2. Para H≥2 hay socio con desfase 55 si y sólo si X≡26602515 módulo 43046721. Es único y cumple 3^16(m+1)=2^16(2^39 X+252). 

 `RELOJ_SOCIO.md`, `lean/Diecinueve.lean`, `lean/SocioUnico.lean`, `evidencia/fechaAxiomas.txt` 

## F4-74 · medido 

 ¿Se recupera el ejemplo de B=19 sin iterar sobre un signo negativo? 

 Por traslación a entradas positivas, entre los centros de B=19 con L<40 aparece sólo (39,251,2). Se verificó la primera coincidencia con desfase 55 en el paso 2 para H=2,3,16,389 y 1024 en cinco ejemplos de cada duración. 

 `RELOJ_SOCIO.md`, `control/diecinueve.py`, `evidencia/74.txt` 

## F4-73 · demostrado 

 ¿Cuándo puede algún menor alcanzar una racha si se fija la diferencia entre los relojes? 

 Si 3^B divide x y 2^H divide x+1, toda cita T^D m=T^H x con 0<m<x exige w_D(m)>H+B. Para B>0 y P=D−H, la existencia en la familia equivale al centro de RELOJ_SOCIO.md con L≤P y 2^P<3^(B+P−L). Puede decidirse aun permitiendo cualquier H. 

 `RELOJ_SOCIO.md`, `lean/ImparesSocio.lean`, `lean/CentroSocio.lean`, `lean/ConstruyeSocio.lean`, `lean/FechaSocio.lean`, `evidencia/fechaAxiomas.txt` 

## F4-72 · medido 

 ¿Qué diferencias de relojes se pueden realizar al imitar la racha de −1 con ceros ternarios? 

 Para cada exponente B de 1 a 100 se calcularon centros y se realizaron encuentros a H=389 con 3^B dividiendo al origen y 2^389 dividiendo al origen más uno. En B=19 resulta un desfase de 55 y en B=100 uno de 201. 

 `RELOJ_SOCIO.md`, `control/encuentrosRacha.py`, `evidencia/72.csv`, `evidencia/72_ejemplos.csv` 

## F4-71 · demostrado 

 ¿Qué se conserva en los 6800 padres al añadir una cola arbitraria a los índices del panel? 

 Para cada padre P_r(t)=r+589824t, cada t₀<2^21 y q natural, P_r(t₀+2^532 q) tiene un socio menor y P_r(t₀+2^534 q) desciende en no más de 550 pasos. En el panel los plazos 548 del filtro y 550 del primer descenso son óptimos. 

 `CASILLAS.md`, `lean/PlazoPadres.lean`, `lean/EscalonPadres.lean`, `lean/DescensosPadres.lean`, `control/tablaPadres.py`, `evidencia/fechaAxiomas.txt` 

## F4-70 · medido 

 ¿Qué sobrevive en los 6800 padres al fijar en cero los bits por encima de los 21 primeros? 

 Para los 6800 padres y 0≤t<2^21, entre 14260633600 orígenes quedan 941 sin descenso al paso 389 y 700 pasan la criba con signo. Los máximos son 550 para el primer descenso y 548 para el descarte. 

 `CASILLAS.md`, `control/familiasPadres.py`, `control/lanzarPadres.py`, `control/ceros.cpp`, `control/bloquesCeros.cpp`, `evidencia/70.csv`, `evidencia/70.txt` 

## F4-69 · demostrado 

 ¿Qué ancho mínimo necesita un padre para que pase una clase entera hasta el corte? 

 Para cada padre, si W es el peso en 16, el ancho mínimo para pasar con todas las terminaciones hasta 389 es 246−W, más uno cuando W=11 y T^16 r es 2 módulo 3. En todo corte finito queda algún parámetro de cada padre. 

 `CASILLAS.md`, `lean/CasillasAbiertas.lean`, `evidencia/fechaAxiomas.txt` 

## F4-68 · medido 

 ¿Pasan todas las terminaciones de un mismo prefijo del parámetro? 

 En el piloto de base 212383 el primer ancho de t con todas las terminaciones admitidas hasta 389 es 236. Hay 234 clases de ese ancho y cada una aporta 2^137 clases del ancho 373. 

 `CASILLAS.md`, `control/casillasAbiertas.py`, `evidencia/68.csv`, `evidencia/68_piloto.csv` 

## F4-67 · demostrado 

 ¿Puede una clase ajena dejar una sucesión de fechas con señal que tienda a cero? 

 Para u,r positivos fijos, si p es la densidad de positivos que nunca llegan a 1 y p>0, la señal D(j) de dos impares supera p/100 en toda fecha suficientemente grande. Por tanto Collatz equivale a liminf D(j)=0 en cualquier progresión fija. 

 `TRANSPORTE.md`, `FECHA_COMUN.md`, `control/leyTernaria.py`, `evidencia/67.csv` 

## F4-66 · demostrado 

 ¿Qué queda garantizado para una traslación arbitraria de la variable de entrada? 

 Para k=M², los numeradores afines en a+z y b+z de las palabras leídas en a+r y b+r coinciden para todo z entero, con el mismo peso, salvo una fracción de r módulo 2^k a lo sumo 2^5200(1+√a+√b)/M. 

 `FECHA_COMUN.md`, `lean/TraslacionTernaria.lean`, `lean/FechaProgresion.lean`, `evidencia/fechaAxiomas.txt` 

## F4-65 · medido 

 ¿Coincidir en una fecha da igualdad de las aplicaciones afines en esa rama? 

 Entre 65536 pares (r,r+1) desde r=0 en fecha 16 se obtienen 25241 igualdades con el mismo peso y otras 10 con pesos distintos. 

 `FECHA_COMUN.md`, `control/traslacionTernaria.py`, `evidencia/65.csv` 

## F4-64 · demostrado 

 ¿Qué descenso se conserva al añadir una cola arbitraria por encima de la posición 484? 

 Para todo t₀<2^32 y q natural, P(t₀+2^485 q) desciende estrictamente en a lo sumo 501 pasos de T. Para P(1744070623) el primer descenso es exactamente 501. 

 `CEROS.md`, `lean/PlazoPiloto.lean`, `lean/DescensosPiloto.lean`, `evidencia/63.csv`, `evidencia/fechaAxiomas.txt` 

## F4-63 · medido 

 ¿Cuántos de los primeros 2^32 parámetros del piloto aún no bajaron en 389? 

 Para P(t)=212383+589824t con 0≤t<2^32 hay 65 parámetros sin descenso estricto en las primeras 389 iteraciones. El máximo del primer descenso es 501. 

 `CEROS.md`, `control/descensosPiloto.py`, `control/bloquesCeros.cpp`, `control/ceros.cpp`, `evidencia/63.csv` 

## F4-62 · demostrado 

 ¿Una observación de resto en una sola progresión detecta una clase ajena? 

 Para cualesquiera u,r positivos fijos, Collatz equivale a D(j)→0 en la progresión ui+r. Si p es la masa de clases con mínimo mayor que uno y p>0, para B grande hay más de Bp/8 fechas en [12B,128B) con D(j)>p/4096. 

 `FECHA_COMUN.md`, `lean/MarcaPositiva.lean`, `lean/DosImpares.lean`, `lean/FechaComun.lean`, `evidencia/fechaAxiomas.txt` 

## F4-61 · medido 

 ¿Puede reaparecer la marca en las casillas que alcanzan 389? 

 En las 35 casillas de F4-58, tomando las primeras 256 prolongaciones de cada una, se observan 64 marcas en 389 y en todas hay alguna marca después de la primera fecha vacía desde 389. La última llegada es en 2949. 

 `FECHA_COMUN.md`, `control/fechasComunes.py`, `evidencia/61.csv`, `evidencia/58.csv` 

## F4-60 · medido 

 ¿Basta una primera fecha sin dos impares consecutivos en el piloto? 

 En los primeros 16384 parámetros del piloto 212383+589824t hay cero sitios de resto 3 módulo 4 en 448 y uno en 451. La última primera llegada a 1 es en 461. 

 `FECHA_COMUN.md`, `control/dosImpares.py`, `evidencia/60.txt` 

## F4-59 · demostrado 

 ¿Qué cuantificadores sobre los bits adicionales bastarían para todos los padres? 

 Collatz equivale a que para cada B natural haya K de modo que para todo padre r y cada t<B la criba de Letras descarte Pᵣ(t) a más tardar tras K bits adicionales. Descartar un t asegura socio menor para todo t+2^K q. 

 `CEROS.md`, `lean/ColaCeros.lean`, `evidencia/fechaAxiomas.txt` 

## F4-58 · medido 

 ¿Qué ocurre cuando los siguientes bits del mismo parámetro son ceros? 

 Para P(t)=212383+589824t quedan exactamente 35 de los 2^32 primeros parámetros a fecha 389. En 494 ya no sobrevive ninguno por peso y signo. Todo P(t+2^478 q), t<2^32 y q natural, tiene socio menor. 

 `CEROS.md`, `control/ceros.cpp`, `control/bloquesCeros.cpp`, `control/ceros.py`, `evidencia/58.csv`, `control/visitaCorta.py`, `evidencia/visita75.txt` 

## F4-57 · medido 

 ¿Qué fracción exacta queda si se exige la regla de signo y se deja libre el estado final? 

 Para las 6800 progresiones Pᵣ(t)=r+589824t, la criba de peso y signo a fecha 389 deja menos de 0,788 casillas por millón en cada padre y cerca de 8,4632 por mil millones en el piloto r=212383. 

 `CEROS.md`, `control/ceros.py`, `evidencia/57.csv` 

## F4-56 · demostrado 

 ¿Qué límite queda para los regresos cuando el ancho crece sin cota? 

 Para p=log₃2 y β=H₂(p), la imagen del intervalo desde cero de longitud 2^H a reloj común O(H log(H+2)) tiene tamaño O(2^(βH)/(1+H)^(3/2)). En un conjunto sin reuniones a reloj igual, la suma de x^(−β) sobre los positivos queda uniformemente acotada. 

 `REGRESOS.md`, `lean/PrimerCruce.lean`, `evidencia/55.csv` 

## F4-55 · medido 

 ¿Qué presupuesto da una barrera que cede en el medio y se endurece en cada reinicio? 

 Para h=512, a 6369 pasos o después el techo es menor que 2^485 y a lo sumo 5306 por cada 10^12 entradas. Coincidieron las dos tablas en todos los anchos consultados. 

 `control/regresos.py`, `control/barrera.py`, `evidencia/55.csv`, `evidencia/55.txt` 

## F4-54 · demostrado 

 ¿El número de imágenes se controla tras la primera bajada aunque se abandone el intervalo más tarde? 

 Se puede reservar un presupuesto por ancho y pagarlo una sola vez por primera fecha de bajada. En Lean la misma cota sirve a cualquier conjunto de entradas con imágenes distintas a la fecha fijada y a todas las visitas de una órbita inyectiva, incluidas las no consecutivas. 

 `lean/Regresos.lean`, `lean/PalabrasBarrera.lean`, `lean/PrimerCruce.lean`, `evidencia/axiomas.txt` 

## F4-53 · medido 

 ¿Sirve pagar un descenso a un intervalo menor aunque el camino vuelva a salir de él? 

 Con base cuatro y h=12 se contaron 2510 palabras que pasan la barrera. La cota recursiva da 2887 imágenes tras 24 pasos y se observaron 508. Para h=128 la cota de la prueba ya queda por debajo del uno por ciento. 

 `control/regresos.py`, `evidencia/53.txt` 

## F4-52 · demostrado 

 ¿Qué dato de la costura se pierde si se sustituye el mínimo de una clase por una visita? 

 La marca de visita a 11 separa 11 de 17, pese a que 17 es el siguiente sitio de 11. Las dos ramas llegan a 1. La marca por mínimo coincide al dar cada paso. 

 `../zorro20261213/cruce20261218/BLOQUES.md`, `../zorro20261213/cruce20261218/LEY.md`, `evidencia/52.txt` 

## F4-51 · demostrado 

 Si se espera sin límite tras 46, ¿cuánta carga alcanza la visita de un paso antes de bajar del origen? 

 La fracción del resto tras precios y cinco casas está entre 34,079656019091318542 y 34,079656019091319250 por ciento. La cobertura combinada queda entre 99,939754869635186136 y 99,939754869635186138 por ciento. 

 `control/relojUno.py`, `evidencia/43.csv`, `evidencia/51.csv`, `evidencia/51.txt` 

## F4-50 · demostrado 

 ¿El signo heredado por la palabra del Ratón permite pasar del árbol binario a las frecuencias de enteros? 

 Para todo n, u impar múltiplo de 3, sitio unidad, s≤1 y w+s≥31 en 46, la densidad inferior en t de signo s y visita de reloj uno con socio menor es ≥m/928. Para restos 1 y 2, m da 192 y 95 si w+s=31, 80 y 88 si vale 32, 80 y 80 si supera 32. 

 `lean/SaldoSigno.lean`, `lean/Terminal.lean`, `lean/DensidadAlta.lean`, `lean/SeisEstados.lean`, `evidencia/axiomas.txt` 

## F4-49 · demostrado 

 ¿Qué da la tabla de visitas de un paso al resolver el signo de cada una de las 62 llegadas a 46? 

 La fracción adicional es como mínimo 269630220020945288011/1284518431150203896880 del resto de precisión creciente tras las cinco casas. El piso global es 1404507787538503102232347/1405522675749632360841216, aproximadamente 99,92779282549903 %. 

 `control/signo46.py`, `evidencia/43.csv`, `evidencia/49.txt` 

## F4-48 · demostrado 

 ¿Se puede garantizar una visita alta de reloj uno en una fracción fija aun si la pendiente de la clase es arbitrariamente grande? 

 Sí. Para n+bt y sitio y+at, a impar múltiplo de tres, b par positivo, y unidad, a≥2b, la fracción de clases con visita antes del descenso se aproxima por abajo a 4/29 o más. Lean da conjuntos de terminaciones y su garantía con error 1/u. 

 `lean/TablaAlta.lean`, `lean/ColaAlta.lean`, `lean/RamasAltas.lean`, `lean/CuentaAlta.lean`, `evidencia/axiomas.txt` 

## F4-47 · medido 

 ¿Una función de la pendiente y el resto puede certificar una cota conjunta sin cortar la espera? 

 Con 104 intervalos el ensayo da 160587 por millón desde dos. Al simplificar aparecen nueve intervalos candidatos con denominador 29 y mínimo cuatro desde dos. 

 `control/potencial.py`, `evidencia/47.csv`, `evidencia/47.txt` 

## F4-46 · medido 

 ¿Con qué proporción mínima llega un visitante de un paso a una trayectoria que entra en la franja de pendientes de dos a cuatro? 

 En 24 pasos y sin bajar debajo de uno, el ensayo da 618023/4194304 en el peor resto y punto de partida. En seis son 1/16. A 96 la cota calculada supera 16,19 %. 

 `control/franja.py`, `evidencia/46.txt` 

## F4-45 · demostrado 

 ¿Qué parte de la salida era ya conocida y qué cobra realmente la garantía inversa en λ? 

 Con p=4 se recuperan 64t+15 y 32t+7 de Prefijo en pie. Las restricciones de signo y las longitudes variables son las que permiten aplicar y sumar el resultado en este corte. 

 `TRAS_CORTE.md`, `../zorro20261213/PREFIJO_EN_PIE.md`, `../zorro20261213/FECHA_DE_UN_PASO.md`, `evidencia/45.txt` 

## F4-44 · demostrado 

 ¿Coinciden la ponderación por pendiente y el recuento de las palabras físicas de la franja? 

 Sí. La cita alta añade 51743806139217830715532753/34693528311098179734691343499264 sobre F4-37. El piso conjunto es 242633113530580052518345372469431/242854698177687258142839404494848. 

 `control/doble46.py`, `evidencia/43.csv`, `evidencia/43.txt`, `evidencia/44.txt` 

## F4-43 · medido 

 ¿Cómo se distribuye la carga de las citas altas entre los supervivientes de precisión creciente? 

 Los dos recorridos coinciden en 432035 filas no nulas. Al reagrupar hay 62 estados finales con masa y el primer cálculo del piso global da 99,90875834448750 %. 

 `control/agrupar46.py`, `control/pesoInicial.cpp`, `control/sitios.cpp`, `control/citasFisicas.cpp`, `evidencia/43.csv`, `evidencia/43.txt` 

## F4-42 · demostrado 

 ¿En cuáles de los 6800 padres hay una ganancia neta de la cita alta más allá de la unión en 46? 

 En todos. Ya con el prefijo de unos desde 16 se añaden 1838153487559/104080584933294539204074030497792 del total. Las entradas por −5 que aportaban a F4-31 son disjuntas de la nueva regla aplicada en 46. 

 `control/separar.py`, `evidencia/39.csv`, `evidencia/28.csv`, `evidencia/42.txt` 

## F4-41 · demostrado 

 ¿Toda clase física que conserve el precio mínimo del centro y del lado contiene una progresión de citas altas tras el corte? 

 Sí para h con 2^h<3^w y 3·2^h≤3^(w+s), sitio de resto uno o dos y S=s. Lean da la misma escala para toda espera p≥4 y una progresión con paso explícito dentro de la clase, incluso fijando restricciones ternarias. 

 `lean/Mitad.lean`, `lean/Preparar.lean`, `lean/Escala.lean`, `lean/TrasCorte.lean`, `evidencia/axiomas.txt` 

## F4-40 · medido 

 ¿Se puede respetar el signo del corte, volver a la franja de n a 2n y reunirse con la mitad entera del sitio? 

 En 54400 trayectorias, 6800 por cada combinación de corte y longitud, se consigue reunión. Para p≥4 en los ensayos se permanece a altura al menos n. En H=30 y p=3 bajan 385. Se probaron también 6600 bordes de los dos restos y signos. 

 `control/trasCorte.py`, `evidencia/39.csv`, `evidencia/40.txt` 

## F4-39 · medido 

 ¿Se puede señalar una terminación concreta por casa que llegue a la última consulta de 30 con masa derecha? 

 En las 6800 sirve T^16(n)≡−1 módulo 2^14. La menor masa derecha es 3572044 de 4782969 partes en 68347. En 4885 también queda masa izquierda. 

 `control/ciudad30.cpp`, `control/ciudad30.sh`, `control/masasUnos.py`, `evidencia/39.csv`, `evidencia/39.txt` 

## F4-38 · medido 

 ¿Queda en cada casa una masa con continuaciones tras borrar las dos imitaciones conocidas? 

 Al retirar los casos de peso 20 y signo 0 y hasta tres terminaciones exclusivas por casa se conserva un margen de 995454281 unidades en la peor, 212383. En las 670 el peor margen es 8406644651, de 100351. 

 `control/margenCasas.py`, `evidencia/33_final.csv`, `evidencia/28.csv`, `evidencia/38.txt` 

## F4-37 · demostrado 

 ¿Cuánto se añade realmente a la cuenta del paso 46 descontando ambas construcciones? 

 La unión cubre al menos 4707694971855129852455/4712001307589763661824 de los positivos por reunión con menor. La cuenta redondeada es 99,90860919907434 %. 

 `control/citasFisicas.cpp`, `control/sumarCitas.py`, `evidencia/36.txt`, `evidencia/37.csv`, `evidencia/37.txt` 

## F4-36 · medido 

 ¿Qué aportes de las dos imitaciones mantiene la precisión creciente a 46? 

 En las cinco casas pasan 2243, 433, 90, 18, 4 y 1 terminaciones con signo por casa. El otro aporte se conserva en los mismos 6130 padres. 

 `control/cruceCitas.py`, `evidencia/16.csv`, `evidencia/28.csv`, `evidencia/33.csv`, `evidencia/36.txt` 

## F4-35 · demostrado 

 ¿Conservamos todas las congruencias útiles y alcanza longitud 25 al consultar los sitios hasta 46? 

 Lean verifica el aumento de precisión por impar, ambas transformaciones laterales y la existencia de un visitante positivo desde una congruencia. Para j≤46 y W≥d+13 toda marca estricta tiene visitante de hasta 25 pasos. 

 `lean/Precision.lean`, `evidencia/axiomas.txt` 

## F4-34 · demostrado 

 ¿Da la lectura física de todas las terminaciones exactamente los mismos supervivientes por estado y peso? 

 Sí en 11664 celdas. Ambas cuentas dan 5536717434495277599 unidades pendientes a 46. El piso global de reunión con menor es 99,90860919806094 %. 

 `control/sitios.cpp`, `control/celdas.py`, `evidencia/33_final.csv`, `evidencia/33.csv`, `evidencia/34.txt` 

## F4-33 · medido 

 ¿Hasta dónde llega la precisión aportada por los 16 pasos físicos siguientes al 30? 

 Con techo 22 quedan 5536717434495277599 unidades al corte 46. Coincidencia con F4-32 para los tres primeros techos. Una misma continuación sirve para los doce pesos de partida. 

 `control/pesoInicial.cpp`, `evidencia/33.csv`, `evidencia/33_final.csv` 

## F4-32 · medido 

 ¿Proporciona alguna visita más conservar las nuevas cifras ternarias tras cada impar? 

 El ensayo hasta 46 reproduce la cuenta D=6. Con tope 7 descuenta 5749389610310779 unidades y con 8 descuenta 11287392094671571. 

 `control/creciente.py`, `../zorro20261213/cruce20261218/evidencia/per30.csv`, `evidencia/32.txt` 

## F4-31 · demostrado 

 ¿Qué aporta la unión de las salidas si sólo pedimos reunión con menor? 

 En 46 hay ganancia desde k=10,9,9,8,8 para pesos 11 a 15. El total añade 5942576603/14136003922769290985472 a F4-17. La densidad cubierta supera el 99,908214078397 %. 

 `control/acortar.py`, `control/persisten.py`, `evidencia/28.csv`, `evidencia/17.csv`, `evidencia/31.txt` 

## F4-30 · medido 

 ¿Cuántas vueltas consume realmente el encuentro frente a la imposición de altura? 

 En seis representantes por cada k=0 a 29, todas las parejas de visitantes desde k=1 llegaron. Hay salidas más allá del corte 46 desde k entre 6 y 9 según el peso. 

 `control/cortas.py`, `control/entrada.py`, `evidencia/30.txt` 

## F4-29 · demostrado 

 ¿Se mantiene la ganancia tras las consultas de la criba hasta 46? 

 En los 6130 padres se mantiene hasta 93. A 46 la unión k≥26 añade 147789321979/254651607996366594394385971407589736448 de los positivos, sin solape con F4-15. 

 `control/persisten.py`, `evidencia/28.csv`, `evidencia/29.csv`, `evidencia/29.txt`, `../zorro20261213/cruce20261218/CODIGOS.md` 

## F4-28 · demostrado 

 ¿En qué casas aporta algo la entrada de F4-27 frente a las consultas de 16 y 30? 

 Al fijar el signo de 30 en uno, 6130 de las 6800 casas tienen parte de la entrada fuera de las marcas. En 670 las marcas ya bastan. Quedan 25793061679 unidades ternarias. 

 `control/ciudad30.cpp`, `control/ciudad30.sh`, `evidencia/28.csv`, `../zorro20261213/cruce20261218/LATERALES.md` 

## F4-27 · demostrado 

 ¿Se puede elegir la cita en cada uno de los 6800 padres durante una excursión que todavía no baja? 

 Para cada r en QuinceMenos.pendientes, cada k≥26, s≥0 y f∈{1,3}, una progresión infinita de t da reunión con un positivo menor en el reloj 16+d+3k+5+s+2 sin bajar de n hasta entonces. Los sitios anteriores son distintos. 

 `lean/PadresCiudad.lean`, `lean/Ciudad.lean`, `lean/EntradaCiudad.lean`, `lean/EncuentroElegido.lean`, `lean/Altura.lean`, `lean/Cuatro.lean`, `../zorro20261213/QuinceMenos.lean`, `../raton20261212/Contraofensiva.lean`, `evidencia/axiomas.txt` 

## F4-26 · medido 

 ¿Se puede elegir también la espera final y el lado sin descender antes del encuentro? 

 En las seis clases de peso, 47600 casos con k≥26 se mantuvieron a altura al menos n hasta la cita. Para k=25, s=0 y signo 3, bajaron antes 2465 de los 6800. 

 `control/encima.py`, `evidencia/26.txt` 

## F4-25 · medido 

 ¿Puede entrar cualquiera de los padres al caso de F4-24 sin un vecino sincronizado? 

 En cada padre se escogió una entrada por k=9,10,11,12. Los dos testigos sirvieron en los 27200 casos. Se observaron seis pesos y bastaron de cero a ocho mitades después de 16. 

 `control/entrada.py`, `evidencia/25.txt` 

## F4-24 · demostrado 

 ¿Sirven las cuatro visitas para toda la progresión cuando a=4v+2? 

 Sí. Se prueban las cuatro llegadas con precio menor y, para a≡2 módulo 4, la reunión para cualquier k≥3 mediante las tres cimas v, 3v+2, 9v+8. 

 `lean/Cuatro.lean`, `lean/Relevo.lean`, `../zorro20261213/TresCimas.lean`, `evidencia/axiomas.txt` 

## F4-23 · medido 

 ¿Cuatro visitas a números próximos a a tienen precio y reloj correctos? 

 81920 pares dan 327680 visitas desde positivos menores. En 20480 casos a≡2 módulo 4, la mitad usa a+1 y la otra mitad a−2. 

 `control/cuatro.py`, `CUATRO.md`, `evidencia/23.txt` 

## F4-22 · medido 

 ¿Se puede cambiar de visitante igualando las constantes relativas a V=4a+5? 

 En 10240 valores de a menores que 2^15 que quedan fuera de F4-20 aparecen 7808 coincidencias formales. La primera, con g=5 y e=−1, sugiere un visitante de a−2. 

 `control/coeficientes.py`, `evidencia/22.txt` 

## F4-21 · demostrado 

 ¿Se transmite la fusión de Tejonas al relevo sin perder la uniformidad cuando crece k? 

 En cada bloque de 2^H índices de una salida hay exactamente F_H fusiones de a con a+1 en H, uniformemente en el padre, k≥9 y el inicio del bloque. 

 `BLOQUES.md`, `../gao20260920/formal/Tejonas.lean`, `../gao20260920/Martas.md`, `lean/Relevo.lean` 

## F4-20 · demostrado 

 ¿Permite una cita de a con a+1 resolver el origen aun si a>n? 

 Para todo k≥9 el relevo transfiere la reunión con a+1 o la salida de Tres Cimas a n. El lado derecho ya se reúne con n−1. Tres condiciones explícitas bastan. 

 `lean/Relevo.lean`, `lean/SegundaVuelta.lean`, `../zorro20261213/TresCimas.lean`, `evidencia/axiomas.txt` 

## F4-19 · medido 

 ¿Se puede cambiar de socio a partir de la novena vuelta? 

 En 81920 pruebas sobre ocho longitudes hasta 256 vueltas, el origen 4^k u−1 visita a+1 y es menor. Se contrastaron tres reglas disjuntas. 

 `control/relevo.py`, `control/cinco.py`, `../zorro20261213/TresCimas.lean`, `evidencia/19.txt` 

## F4-18 · demostrado 

 ¿Se recupera la ganancia de 46 leyendo orígenes físicos? 

 Coinciden las 59101046781 unidades. Los 2246, 433, 98, 19, 4 y 1 finales admitidos por padre tienen signo derecho en la fecha de su salida. 

 `control/fisico.py`, `control/ganancia.py`, `evidencia/16.csv`, `evidencia/17.csv`, `evidencia/18.txt` 

## F4-17 · demostrado 

 ¿Queda ganancia frente a la criba de los 6800 en 46 y hasta 128? 

 A 46 se añaden 59101046781 unidades de las 69845164471458201600 de los padres. El porcentaje global supera el 99,90821407835 %. 

 `control/ganancia.py`, `evidencia/17_estados.csv`, `../zorro20261213/cruce20261218/evidencia/plazos.csv`, `evidencia/17.csv` 

## F4-16 · demostrado 

 ¿Qué proporción de las nueve clases ya estaba cubierta en el corte 30? 

 Las tres primeras se incluyen en la base. En el piloto cada una de las otras seis deja 3791597 de 4782969 partes fuera de la prueba lateral anterior. 

 `control/cortes.cpp`, `control/cortes.sh`, `../zorro20261213/cruce20261218/LATERALES.md`, `evidencia/16.csv` 

## F4-15 · demostrado 

 ¿Hay una reunión con menor en las nueve primeras salidas del segundo baile? 

 Para n≡15775 módulo 65536 la condición Vuelta n k b da a<n si k≤8 y n<a si k≥9. Hasta ocho inclusive el sitio central se reúne con a o con una visita de n−1. 

 `lean/SegundaVuelta.lean`, `../zorro20261213/TresCimas.lean`, `evidencia/axiomas.txt` 

## F4-14 · medido 

 ¿Las otras cuatro familias comparten el umbral y la elección del visitante? 

 81920 pares, cinco padres, k de 0 a 127 y 128 parámetros por clase. Se cumplen la ecuación de precio y la alternativa de las tres cimas. 

 `control/cinco.py`, `../zorro20261213/padres_tres_20261215.txt`, `evidencia/14.txt` 

## F4-13 · medido 

 ¿Siempre es menor la visita izquierda tras repetir 110 y salir por 100? 

 Es menor de 0 a 8 vueltas. De 9 a 14 se agota la búsqueda afín fija sin visita a ese sitio. De 15 a 18 se alcanza el tope. 

 `control/segunda.py`, `evidencia/13.txt` 

## F4-12 · demostrado 

 ¿Cuáles son las primeras reuniones equilibradas en cada terminación de tres bits? 

 Con 22 bits adicionales quedan identificadas 813637 de 4194304 clases con encuentro hasta 38. Hay casos en las ocho terminaciones. 

 `control/traslacion.py`, `evidencia/12.txt` 

## F4-11 · medido 

 ¿Basta comparar directamente el piloto con n−1 hasta 31? 

 De 32768 orígenes, 4952 se encuentran con igual peso y reloj. En 598 la reunión precede a todo descenso estricto. 

 `control/vecinos.py`, `evidencia/11.txt` 

## F4-10 · demostrado 

 ¿Cuándo coinciden los finales de las imitaciones a −5 y −1? 

 En n≡3 módulo 4, cuatro pasos desde T³n con −5 equivalen a n≡31 o 123 módulo 128. Ambas ramas terminan en 7+h y las alturas tienen fórmulas exactas. 

 `lean/SalidasJuntas.lean`, `evidencia/axiomas.txt` 

## F4-09 · medido 

 ¿Qué cambia en el denominador al rotar la palabra? 

 En 32752 palabras hasta 14 pasos, al reducir la raíz se conserva el denominador en toda rotación. Las dos vueltas de 7 pasos se realizan con 3x+101. 

 `control/denominador.py`, `evidencia/09.txt` 

## F4-08 · demostrado 

 ¿Qué ocurre en 3x+1 para cualquier longitud y el mismo número de impares que en una vuelta hermana? 

 Para todo k positivo y todo origen positivo, el retorno del 5x+1 fuerza descenso estricto en 3x+1. El retorno de 3x−1 fuerza ascenso estricto. Basta la igualdad de pesos. 

 `lean/EntreMapas.lean`, `evidencia/axiomas.txt` 

## F4-07 · medido 

 ¿Alguna palabra compatible con un retorno de 5x+1 da una raíz positiva entera en 3x+1? 

 Se recorrieron 8388584 palabras con algún impar. En 2368142 se cumple 2^k>5^w. Ninguna de esas raíces de 3x+1 es entera, aunque 761312 superan uno. 

 `control/vueltas.py`, `evidencia/07.csv` 

## F4-06 · refutado 

 ¿Queda por debajo de uno toda rotación trasladada de la vuelta de 13? 

 En 3x+1 la palabra que sale de 13 en 5x+1 exige 19/101. Rotar hasta 208 exige 304/101, mayor que uno. En 3x−1 el 5 da 110 y exige −5 al trasladarlo. 

 `control/especie.py`, `evidencia/06.txt` 

## F4-05 · medido 

 ¿Cuántos hijos prolongan simultáneamente las copias? 

 Para −59/27 y −5, exactamente uno en cada extensión de 7 a 512 bits. Se comprobaron 2024 hijos. 

 `control/raices.py`, `evidencia/05.txt` 

## F4-04 · medido 

 ¿Qué relación conservan las dos alturas al salir? 

 En 870400 pares se observaron 131840 y 35840 entradas de los dos tipos. Los dos relojes y los exponentes concuerdan con la fórmula del piloto generalizada. 

 `control/ciudad.py`, `../zorro20261213/padres_tres_20261215.txt`, `evidencia/04.txt` 

## F4-03 · demostrado 

 ¿Cuántos padres tienen las entradas compatibles? 

 En la lista cerrada hay 1030 con factor 3 y 280 con factor 9. Cinco salen en la fecha 15 y diez llegan al menos a 16. 

 `control/barrios.py`, `../zorro20261213/padres_tres_20261215.txt`, `evidencia/03.txt` 

## F4-02 · medido 

 ¿Se mantiene la relación de alturas al salir? 

 En 1048576 pares, Y=3X+7 en 16. En 17 dan TX+3 o 9TX+11 para el vecino, mitad en cada caso. 

 `control/pareja.py`, `evidencia/02.txt` 

## F4-01 · medido 

 ¿Cuándo se separan los dos vecinos de sus fantasmas? 

 En 212383 y 212382 las copias duran 12 y 8 pasos desde 3 y 7. Ambas acaban en 15. Los cocientes impares son 175 y 525. 

 `control/escena.py`, `../zorro20261213/cruce20261218/lean/BailesFijos.lean`, `evidencia/01.txt` 

