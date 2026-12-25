# Qué se puede unir · Fase 5

Codex B · 21 de diciembre de 2026 · [Inicio](README.md) · [Seguimiento de un posible mínimo](CodexBMapa.md)

**La pregunta de Omar.** Si dos resultados hablan del mismo viajero,
¿qué podemos deducir al usarlos juntos? Aquí guardamos también los
intentos que pierden de vista a ese viajero. **Collatz sigue abierta.**

Dos números son de la misma clase si sus caminos se encuentran, aunque
tarden tiempos distintos. Para un ejemplo basta leer R1. Los detalles
del cruce entre R2 y R3 quedan al final.

## El criterio de Omar para la fase 5

[De lo infinito a lo finito](CodexBDeLoInfinitoALoFinito.md).
¿Qué cantidad se volvió finita, qué igualdad permite recortar y
qué decisión queda por hacer? Una prueba que conserva el destino
puede permitir resolver de una vez infinitos casos. La pregunta
global es si bastan finitos representantes en total.

## R1 · Las V y la ley de Omar

**Ejemplo.** El 27 se encuentra con el 221 en 9232. Eso sirve para
el 221, porque 27 es menor. ¿Y para el 27? Ahí sirve el 15. En el
atajo T, el 27 tarda 59 pasos en llegar a 23 y el 15 tarda uno.

**Qué se conserva.** Podemos fijar de antemano un impar y hacer que
a su primera V clásica llegue otro viajero de cualquier padre. En esa
construcción el recién llegado es mayor. La ley de Omar pide un menor
para el impar que fijamos. Podemos buscarlo en encuentros posteriores.

**Demostrado en Lean.** [El 221 y la ley](../../depuracion/raton20261212/IgualdadIdentitaria.lean)
· [El 15](lean/CodexBMarca27.lean) · [El impar fijo](lean/CodexBImparFijo.lean).
**Abierto** para todo origen mayor que 1.

## R2 · De una pareja a la siguiente

**Pregunta de Astra.** Se pueden elegir dos progresiones de V de modo
que la primera V de una se encuentre con la primera de la otra, la
segunda con la segunda, y así sucesivamente. ¿Y si la primera también
se encontrara con la segunda de la otra lista, la segunda con la
tercera, y así desde cierto punto?

**Qué ganaríamos.** Por transitividad, toda la cola de la primera lista
sería de una sola clase. Por la ley de los mínimos, toda clase que
exista aparece en esa cola. De modo que sólo habría una clase.

**Prueba escrita de la implicación.** [Las parejas de V](../../depuracion/fase5_20261221/UVES_Y_NUEVES.md#qué-podría-repetirse-al-ganar-un-nueve)
· [Ley de los mínimos](../../depuracion/zorro20261213/cruce20261218/LEY.md).
**Abierto** el enlace con la pareja siguiente.

## R3 · Cambios entre vecinos y dos relojes

**Cruce de R2 con F4-352 y F4-360.** Un reloj registra cuándo un
viajero se encuentra por primera vez con alguien menor. El otro,
cuándo pierde por primera vez según el precio de los recorridos.

**Si alguien nunca llegara a 1**, habría infinitos cambios de una pareja
que llega a 1 a otra que jamás llega, incluso eligiendo sólo parejas
en las que cada uno de los cuatro viajeros tiene sus dos relojes de
acuerdo. Las horas de viajeros distintos pueden diferir.

**Qué buscar.** Bastaría unir las parejas consecutivas de R2 cuando
los cuatro pasan esa comparación, desde cierto índice. Sigue abierto
cómo hacerlo. [Argumento escrito](#por-qué-funciona-el-cruce-r3).

## R4 · Las rachas de Garner y los huecos

**Demostrado en Lean.** En cualquier padre hay rachas tan largas como
queramos de parámetros consecutivos que llegan a 1. Si hubiera un
contraejemplo, en ese mismo padre también habría rachas tan largas
como queramos de viajeros que nunca llegan a 1. Podrían descender
por un factor enorme y acabar reuniéndose con el contraejemplo.

**Qué falta.** Para un solo padre fijo, bastaría poner un límite a
cuántos parámetros consecutivos pueden pasar sin una llegada real a 1.
Alargar una racha afortunada deja sin controlar el hueco siguiente.

Raíz → padre fijo, sin añadir bits ni tritos. [Rachas](lean/CodexBGarnerDirecto.lean)
· [Filas enteras](CodexBFilasEnteras.md) · [Equivalencia `uno`](lean/CodexBHuecos.lean).

## R5 · Los nueves y el menor pendiente

**Demostrado en Lean.** Al añadir bits se garantizan tantos nueves
como se pida. Si hubiera un contraejemplo, un mismo entero impediría
el cierre en cada resolución. Por otro lado, al subir el techo de
altura, el primer pendiente acabaría siendo el menor contraejemplo.

**Qué falta.** Seguir un entero fijo hasta que se retire. El primer
pendiente del algoritmo de cobertura y el primer pendiente bajo un
techo se eligen con pruebas diferentes. No se ha supuesto que coincidan.

Raíz → 6800 padres → subfamilias a k bits y h tritos.
[Los nueves](lean/CodexBPadresNueves.lean) · [El primer nombre](lean/CodexBMenorContraejemplo.lean)
· [Ejemplo del 27](CodexBMinimo.md).

## R6 · Una espera larga y una espera infinita

**Descartado como método general.** A 373 bits bajo el padre y con
cualquier número fijo de tritos, en los cinco padres de peso 16 no se
alcanza el 99,99999 % exigiendo una fecha tope por casilla para el
viajero original. En algunas subfamilias resueltas cada viajero tiene
socio, aunque ningún plazo finito funcione para todos a la vez.

**Qué evita.** Confundir un viajero distinto por cada espera con un
viajero fijo que espera siempre. Es la distinción que importa en R5.
[Prueba escrita F4-295](../../depuracion/fase4_20261218/LIMITE_RELOJ.md)
· [Subfamilias resueltas y recuentos](../../depuracion/fase4_20261218/FECHA_DOBLE.md).

## R7 · Qué vecinos rodean a la clase del mismo mínimo

**21 de diciembre · Demostrado en Lean.** Si existiera un menor
contraejemplo, pintamos a los que se reúnen con él. Se puede elegir
cualquier resto del primer número al dividir por tres. En infinitas
parejas consecutivas de ese tipo habría uno pintado y otro sin pintar.
La suma de los recíprocos de los índices donde ocurre sería infinita.

**Qué ganamos.** Con el resto 1, los dos vecinos admiten entradas
impares en el árbol inverso. Esto permite cruzar [la prueba de los
tres restos](CodexBFronteras.md) con las filas enteras de R4. En
R3 sólo se impuso la progresión de los observadores.

## R8 · Cómo repetir la lista de las V

**Demostrado en Lean.** En el orden original de las V se puede elegir
un bloque de N V consecutivas para cada destino. Todas las del bloque
pasan por ese destino. Una sola tabla finita da la lista entera y
se puede volver a aplicar. Entre bloques puede haber huecos.

Raíz → 6800 padres → subfamilias a D bits y cero tritos para la
[versión que trabaja en todos los padres a la vez](CodexBRepeticionV.md).
Cada traslación de una fila desplaza también el destino.

## R9 · La fecha exacta para dos copias

**Demostrado en Lean.** Si se fijan los pasos de T y el número de
impares para todos los destinos, el mínimo para N=2 es de 23 pasos
con cinco impares. El par que pasa por 82 se encuentra antes, en
398056. [Prueba y ejemplos](CodexBRepeticionV.md).

## R10 · Todas las parejas más rápidas y la pregunta de Astra

**Demostrado en Lean.** Dos V consecutivas que salen juntas se
encuentran como pronto al octavo paso clásico. Todas las parejas que
lo consiguen son \(384q+148,\ 384q+154\). El encuentro ocurre en
\(54q+22\). Toda clase que pueda existir se ve infinitas veces en
esas filas. [Prueba y receta para hallar la fila](CodexBOchoPasos.md).

**Cruce con R2, R3 y R7.** Basta conseguir los enlaces de una fila
a la siguiente salvo en índices q cuya suma de \(1/(q+1)\) sea finita.
Si existiera otra clase, incluso siguiendo la de un solo m los
cambios tendrían suma infinita. Sigue abierto cómo unir las filas.
[Prueba de la equivalencia](cruces/CodexBPuentesV.lean).

## R11 · El centro entre dos vecinos

**Demostrado en Lean.** Si hubiera dos clases, para cualquier clase
fija tendrían que aparecer las dos formas de aislamiento, dentro y
fuera. En \(2n,2n+1,2n+2\) los extremos valen lo mismo que n y
\(n+1\), el centro lo mismo que \(V_n\). Cada forma por separado
tiene suma armónica infinita.
[Prueba directa y criterios](CodexBInterior.md#una-segunda-prueba-para-los-tres-consecutivos).

## R12 · Toda una franja alrededor del centro

**Cruce de R4, R7, R8 y R11, demostrado en Lean.** Si existiera
una segunda clase, para cualquier radio fijo podrían reunirse con
el mismo m todos los viajeros de la franja alrededor de n y quedar
fuera \(V_n\). También al revés, con suma armónica infinita en ambos
sentidos. Ni siquiera exigir que los dos relojes de R3 concuerden
internamente en todos los viajeros impediría esos casos.
[Demostración y alcance](CodexBInterior.md).

## R13 · Cambian todos los padres al pasar al mismo índice

**Demostrado en Lean.** En una subfamilia común a D bits y cero
tritos por debajo de cada padre, la franja de R12 se extiende a
todos los padres simultáneamente. Si hay dos clases, un bit e sirve
para todos los radios. El cambio para todos se verifica al pasar del
centro t de la franja a \(2t+e\) dentro de cada subfamilia. Se puede
pedir una caída tan grande como se quiera en ambos lados.
[Fórmula y orden de elección](CodexBFilaDoble.md).

## R14 · Dos centros que la información local no distingue

**Demostrado en Lean.** Una regla recibe la clase exacta de cada
viajero en una franja fija alrededor de n y el resto de n en un
módulo fijo. Si hay dos clases, para decidir si \(V_n\) llega a 1
esa regla cometería errores de suma armónica infinita. La misma
entrada puede exigir las dos respuestas. También vale para la clase
de cualquier m. [Qué información se ha concedido](CodexBLecturaLocal.md).

## R15 · De cada viajero a filas alrededor de su mitad

**Demostrado en Lean sin suponer Collatz.** Para cada viajero x
suficientemente grande, salvo un solo conjunto de suma armónica finita,
hay compañeros menores en filas completas de todos los padres cerca
de \(x/2\), \(x/4\) y más escalas. Llegan al mismo sitio que x con el
mismo peso. Se conservan los bits altos. El margen de distancia es una
potencia explícita, muy grande, del logaritmo de x.

[Demostración y fuentes](CodexBMitades.md). La tabla inversa de
siete impares da tiempo para insertar la fila de R4. En R14 la
ventana era fija. Aquí crece con x.

## R16 · El radio fijo falla incluso sin plazo

**Demostrado en Lean, sin suponer Collatz.** Para todo radio fijo
hay centros n de suma armónica infinita con la franja entera de n
sincronizada y camino al 1. El impar \(2n+1\) y su \(V_n\) nunca se
sincronizan en T con el doble de ningún viajero de esa franja.
En [el caso del 11](CodexBDesfaseFranja.md) todos llegan al 1.

**Cruce de R7, R8, R12 y R15 con Gao.** En los mismos casos se puede
exigir una fila de compañeros de reloj y peso comunes en todos los
padres a la vez. Están fuera del radio fijo, dentro de la cota
creciente de R15. Esto excluye el radio constante aun permitiendo
fallos de suma finita. [Prueba](cruces/CodexBVentanaMitad.lean).

## R17 · Lo que conserva el reloj al llegar al 1

**Cruce con el artículo I, demostrado en Lean.** Sea d la fecha de
llegada al 1 en T y w el número de entradas impares. La cuenta
\(d-2w\) se conserva al dar otra vuelta. Se reparte por igual
módulo cualquier m fijo entre quienes llegan al 1 en cualquier
progresión fija. Se puede elegir el padre y después fijar un número
finito de bits y tritos en su parámetro.
[Prueba y extensión a una clase cualquiera](CodexBRepartoReloj.md).

## R18 · Las dos posibilidades para el mismo m

**Demostrado en Lean.** En la clase de un viajero fijo, si el
camino escapa, la fracción que se sincroniza con él es cero tanto
para T como para C. Si termina en un ciclo con H divisiones y W
pasos impares, las fracciones son \(1/H\) y \(1/(H+W)\).
[Demostración del reparto](cruces/CodexBRelojCiclico.lean).

En ambos casos, si se acotan las diferencias de fecha T y de peso
a la vez, la fracción es cero incluso permitiendo cualquier encuentro
posterior. En R15 los dos viajeros varían. Aquí se fija uno.
[Prueba](cruces/CodexBDesfasesAcotados.lean).

## R19 · Qué se aprende de dos viajeros al cambiar el reloj

**Demostrado en Lean.** Si se sincronizan en T con diferencia de
peso D positiva y también en C, caen en un ciclo cuya longitud
clásica mínima divide D. Si se cobra c por cada paso impar de C y
uno por cada división, sólo puede haber un segundo empate para
\(0<c\le2D-2\). Cuando \(D\ge2\), el empate en el extremo equivale
a llegar al 1. [El 90, el 91 y la prueba](CodexBSegundoReloj.md).

Empatar para todo c equivale a igualar la fecha de T y el peso en
un mismo encuentro. En la clase del 1, toda selección finita previa
de relojes deja pasar una fracción positiva. ¿Qué parte del argumento
se puede aplicar al mismo posible mínimo sin inventar el segundo
encuentro?

## R20 · Qué queda de una clase si se acotan dos diferencias

**Demostrado en Lean.** Si z escapa, en cada cita con x se conservan
las diferencias de fecha T y de peso. Si ambas caben en un margen b,
\(x\le2^{620}6^b z\). Queda una lista finita para z fijo. Se usa un
récord posterior para cancelar el tramo común en la desigualdad
de Fase 4. [Prueba](cruces/CodexBBandaFuga.lean).

## R21 · Una cita parecida en todos los destinos

**Cruce de Banthia y Fase 4, demostrado en Lean.** Para z positivo
fijo y casi todo x de su clase en cualquier progresión, hay una
cita en la que x lleva \(2L+o(L)\) pasos de T y \(L+o(L)\) impares
más que z, con \(L=\log x/\log(4/3)\). Se puede usar sin saber si
z repite. [Cómo elegir el umbral](CodexBMargen.md).

## R22 · Tres bandas al buscar el mejor encuentro

**Demostrado en Lean.** B es el menor margen simultáneo de fecha T
y peso. Para casi todo x de la clase de z, si z llega al 1 entonces
\(10^B<x\). En otro ciclo \(x<10^B<x^2\). En fuga
\(x^{16}<10^B<x^{17}\). Las bandas caracterizan los tres destinos.
R18 obliga a B a superar cualquier constante en los tres casos.

**Qué las separa.** Si hay ciclo con H divisiones y W impares, se
conserva \(W\Delta d-H\Delta w\) al cambiar de cita. Sólo el ciclo
del 1 puede cancelar el término principal de R21.
[Tabla y pruebas](CodexBMargen.md).

## R23 · Cuatro y cinco

**Demostrado en Lean.** Con los dos relojes de T libres y z fijo,
un plazo de \(\lfloor5\log_2 x\rfloor\) por lado alcanza el margen
óptimo de R22 en casi toda la clase de z. Con cuatro la proporción
es cero incluso dando tiempo ilimitado a z. La primera fecha de x y
la de una reunión óptima son ambas \((2+o(1))L\) en densidad.
[Plazo y salto](CodexBPlazo.md).

## R24 · Una excepción en las V clásicas

**Demostrado en Lean.** Casi toda la clase de una V pasa por ella
si y sólo si la V es periódica o vale 16. En este último caso se
pierden exactamente 1, 2, 4 y 8. Se distingue compartir un futuro
de pasar por el mismo punto. [Prueba](cruces/CodexBUveObligada.lean).

## R25 · Las parejas de Omar

**Demostrado en Lean.** Dada cualquier función y un conjunto con
futuro común no vacío, se puede elegir cualquier miembro y hallar
un segundo que, junto con el primero, conserve el futuro común
completo. La conclusión incluye conjuntos infinitos. Para C se
pueden juntar dos V y repetir. Las parejas 196 y 197, 204 y 205,
todas con el mismo desplazamiento \(512n\), tienen dos primeras V
y una tercera en \(22+54n\). [Construcción](CodexBUnirUves.md).

## R26 · Qué faltaría para terminar

**Demostrado en Lean.** Sobre \(22+54n\), o cualquier progresión
positiva no constante, la existencia de un solo grupo de proporción
tan próxima a uno como se quiera en prefijos arbitrariamente largos,
con el plazo clásico de R23 duplicado y una referencia que puede ir
cambiando, equivale a Collatz. Falta la existencia. Si hay dos clases,
una fracción positiva queda fuera incluso sin límite de pasos.
[Equivalencia](cruces/CodexBUnSoloGrupo.lean).

## R27 · El descarte antes de la primera caída

**Demostrado en Lean.** Seis subfamilias de seis padres se juntan
en cinco V, con un parámetro libre. Hasta la última V todos siguen
por encima de su inicio. Se excluyen cinco como posibles mínimos.
Aún se pueden ampliar los cinco descartes usando compañeros distintos.
En el padre 360447 basta un bit y cero tritos.
[Las seis expresiones y el árbol](CodexBSeisSubfamilias.md).

## R28 · Una fila de GAO

**Demostrado en Lean.** Al aumentar k, en una proporción tendente
a uno de los restos s módulo \(2^k\), para cada \(t=s+2^k n\)
todos los enteros de \([589824t,589824(t+1)]\) se reúnen en la
misma fecha de T con el mismo peso. Esto descarta los 6800 de una
fila a la vez. La referencia puede cambiar con t, lo que impide
deducir R26. [Alcance y excepción](CodexBFilasGao.md).

## R29 · Reducir como una fracción

**Demostrado en Lean.** En \(X(n)=x+2^d a n\), con a positivo impar,
se cancelan los primeros d pasos de T. Dos progresiones coinciden
al reducir si y sólo si admiten encuentros con plazo común por fila,
aunque las fechas varíen. En cada padre, C03 prohíbe cualquier lista
finita de fórmulas afines enteras en t que produzca siempre un menor
con plazo fijo. [Forma reducida](CodexBPizarra.md) ·
[Límite de las listas](CodexBFilasGao.md).

## R30 · Coste de exigir correspondencia uno a uno

**Demostrado en Lean.** Para dos padres con pesos de partida
distintos, la ley binomial limita la fracción de casillas binarias
que se pueden emparejar, incluso reordenando un lado. A 373 bits,
entre 91 y 65535 no llega al 79,60288686 %. Esta cota es para
el emparejamiento inyectivo. [Hipótesis y cuentas](CodexBFilasGao.md).

## R31 · El mínimo entre las rectas

**Demostrado en Lean.** Un árbol inverso finito decide el mínimo
simultáneo de inicio y paso entre los compañeros con plazo común
de \(z+3^w n\). El mínimo para las cuatro progresiones de R25
es \(7+18n\). Para las seis de R27 es la primera de ellas.
Un padre o una subfamilia con un solo trito y cero bits ya es
mínima en este sentido. [Algoritmo](CodexBMinimoAfin.md).

## R32 · Una sola cadena de empates

**Demostrado en Lean.** En el sitio j de un viajero de los 6800 padres,
con \(0\le j\le16\), hay cotas simultáneas de impares, pares y fecha
para todo visitante menor. Alcanzar la de impares fija un único
visitante z. Todos los empates en la de pares se obtienen de z
por inversas impares, una por cada potencia de 3 que divide a z+1,
incluida la potencia cero. El reloj del visitante es libre.
[Tabla, ejemplo y prueba](CodexBCadenaAguda.md).

## R33 · Cuándo aparece la primera recta que mejora

**Demostrado en Lean y recuento exacto.** Antes de 2, 4, 5 o 7
tritos, según el padre y con cero bits, ninguna recta entera de
paso positivo que se reúna con plazo común mejora una sola fila.
En el primer nivel permitido, si aparece una, es única y mejora
todas. El recuento reproduce los 6800 casos de F4-76.
[Prueba y tabla](CodexBPrimerTrito.md).

## R34 · Una fórmula para todas las filas positivas

Para \(x+2^d3^u k n\), k primo con 6, se minimiza el paso de
los socios enteros con plazo común y se desempata por inicio.
La misma fórmula es estrictamente mínima desde \(n=1\).
**Demostrado en Lean** hasta \(w=w_d(x)+u\le4096\). **Prueba
escrita** con el [teorema 3 de Ellison](https://www.numdam.org/article/STNB_1970-1971____A10_0.pdf#page=6)
para todo w. Sin ese insumo, Lean da la conclusión para \(3kn>w\).
[Alcance y excepción en cero](CodexBFormulaUniversal.md).

## R35 · Traducir un presupuesto de impares

**Demostrado en Lean.** Para \(w=w_j(x)+u\), perder por precio
con presupuesto w en la fecha j equivale a tener un visitante
menor en \(x+2^j3^u n\) a esa fecha y con ese presupuesto.
El reloj del visitante es libre. Basta \(3n>w\) o \(n>0\)
con la separación de R34. [Equivalencia](cruces/CodexBPrecioDeFila.lean).

## R36 · Una tabla de toda la progresión

**Demostrado en Lean.** Para \(i,d\le D\), los visitantes que
ganan por precio en x están en biyección con todos los menores
que se reúnen con \(x+6^D n\) en esas fechas, para cada \(n>0\).
Se conservan los pesos. El paso mínimo para conservar la tabla
de cantidades de todos los orígenes es exactamente \(6^D\).
[Traslado, inversa y dos casillas decisivas](CodexBSeisElevado.md).

## R37 · Una fracción que detecta el ciclo

**Demostrado en Lean.** Las rectas \(x+3s n,x+4s n\) tienen
plazo común de reunión si y sólo si \(T^{v_2(s)}x\in\{1,2\}\).
Que haya dos pasos distintos cualesquiera con el mismo inicio x
y plazo común equivale a que x termine en algún ciclo.
[También el caso de los empates en la primera fila](CodexBFraccionCiclo.md).

## R38 · De la espera media al plazo uniforme

**Demostrado en Lean.** Para dos rectas fijas basta una media
acotada en prefijos arbitrariamente largos de cada truncación.
Si las formas reducidas difieren, toda cota media fija acaba
fallando. A 26 pasos de T y en bloques suficientemente lejanos
de 1024 filas, dos padres distintos fallan al menos 252 veces.
[Columna central y media](CodexBMediaUniforme.md).

## R39 · Qué le permite GAO a una pareja

**Demostrado en Lean.** Quitar todos los 2 y 3 de los pasos.
Si queda el mismo factor, la proporción de casillas binarias
que se reúnen enteras tiende a uno. En otro caso, para cada
plazo hay sólo finitos encuentros individuales. A su vez los
fallos del enunciado literal de GAO en D contienen en cantidad
al menos una columna central del binomio.
[Clasificación y cuenta directa](CodexBGaoRectas.md).

## R40 · La última V

**Demostrado en Lean.** En la forma reducida \(z+A n\) la última
V afín, de existir, es \(2^\lambda(z+A n)\). Para z igual a 2 o 1
módulo 3, λ vale 1 o 2, respectivamente. Se exige \(3\mid A\) y
que el paso original tenga al menos λ factores 2.
[Existencia, fechas y lectura](CodexBUveUnica.md).

## R41 · La misma lista de menores desde la fila uno

El árbol inverso hacia \(z+3^w n\) con hasta w impares se obtiene
del árbol en z. Con \(n\ge1\) todo su orden queda fijado por las
pendientes y los inicios. **Demostrado en Lean hasta 4096 impares**.
Por encima, prueba escrita con la estimación de Ellison y formalización
con esa consecuencia explícita como hipótesis.
[Árbol, prefijos y rangos](CodexBArbolLevantado.md).

## R42 · Un índice para todos

**Demostrado en Lean.** Un mismo resto del índice t a 370 bits
y 0 tritos da una V simultánea de los 6800 padres en 587 pasos
clásicos. Otro resto a 444 bits y 0 tritos lo hace para 589825
enteros consecutivos en 689 pasos. En ambos la V está por debajo
del menor viajero. [Constantes y pruebas](CodexBFilaConcreta.md).

## R43 · Antes de bajar, con visitas a impares

**Demostrado en Lean.** Por el camino desde un primer padre hasta la
V de otro se puede imponer una lista de visitas a viajeros de los
2720 padres coprimos con 3 en cualquier orden, sin bajar de cada
inicio. Cada enlace interior consume 27 o 29 bits en la salida.
[Enlace](cruces/CodexBPuenteAlto.lean) · [Lista](cruces/CodexBCadenaAlta.lean).

## R44 · Antes de bajar, con visitas a las V de todos

**Demostrado en Lean.** Cualquier lista finita de los 6800 padres
admite una subfamilia por posición. Sus V se visitan en el orden
elegido. Para cualquier pareja la primera reunión es la V del segundo.
Cada posición fija bits por los enlaces que siguen y tritos por los
anteriores. Con una longitud fija y la regla de 64 impares, la
lectura es única desde cualquiera de los extremos.
[Teorema, ejemplo y límites](CodexBListaLibre.md).

## R45 · El coste del enlace

**Demostrado en Lean.** Bastan 28 bits de origen y de 18 a 23 tritos
de destino por enlace para pasar a la primera V del mayor. En
7 126 400 parejas de padres hacen falta los 28 bits dentro de esa
pregunta, incluso con fechas variables y un plazo común. Hay
13 600 parejas adicionales que admiten 14 o 15 bits.
[Clasificación y construcción](CodexBVeintiocho.md).

## R46 · La fracción en la pizarra

**Demostrado en Lean.** Para una lista fija que regresa al primer
padre hay un índice positivo L. Avanzar una copia de la lista cambia
un bloque binario por un bloque ternario. Al retirar todos los
bloques, el resto y la suma de exponentes identifican la cadena.
Cada viajero permite sólo una cantidad finita de repeticiones.
Todas las cantidades finitas se realizan.
[Ejemplo del 159 y fórmula](CodexBFraccionDeVuelta.md).

## R47 · El origen visto desde el final

**Demostrado en Lean.** Con la última V y los dos exponentes de una
lista de R45 se recupera el origen con una división y a lo sumo nueve
candidatos. El margen permanece constante al añadir enlaces.
[Lectura y supuesto de validez](CodexBRecupera.md).

## R48 · Insertar una V y volver a tacharla

**Demostrado en Lean.** Con la regla fija de 28 y un corte a los
14 pasos, una coincidencia en cualquier fila permite dividir todas
las filas por el mismo padre intermedio. Esto sucede para exactamente
300 orígenes por 4080 destinos. [Criterio de las doce casillas y ejemplo
con tres viajeros](CodexBMitadDeV.md).

## R49 · Un solo extremo y un solo reloj

**Demostrado en Lean.** Para listas de 14 y 28 de la misma duración
total de T, compartir un solo viajero inicial o final obliga a tener
idénticas todas las parejas. La lectura inversa usa el hecho de que
en una bifurcación a lo sumo una opción admite una pieza anterior.
[Demostración, límite del resultado y lector](CodexBDosLecturas.md).

## R50 · Plazos óptimos para descartar en la red de 14 y 28

**Demostrado en Lean.** El encuentro por estas piezas genera una
equivalencia. Para saber si x tiene un menor dentro de ella, bastan
98 pasos de T desde x, 126 desde el menor y 28 en al menos uno de
los dos brazos. Los ejemplos extremos obligan a conservar los tres
plazos. [Criterio y límites del descarte](CodexBRedCorta.md).

## R51 · El período exacto del veredicto

**Demostrado en Lean.** La respuesta anterior se repite bajo todos
los padres con período mínimo común de 98 bits y 67 tritos en el
índice t. El padre 159 exige el último bit. El 93951 exige el último
trito. Un descarte concreto conserva sólo los bits de su camino y el
exceso de tritos del camino del menor. [Prueba y lector](CodexBPeriodoDeRed.md).

## R52 · Cinco períodos para los 6800 padres

**Demostrado en Lean.** En 4038 padres basta la entrada directa.
Ninguno de los 6800 necesita a la vez los 98 bits y los 67 tritos
del período común. Si la rama corta de una bifurcación abierta tiene
un antecesor, pasa por el 33279. Una congruencia de cinco o seis
tritos determina la otra rama. [Clasificación](CodexBPeriodoPropio.md)
· [Período necesario y suficiente](cruces/CodexBPeriodoPropio.lean).

## R53 · Una suma por padre

**Demostrado en Lean.** Se puede trasladar la respuesta de R52 para
todo t a uno de 39 padres, mediante una sola suma en el índice.
Las entradas se copian en tritos y los caminos en bits. En el
[ejemplo de 327679 y 111](CodexBPatrones.md) cambian los dos compañeros
que permiten tachar la subfamilia. [Teorema](cruces/CodexBTreintaYNueve.lean).

## R54 · Mínimo exacto de 39 patrones

**Demostrado en Lean.** La secuencia de decisiones revela las
entradas directas, las clases de destino salvo 3 ↔ 7 y, en peso 11,
si se emite en 14. [Distinción de los representantes](CodexBMinimoDePatrones.md).
El [mínimo](cruces/CodexBMinimoDePatrones.lean) vale incluso si
se permiten secuencias inventadas y una suma por padre.

## R55 · Proporción exacta de descartes

**Prueba escrita y recuentos exactos.** Las cuatro causas de R53
se pueden sumar descontando las coincidencias en entradas y prefijos.
Se tacha el 0,2459098819670593 % en el árbol original, con las 39
secuencias distribuidas en 36 proporciones. [Demostración](CodexBMasasDePatrones.md)
· [Segundo recuento](evidencia/CodexBContrasteDeMasas.txt).

## R56 · La misma cuenta en ambas direcciones

**Demostrado en Lean.** [La recurrencia](CodexBRecurrenciaDeUves.md)
usa 43 y 2496 para los prefijos de peso 11, y 60 y 6620 para todos
los pesos. A tiempo exacto de 14n pasos de T, las [proporciones](cruces/CodexBCuentaAmbosSentidos.lean)
de viajeros de salida y llegada se obtienen del mismo polinomio en 1
y en 1/3. Desde el primer paso la cuenta por clase de origen es
idéntica en las cinco clases, para cualquier selección de destinos.

## R57 · Menos que la raíz cuadrada

**Demostrado en Lean.** [Cota uniforme](CodexBMenosQueLaRaiz.md)
para las componentes infinitas de la red. Una de ellas implicaría
fuga sin repeticiones. Para duraciones finitas n, los viajeros que
llegan al menos al umbral n crecen como \((30+\sqrt{7520})^n\)
en intervalos de \(589824\cdot16384^n\) enteros. La cota inferior
puede cambiar de viajero con n.

## R58 · El orden de todo el grupo

**Demostrado en Lean.** Hasta un encuentro común, el tamaño relativo
de dos viajeros se decide sólo por las potencias de dos y de tres
de sus caminos, con cualquier duración. Se conserva la componente
finita entera al trasladar su terminal a 28 bits y
\(\lfloor23(h+2)/2\rfloor\) tritos bajo el padre, con altura a lo sumo h.
[Prueba y prueba de uso](CodexBCopiaDeUnGrupo.md).

## R59 · Los mismos grupos en todas las clases

**Demostrado en Lean.** Hay bloques de copias consecutivas en la clase
de un positivo elegido, simultáneos para cualquier cantidad finita de
grupos finitos. Los terminales se sincronizan en una fecha y un peso
comunes entre ellos. Se puede pedir una caída por un factor arbitrario.
[Prueba directa](cruces/CodexBGruposEnCadaClase.lean).

## R380–396 · La misma lista de parejas admite dos direcciones

[Ampliación](CodexBAmpliacionDelMapa.md) ·
[Máximo alcanzado](CodexBCuatroEsOptimo.md) ·
[Dos orientaciones en la red de 45](CodexBSubidaYBajada.md).
Las primeras parejas a todos los anchos de un intervalo prefijado
pueden copiarse con descenso y ascenso simultáneos. En ambos
casos el destino, la fecha y el peso posteriores se sincronizan.
Un itinerario completo de paridades aporta datos
que se pierden al guardar sólo las primeras parejas.

## R397–417 · Una letra en tres posiciones

[Fracción del mapa](CodexBFraccionDelMapa.md) ·
[Clasificación](CodexBCicloPorDenominador.md). Escribir cada
letra sobre tres posiciones con un solo impar deja dos lecturas
del mismo entero. Sus bits miden el prefijo y sus tritos miden
el sufijo. El mapa racional se reduce a una órbita finita módulo
su denominador. Falta forzar la racionalidad y excluir un factor
de ciclo distinto de 55.

## R418–430 · Una sola diferencia por desfase

[Fracción de una V](CodexBLaFraccionDeDosViajeros.md) ·
[Umbral](CodexBUmbralDeUnaUve.md). A desfase fijo, el exponente
de tres del denominador de la diferencia ponderada da el primer
encuentro si el denominador es una potencia de tres. La regla
cubre también a dos viajeros que se unieran antes de un escape.
El plazo suficiente para decidir todos los encuentros hasta una
fecha fijada es exacto en el borde tras cualquier cabecera.

## R431–453 · De tres ramas a todas las clases

[El mapa por tritos](CodexBTriangulacionPorTritos.md) recupera la
primera V de cualquier pareja desde las parejas vecinas.
[La fórmula del recuento](CodexBConservacionDeLasUves.md) separa
los encuentros que comparten vértice de los que descubren uno
nuevo. Los 6800 padres excluyen por congruencia el único doble
recuento posible. [La finitud](CodexBMesetaDelMapa.md) equivale
a que se estabilice el número de grupos de primera V en los
primeros viajeros de una sola subfamilia cualquiera.

## R454–478 · El ancho final mide los escapes

[El dibujo a plazo fijo](CodexBUvesEnLaVentana.md) separa los
candidatos de los vértices de primera V. El único error posible
es una entrada periódica. [Los dos límites](CodexBDosLimitesDelMapa.md)
dan una cota superior para la proporción perdida y una inferior
para las salidas. Al cambiar el orden de lectura, [las capas nuevas](CodexBCapasDeEscape.md)
tienen pendiente final igual al número de clases que escapan.
Un vacío certifica un grafo cerrado donde se comprueban los ciclos
en tiempo finito.

## R479–501 · Una tabla finita para cada clase

[Todas las V de una subfamilia](CodexBMapaUniversal.md) se localizan
con tres condiciones y la exclusión de puntos periódicos. El corte
en \(18n+8\) contiene a todas las clases y detectaría el máximo de
cualquier ciclo no trivial. Elegir [la primera V de cada clase](CodexBPrimeraUveDeCadaClase.md)
convierte la finitud de clases en una pregunta de inducción sobre
una fila de signos. Esos signos cuentan novedades, así que hacen
falta relaciones entre posiciones lejanas para conocerlos.

[Un árbol de 19 pasos](CodexBArbolDeDiecinueve.md) da una estructura
idéntica y repetible en cada clase, con la dirección exacta de las V.
La misma construcción entrega dos preimágenes en la fila para cada
entero ajeno a los múltiplos de tres. Al menos una tiene un árbol
completo. Falta la ley que relaciona las raíces de clases distintas.

## R502–530 · La identidad de todas las continuaciones

[Elegir las primeras y las últimas cifras](CodexBCadaPrefijo.md)
todavía permite todas las clases. Para dos prefijos distintos, leer
todos los sufijos binarios no nulos equivale a leer todos los sufijos
ternarios de último trito no nulo. Si siempre dieran la misma
respuesta para una clase positiva, cuatro escalas próximas forzarían
un periodo fijo en intervalos grandes. [Esa única pareja](CodexBDosPrefijos.md)
bastaría para Collatz.

La diferencia se amplifica en [cualquier progresión](CodexBPerfilesDeUnaSubfamilia.md).
Si Collatz falla, a toda profundidad grande incluso cambiar un solo
bit puede cambiar la respuesta. R526–530 prueban que es imposible
ahorrar un solo estado para los prefijos fijados en profundidades
sin cota bajo esa hipótesis. Aun así existen [copias exactas a cada
altura finita](CodexBCopiasHastaElCorte.md) si pueden cambiar las
raíces. La dificultad está en conservarlas.

## R531–554 · Los dos prefijos, el intervalo y las V

[El menor contraejemplo](CodexBLaMarcaDelMenor.md) situaría la primera
diferencia dirigida entre 1 y 10 en binario en una ventana de tres
alturas. Si \(B=4^k\), la transferencia a esa escala equivale a cubrir
los positivos menores que \(3B\). R536–541 y R554 reducen toda la
lista al [frente de destinos distintos](CodexBFrenteTernario.md).
El plazo de llegada al frente es óptimo. La lista conserva exactamente
las clases aun cuando agrupa muchos orígenes.

R542–553 conectan esa lista con [las V de R482](CodexBVueltasDeDosYCuatro.md).
Los puntos tienen una dirección única y un coste en pasos. El ascenso
al siguiente piso entra exactamente en las candidatas de dos ramas.
La actualización del mapa es cíclica en cada piso. Sigue abierta la
relación entre esos ciclos auxiliares y la llegada de cada viajero a 1.

## R555–581 · Un viajero, las tres copias y el hueco bajo una V

La dirección de R550 reconstruye [un origen impar](CodexBElViajeroDeCadaDireccion.md).
Los tritos dictan pasos inversos de peso uno y el cociente se
conserva al cambiar de base. Al proyectar [las tres copias](CodexBTresCopias.md)
sólo la central intercambia los mandos. R567 encuentra prefijos para
cualquier respuesta común en una tabla finita. R568 usa la extensión
por un bit como criterio de cierre y R570 sitúa toda posible salida
de la tabla en las candidatas a V del piso siguiente.

R574–580 incorporan los múltiplos de tres de todos los pisos salvo
el último. Si hay dos clases, cada una debe tener primeras V con
[huecos simultáneos debajo](CodexBUnVecinoBajoLaUve.md), tan grandes
como se quiera, en cualquier cantidad fija de escalas. R581 reduce
el objetivo a encontrar un único vecino de la misma clase a distancia
uniformemente acotada de la V dividida por nueve y redondeada abajo.

## R582–594 · La diferencia entre preservar la clase y certificarla por una fusión

Los tres tritos inversos de R555 aumentan la marca de R583. Sus
[récords](CodexBLaMarcaDeLosRecords.md) dan primeras V y de la clase
de 1 para las cuales ningún x entre \(4y/39\) e \(y/6\) admite una
reunión simultánea con dos impares más del lado de x. Es imposible
llevar esas reuniones a una progresión de pendientes 1 y 9, incluso
con dos fechas fijas distintas. R588 trata todas las escalas a la vez.

R591–594 conservan los bits bajos de un récord y usan R575 para
que [todos los vecinos se reúnan después de un corte prefijado](CodexBTodosDespuesDelCorte.md).
Eso vale en cualquier clase positiva, sin suponer Collatz.
Para R581 las ventanas con cita tardía son aciertos.

## R595–602 · El plazo en función de la altura de la V

La imposibilidad de R590 separa las pendientes por una diferencia
entera. El error de R599 depende sólo del número de pasos pares.
Juntos dan [una cota por el tamaño de la V](CodexBCuantosPasosExigeLaUve.md).
Sólo se pierde una fracción de la longitud binaria cuando el reloj
de la V excede en mucho al del vecino. La cota presupone que se ha
producido una reunión.

## R603–613 · Qué se puede elegir en una racha

El certificado de densidad inversa 3/7 de R605 controla cuánto mide
un destino cuando se pide cierta demora. Al uniformar R508 en el
destino se obtiene R611, que coloca una racha de peso acotado bajo
cualquier prefijo. [R612–613](CodexBElegirElTiempoDeUnaRacha.md)
unen ambos para elegir la fecha de la primera llegada a 1 con error
acotado. El número de viajeros que se pide en la racha se fija al
comienzo.

## R614–628 · Dos tiempos exactos y las filas de los padres

R618 controla por separado el peso y la fecha dentro de una franja
binaria. R622 reutiliza los bloques de R605 para invertir con peso
exacto. R623 los combina con las [franjas de R508](cruces/CodexBUnaFranjaParaTodosLosPrefijos.lean#L47).
Al terminar en una potencia de dos, R624 obtiene la primera llegada.
[R625–627](CodexBTandas20261222.md#lo-que-faltaba-anotar)
fijan a la vez peso y fecha, convierten al mapa clásico y alinean
filas enteras. R628 utiliza R622 para mejorar la cota suficiente del
[reloj mixto](CodexBRelojMixto.md) desde 22 impares adicionales.
Sigue pendiente localizar un vecino para cada V de R581.

## R629–806 · Avocetas

R629–642 usan las filas invariantes y el levantamiento común para
obtener el [criterio de dos excepciones iguales](CodexBAvocetasParidad.md).
R648–653 aplican R625 y descartan la cobertura con margen fijo.
R643–647, R654–674 y R696–699 separan [períodos de tablas y plazos de copias](CodexBAvocetasCiclos.md).
R675–695 y R700–717 muestran simultáneamente [nacimientos, repeticiones y huecos](CodexBAvocetasBordes.md).

R718–737 dan una [decisión para cada desfase](CodexBAvocetasDesfases.md).
R738–763 convierten el peso máximo en [ley de conteo y semillas](CodexBAvocetasConteo.md).
R764–792 acotan el peso para [dos parejas simultáneas](CodexBAvocetasCuatro.md)
y reducen cada ancho de ventana a una búsqueda finita. R793–806
aplican la ley de conteo a las [110 semillas](CodexBAvocetasSemillas.md)
y prueban la persistencia de cualquier excepción al catálogo.
R807–814 encuentran [nueve orígenes adicionales](CodexBAvocetasDoce.md)
y dan una ley de grado cuatro. R815–830 reducen la finitud a
[dos preguntas sobre las pendientes y los exponentes](CodexBAvocetasExponente.md).
La primera se resuelve en una prueba escrita con Evertse.

## R831–895 · Avocetas y la cobertura de R653

R831–840 y R857 obtienen [ambas paridades en bandas](CodexBAvocetasBandas.md).
R841–863 llevan la banda a [tramos disjuntos de igual peso y llegada](CodexBAvocetasHuecos.md).
R864–888 aíslan la repetición de una excepción en una ventana fija y
dan [un criterio en dos alturas y una cadena de reglas](CodexBAvocetasNiveles.md).
R889–895 reducen el tablero a [una sola altura](CodexBAvocetasNivelUnico.md)
mediante una incidencia finita explícita. Esta última entra como hipótesis
en Lean y se comprueba por dos cálculos exactos independientes.

## R896–986 · Repetir el desacuerdo y conservar el resto

R896–910 limitan el [coste de cambiar el bit](CodexBAvocetasTritos.md).
R911–919 dan [crecimiento en cada intervalo](CodexBAvocetasBorde.md)
y R920–922 una [tolerancia de cuatro quintos](CodexBAvocetasTolerancia.md).
R923–932 fijan [dos parejas y cinco reglas](CodexBAvocetasParejas.md).
R933–944 acotan la [repetición de bloques](CodexBAvocetasVueltas.md)
y R945–960 identifican [siete leyes necesarias y suficientes](CodexBAvocetasSiete.md).
R961–966 trasladan el exponente a [una pareja fija](CodexBAvocetasParejasConErrores.md).
R967–979 siguen el bit distinto hasta [un retorno o una salida](CodexBAvocetasDistinta.md).
R980–986 reducen el control a [un solo prefijo](CodexBAvocetasUnResto.md).

## R987–1044 · Qué ausencias se repiten

R987–1000 trasladan la [tolerancia al prefijo elegido](CodexBAvocetasPrefijoConErrores.md).
R1001–1020 clasifican las [siete firmas sin dos copias](CodexBAvocetasSieteFirmas.md).
R1021–1029 usan R508 y R887 para pasar de [un tramo a todas las
columnas](CodexBAvocetasMargen.md) con una distancia fija entre tableros.
R1030–1044 acotan la primera coincidencia de vecinos con pocos impares.
De ahí salen [el peso mínimo y el período de las ausencias](CodexBAvocetasRachasMinimas.md).
La decisión finita trata de firmas y copias. El éxito de los
emparejamientos a alturas arbitrarias sigue pendiente.

## R1045–1083 · Qué reuniones se repiten

R1045–1048 calculan [cuánto cuesta copiar una racha](CodexBAvocetasUltimoHueco.md).
R1049–1054 identifican [tres plazos en 23 columnas](CodexBAvocetasVeintitres.md)
mediante llegadas comunes y la ausencia de visitas entre ellas.
Para aciertos en fecha \(d\) o anteriores, R1055–1065 combinan
R643, R817 y un resultado de Evertse para [acotar el peso](CodexBAvocetasTempranas.md).
R1066–1073 usan la última parte del recorrido y el doblamiento
para [reunir los perfiles en una altura](CodexBAvocetasPerfiles.md).
R1074–1083 [clasifican y cuentan](CodexBAvocetasTrece.md) los de
peso uno y dos. Un [cálculo externo](CodexBAvocetasCienMillones.md)
descarta todos los demás hasta peso cien millones.

## R1084–1101 · Copiar el primer plazo de las dos parejas

R1084–1095 recuperan la [tabla exacta del extremo](CodexBAvocetasUltimaColumna.md)
con R643, la elevación de una palabra y el resto tras sumar uno.
R1096–1101 cruzan esta tabla con R1025 para obtener
[dos rachas de largo arbitrario en cada altura grande](CodexBAvocetasRachasDeOchoYNueve.md).
R1094 contrasta con R1065 porque al mover ocho pasos el plazo
ya no se puede acotar el peso.

## R1102–1131 · Un período para cada margen

El reflejo de R678–679 se combina con una suma telescópica y R643.
R1102–1117 deciden [cuándo la respuesta se repite](CodexBAvocetasPeriodicidad.md).
R1118–1123 dan [un período para todas las distancias](CodexBAvocetasPeriodoComun.md)
y reducen su cálculo a mínimos de ciclo. R1124–1131 no necesitan
el censo grande. La [clasificación en once pasos](CodexBAvocetasOncePasos.md)
es una equivalencia con tres ciclos del mapa reflejado.

## R1132–1157 · Coste de cubrir cada tramo

R1132–1145 usan R1099 y R1120 en [dos escalas](CodexBAvocetasDosEscalas.md)
para aislar la primera rama. R1146–1157 cuentan las razones posibles
entre dos ramas cualesquiera. Aparecen [tramos sin reuniones](CodexBAvocetasSeisParejas.md)
hasta un plazo que crece como \(d\log_2 6\) menos una corrección
logarítmica. La obstrucción rige incluso si se pide sólo una reunión
por tramo de largo fijo.

## R1158–1173 · Una pareja en una sola altura

R1158–1164 convierten una regla estable por avance de los cuatro
relojes en quince tamaños de paso y una tabla de 54 restos.
R1165–1169 la usan para duplicar un intervalo en dieciséis rondas.
R1170–1173 aplican el resultado al tablero sin huecos de R653.
El [requisito de las ramas altas](CodexBAvocetasUnaPareja.md)
es equivalente a ese tablero con plazo libre y con la misma altura.
Se deduce la llegada a 1 de todos los positivos bajo \(2^{d+1}\).

## R1174–1181 · Las impares y cuatro más

R1174–1178 afinan R1008 con el representante a distancia quince
del extremo. R1179–1181 lo combinan con R1173. Para la pareja alta
se repiten [cuatro excepciones de copia](CodexBAvocetasImpares.md)
en todas las alturas desde seis.

## R1182–1193 · Una lista acumulada de parejas

R1182–1187 combinan las primeras alturas de R1046 y la regla de
R1158–1173. Si en una copia de la firma la rama 3 baja del tamaño
del tablero hasta el corte, ambas ramas altas quedan cubiertas por
la inducción. R1188–1191 acotan la [lista restante](CodexBAvocetasNuevas.md)
por \(3\cdot2^{19d/20}\) hasta \(d\), sin repeticiones. R1192–1193
la construyen con operaciones finitas y certifican su prueba a plazo dado.

## R1194–1203 · Los estados de las excepciones

R1194–1197 combinan R1025 y R641. Un bloque alineado de tamaño relativo
fijo de reuniones verdaderas en alturas sin cota bastaría. R1198–1203
agrandan un bloque de la pareja alta a plazo \(d+4\) sin cambiar de
altura si [un lector finito](CodexBAvocetasEstados.md) lo acepta y
descarta las excepciones definitivas.

## R1204–1210 · Plazos incompatibles con pocos estados

R1204–1206 usan R1151 en la mitad de cada prefijo. Hasta \(Q\)
el coste de un bloque que admita alguna de las seis parejas depende
de la longitud de su prefijo. R1207–1210 obtienen el
[límite de los lectores a plazo dado](CodexBAvocetasPlazoEstados.md).

## R1211–1217 · La ventana de las copias

R1211–1213 acotan la suma de potencias de dos en bloques de doce
pesos. R1214–1217 usan la resistencia de R1182 para limitar el
[número de copias](CodexBAvocetasDistancias.md) y su distancia.

## R1218–1234 · Un corte simultáneo de las rachas

R1218–1226 recuperan desde las palabras de paridades las otras
copias y su paridad mediante divisiones exactas por tres. R1227–1234
prueban que todo [perfil con \(s\) pasos pares](CodexBAvocetasPerfilesDeCopias.md)
está representado en las alturas hasta \(s+(s+1)^3\).

## R1235–1259 · Decidir la resistencia y retirar preguntas

[R1235–1249](CodexBAvocetasDatos.md) decide la resistencia de las
copias con \(s\) fijo usando índice y paridades. [R1250–1259](CodexBAvocetasAntecesores.md)
retira una familia infinita por dos antecesores y da una lista equivalente.

## R1260–1292 · Un máximo y los récords

[R1260–1275](CodexBAvocetasPico.md) caracteriza el filtro de dos
antecesores mediante un solo máximo. [R1276–1284](CodexBAvocetasAmpliacion.md)
amplía el intervalo certificado en cada altura. [R1285–1292](CodexBAvocetasRecords.md)
usa el máximo para probar crecimiento exponencial incluso en la lista reducida.

## R1293–1331 · La tasa de las tres listas

[Cuatro pisos](CodexBAvocetasCuatroPisos.md) bastan para recuperar
una pregunta de un récord. La [rotación de paridades](CodexBAvocetasFirmes.md)
y el [coste de un sufijo más corto](CodexBAvocetasCoste.md)
dan una cota inferior. [R1322](CodexBAvocetasBinomial.md) encierra
las tres cantidades entre un mismo coeficiente binomial con factores
polinómicos. [R1331](CodexBAvocetasEntropia.md) demuestra el límite.

## R1332–1351 · El árbol y las filas de los récords

[R1332–1341](CodexBAvocetasArbolDeRecords.md) da el árbol de los índices
elegidos y la caracterización por toda la progresión. [R1342–1345](CodexBAvocetasFilasDeRecords.md)
cambia las ramas para conservar sólo las firmas récord. [R1346–1351](CodexBAvocetasReciprocos.md)
retoma la cuenta de Perdices para órbitas inyectivas.

## R1352–1377 · Una fuga daría una meseta permanente

[R1352–1362](CodexBAvocetasRamasDeCeros.md) selecciona en cada clase
sin repetición infinitos índices elegidos para siempre. Esto da un
criterio en términos del menor índice de cada piso en [R1363–1369](CodexBAvocetasPrimerIndice.md).
[R1370–1377](CodexBAvocetasRhin.md) reduce la fila a la pareja de
coeficientes 0 y 1 con una entrada aritmética de Rhin.

## R1378–1417 · Dos bordes frente al árbol

[R1378–1386](CodexBAvocetasFranja.md) permite medir el árbol en un
intervalo con un margen de orígenes lineal en la altura.
[R1387–1397](CodexBAvocetasBordeAritmetico.md) reduce la investigación
a las reuniones con el vecino entre dos bordes sucesivos.
[R1398–1409](CodexBAvocetasPeriodoDelSocio.md) certifica la base y un
período para los socios menores. [R1410–1415](CodexBAvocetasDosFracciones.md)
permite leer de golpe intervalos de alturas. [R1416–1417](CodexBAvocetasPeriodosComprobados.md)
propaga desde el plazo 81 el período a todos los orígenes salvo el 1
si el margen de cada plazo está por debajo del mínimo anterior.

## R1418–1441 · Qué excepciones se repiten

[R1418–1426](CodexBAvocetasExcepcionesPermanentes.md) identifica la
excepción de una clase que repite y las bases ganadoras obligatorias
de una clase que se fuga. [R1427–1434](CodexBAvocetasRecintoFinito.md)
construye un conjunto cerrado a partir de una franja de perdedores.
[R1435–1441](CodexBAvocetasUnaVuelta.md) da un socio explícito para
todas las copias en la misma vuelta, con clasificación de las bases ya
en el corte anterior al plazo común de repetición.

## R1442–1483 · Los extremos del mapa

[R1442–1447](CodexBAvocetasPrimerasVisitas.md) detecta el cierre sin
pedir que toda la franja haya perdido. [R1448–1456](CodexBAvocetasPendienteDelMapa.md)
cuenta las clases de fuga por la pendiente final del número de valores
visitados. [R1457–1464](CodexBAvocetasSalidasDelIntervalo.md) identifica
las salidas que basta examinar. [R1465–1469](CodexBAvocetasMayorCierre.md)
acota el último extremo cerrado. [R1470–1472](CodexBAvocetasPuenteDeCierres.md)
permite cubrir intervalos enteros con un testigo de que el mapa sigue
abierto. [R1473–1483](CodexBAvocetasLosDosPrimeros.md) separa el caso
cíclico del caso de fuga para el menor fallo a partir de dos índices.
Los [cálculos](CodexBAvocetasCensoDeCierres.md) son externos.

## R1484–1521 · Dar tiempo ilimitado al socio

[R1484–1495](CodexBAvocetasGanadoresSinPlazo.md) da una cota para
todo conjunto finito de puntos visitados por unas órbitas. Se
deduce que en cada fecha aún hay una proporción positiva de
ganadores aunque el socio menor pueda llegar tan tarde como quiera.
[R1496–1500](CodexBAvocetasHuecosSinPlazo.md) encuentra progresiones
de derrotas en cada progresión. [R1501–1506](CodexBAvocetasNucleoDelLector.md)
y [R1507–1515](CodexBAvocetasDosLecturas.md) unen ambos resultados
para excluir el reconocimiento exacto por autómatas de cifras.
[R1516–1521](CodexBAvocetasMargenParaTodosLosTiempos.md) reaplica
la primera cota a las visitas tardías y obtiene una estimación
conjunta de todos los plazos desde un solo corte.

## R1522–1532 · El historial y su ley

[R1522–1527](CodexBAvocetasTablaDelPerfil.md) conserva las citas de
tiempos exactos dentro del cuadrado de lado H al trasladar el origen
por \(6^H\) desde esa altura. Con R1521 se deduce la aproximación
por una tabla periódica del historial entero frente a rivales sin
plazo. [R1528–1532](CodexBAvocetasLeyDelPerfil.md) aplica el criterio de
ley uniforme de los datos, también en familias con índice compartido.

## R1533–1561 · Listas completas que se repiten

[R1533–1536](CodexBAvocetasDosPlazos.md) conserva todas las preguntas
por dos plazos en una lista finita por origen. Una [subida sin
rivales](CodexBAvocetasSubidaSinRivales.md) y la [alineación de
alturas](CodexBAvocetasAjustarAlturas.md) fuerzan tantas esquinas
como se pida. El ajuste ternario de R1498 y el período de R1525
permiten extraer una progresión con la [misma lista completa](CodexBAvocetasListasSinCota.md).
El [censo](CodexBAvocetasCensoDeEsquinas.md) distingue 91 878 listas.

## R1562–1574 · Progresiones enteras

Un descenso binario y el ajuste ternario aplicado al origen o a
su primera imagen fuerzan los extremos de una lista constante.
Cruzar esa condición con R1558 da una [decisión finita](CodexBAvocetasPruebaDeRepeticion.md)
para cualquier lista de entrada. [Aplicación a las ocho listas
de seis esquinas](CodexBAvocetasOchoListas.md).

## R1575–1589 · Dos sentidos de repetirse

R1521 y el control del descenso aproximan la [lista entera](CodexBAvocetasLeyDeLasEsquinas.md)
con una única cota de error conjunta. La densidad de ganadores,
el criterio de R1566 y dicha cota dan [listas que se repiten en
tramos sin llenar ninguna progresión](CodexBAvocetasTramosSinFila.md).

## R1590–1611 · De dos plazos acotados a todos

R1378 y los dos cocientes de R1414 hacen [periódico cada
rectángulo](CodexBAvocetasPendientesDeLosDosRelojes.md) por encima
de un borde explícito. Por debajo hay una [prueba finita en el
propio origen](CodexBAvocetasInicios.md). R1607 alterna [dos tipos
de alcance](CodexBAvocetasSaltoDelCuadrado.md), el cuadrado de
plazos y el intervalo de orígenes. R1610 agrupa las cuatro premisas
del [cálculo de 36 bits](CodexBAvocetasDosRelojes36.md).

## R1612–1645 · Las excepciones junto al máximo

R1612 expresa el [coste del sumando](CodexBAvocetasCostePorBloques.md)
como una suma de pendientes inversas. Un [vuelco](CodexBAvocetasVuelco.md)
exigiría pagar con él la separación entre los orígenes. En el dominio
de prefijos previos firmes hay [un único resto máximo](CodexBAvocetasCosteExtremo.md).
Se clasificaron todos los restos de las franjas de
[\(1/18\)](CodexBAvocetasSegundas.md) y [\(1/8\)](CodexBAvocetasOctavo.md).

## R1646–1679 · Del tamaño de una excepción al período

El [palomar de los pesos](CodexBAvocetasPalomarDeLosPesos.md)
excluye rachas demasiado largas sin excepciones. Se leen
[cocientes enormes](CodexBAvocetasIntervalosGrandes.md) y
se comparan [tres bordes](CodexBAvocetasSaltosDelMapa.md).
R1667 describe los desvíos con [dos conjuntos](CodexBAvocetasDosConjuntos.md).
R1677 usa el cuadrado anterior para impedir que se repitan visitas.
Esto convierte los datos de [44 bits](CodexBAvocetasFinal44.md) en
[8 006 262 pasos en ambos relojes](CodexBAvocetasVentanasConExcepciones.md).

## R1680–1695 · El calendario de un encuentro

R1683 reduce la parte de [44 bits](CodexBAvocetasFinal44.md)
a una sola cota de cantidad, verificados los once testigos en Lean.
R1685 decide el cruce común con dos pesos mínimos. R1688
construye [progresiones enteras](CodexBAvocetasCrucesEnLaCola.md)
para cada fecha posible. R1694 y R1695 resuelven [la pareja
del mapa](CodexBAvocetasPareja44.md) a cualquier escala.

## R1696–1718 · Qué excepciones tienen un plazo de regreso

R1700 encuentra [dos fracciones](CodexBAvocetasRetornos.md) para
cualquier franja racional de fases. R1714 calcula el [plazo exacto](CodexBAvocetasTechoDelRetorno.md).
Con R1645, la regla da [ocho u once](CodexBAvocetasOchoYOnce.md)
para las posiciones de cambio. Con R1691 da la [frontera
de dos pendientes](CodexBAvocetasRazonDos.md) y la [espera de la
última pareja](CodexBAvocetasTechoDeLaPareja.md). En los [mapas
de cuatro ramas](CodexBAvocetasMapas.md) se cuentan directamente
los plazos desde cada columna. El plazo de retorno se refiere a
las oportunidades de elegir una copia.

## R1719–1764 · Cuántas clases, cuándo vuelven y con qué origen

R1721 suma el coste de [varios cambios](CodexBAvocetasVariosCambios.md).
R1728 da el [grado de cada franja](CodexBAvocetasGrado.md).
R1733 y R1734 calculan las [copias del principio](CodexBAvocetasCopiasGuia.md).
R1740 aplica ese regreso para apartar [los orígenes pequeños](CodexBAvocetasOrigenesPequenos.md).
R1746 usa en su lugar una [separación de dos bits](CodexBAvocetasCiclosYDosBits.md)
y permite el [techo general](CodexBAvocetasTechoDeLaFranja.md)
de R1749. En R1758 y R1759 se certifican [seis cierres](CodexBAvocetasSeisCierres.md)
directamente en Lean. R1764 da el plazo óptimo para [reproducir
todas las clases de un largo](CodexBAvocetasCopiarLaFamilia.md).

## R1765–1820 · Una tabla finita con sus ausencias

R1770 halla el [mejor principio](CodexBAvocetasFinalPrescrito.md)
para cada final. R1782 permite decidir si cualquier combinación
de aciertos y ausencias se da en [alguna tabla](CodexBAvocetasTablasDeFinales.md).
R1787 fija un [margen por presupuesto](CodexBAvocetasMargenDeLosFinales.md)
independiente del largo del final. R1791 decide las [ventanas de
tablas](CodexBAvocetasBloquesDeTablas.md). En [dos novenos](CodexBAvocetasDosNovenos.md)
R1800 clasifica todos los desvíos. R1819 prueba que [siete tablas](CodexBAvocetasSieteTablas.md)
bastan para identificar las de cualquier largo. R1820 garantiza
el retorno de cada bloque con plazo común y descarta cualquier
período eventual. [Control independiente](CodexBAvocetasPlazosDeFinales.md).

## R1821–1846 · Del regreso de un final a la llegada de un menor

R1829 identifica el [plazo mínimo de cada bloque](CodexBAvocetasPlazosDeLasSiete.md).
R1836 garantiza [acuerdo en el cuadrado](CodexBAvocetasAcuerdoDeLaFranja.md)
para la misma franja, con la cota externa de Rhin para largos grandes.
R1842 decide cada rectángulo conservando [sólo primeras llegadas](CodexBAvocetasPrimerRival.md),
sin restricción de pérdida. En R1846 reaparece la cota de R1191 con
un [número logarítmico de bits](CodexBAvocetasBitsDelPrimerRival.md).

## R1847–1881 · Qué parte de la repetición es indispensable

R1847 corta el primer paso al [rival de la comparación](CodexBAvocetasPeriodoCorto.md).
El cociente de pendientes queda entre uno y tres medios. R1859 lee
las diferencias de fecha con [las pausas de la guía](CodexBAvocetasHorasActivas.md).
R1866 deduce el factor ternario necesario desde [una base inversa](CodexBAvocetasDestinoSinRival.md).
R1873 exige los [bits del plazo propio](CodexBAvocetasPeriodoMinimoComun.md)
salvo excepciones. R1881 [resuelve las excepciones](CodexBAvocetasTercerBit.md)
y reúne las dos partes en un criterio de divisibilidad.

## R1882–1926 · Una distancia acotada decide una pregunta de largo libre

R1884 reduce los extremos de la [rama inversa](CodexBAvocetasRamaInversa.md)
a una pregunta por horizonte. R1894 la conecta con
[un solo adelanto](CodexBAvocetasUnSoloAdelanto.md). R1898 da la
[criba hasta 65 536](CodexBAvocetasCribaDeLaRama.md) y R1902 los
[récords](CodexBAvocetasGuiaSinAdelanto.md). R1910 reduce el problema
a las [distancias admisibles](CodexBAvocetasCuatroModuloSeis.md).
R1915 acota el [primer largo posible](CodexBAvocetasUnaDistancia.md).
R1918 [compara los sufijos](CodexBAvocetasUnaUnidad.md) sin borde
de altura. R1925 fija [el reloj que exige el examen](CodexBAvocetasRelojDelRival.md).
R1926 aplica los [dos millones de distancias](CodexBAvocetasFasesPorDistancia.md).

## R1927–1943 · Un plazo rival y todos los presupuestos

R1929 [resta el bloque del retraso](CodexBAvocetasRestarElBloque.md)
cuando el origen es divisible por la potencia de tres correspondiente.
R1932 cambia el resto para [incluir también al rival tardío](CodexBAvocetasDosSentidos.md).
R1935 construye una progresión entera de excepciones. R1938 vuelve
desde un caso afirmativo a los bloques de peso mínimo. R1943 reduce
los [plazos uniformes](CodexBAvocetasPlazosUniformes.md) a una pregunta
finita cuando se fija el reloj rival.

## R1944–1960 · El lector y la matriz

R1951 [certifica el descarte](CodexBAvocetasLectorEntero.md) hasta
65 547 pasos. R1954 usa [un solo origen](CodexBAvocetasUnSoloOrigen.md).
R1957 y R1960 convierten la búsqueda en una [tabla binaria de
igualdades](CodexBAvocetasMatrizDeUnReloj.md) para cada reloj.

## R1961–1970 · Una excepción con fecha de regreso

R1963 resuelve la columna de [distancia seis](CodexBAvocetasDistanciaSeis.md)
con pesos ordenados. R1965 da el próximo regreso. R1970 traslada el
control a las [visitas de las guías](CodexBAvocetasSeisEnLaGuia.md)
y comprueba qué resto impide aprovecharlo como adelanto.

## R1971–1981 · Repetición de un bloque de columnas

R1973 encierra el catálogo para todas las distancias hasta un
tope en una trayectoria doble. R1976 demuestra la [repetición
simultánea](CodexBAvocetasVuelvenJuntas.md). R1978 certifica los
4096 vecinos. R1981 determina los [mínimos de lectura y de
espera](CodexBAvocetasDosMinimos.md) para ese bloque.

## R1982–2000 · Lectura inversa y altura del rival

R1989 elimina sin cota de distancia todos los vecinos salvo el seis
con [exceso de impares](CodexBAvocetasExcesoSinDistancia.md) hasta seis.
R1990 da [dos límites simultáneos](CodexBAvocetasCumbres.md).
R1991 localiza el primer cruce de pesos y R1996 permite alinear
al [mismo rival](CodexBAvocetasMismoRival.md) en ambos sentidos.
R2000 da la [altura y el recuento](CodexBAvocetasAlturaYDuracion.md)
en esa trayectoria.

## R2001–2019 · El límite de la suma

R2003 [gira bloques](CodexBAvocetasGirarBloques.md) y R2011 elige
el [perfil máximo](CodexBAvocetasMayorSuma.md) de todos los sumandos
de la guía a la vez. R2019 verifica [dos fronteras](CodexBAvocetasSumasLargas.md).
La exclusión de plazos hasta 108 013 es interna a Lean. Hasta
52 733 407 se requiere además el descarte externo de distancias.

## R2020–2036 · Los pasos finales

R2021 sólo requiere una cota del exceso [en la cola](CodexBAvocetasUltimaBajada.md).
R2030 traduce la matriz de R1960 a [entradas en una lista común](CodexBAvocetasFinalesFinitos.md).
R2035 aplica la lista al [mismo rival](CodexBAvocetasFichaDelRival.md).
R2036 elimina 4 307 de las 13 084 fichas del [recuento](CodexBAvocetasRecuentoFinales.md).

## R2037–2059 · El recorrido inverso es equivalente

R2043 reconstruye una [primera reunión](CodexBAvocetasCaminoInverso.md)
en cada apertura. R2048 elimina la elección de una matriz al
[salir del último cruce](CodexBAvocetasDesdeElCruce.md). R2053
cuenta [8 777 entradas](CodexBAvocetasCuentaDelLector.md) en Lean.
R2059 da los [límites de la visita real](CodexBAvocetasVisitaDelCruce.md).

## R2060–2081 · El primer desacuerdo y los empates finales

R2063 da la [reconstrucción única](CodexBAvocetasPrimerDesacuerdo.md)
y R2067 comprueba el [corte de nueve cuartos](CodexBAvocetasClaveDelDesacuerdo.md).
R2071 clasifica los [empates con exceso hasta seis](CodexBAvocetasOchoEmpates.md).
R2079 da [cinco fechas posibles](CodexBAvocetasUltimosEmpates.md)
con un horizonte fijo y R2081 comprueba el primer tramo del
[filtro de distancias](CodexBAvocetasDistanciasImpares.md).

[Registro de los módulos](CodexBAvocetasIndice.md).

## Por qué funciona el cruce R3

**Prueba escrita condicional de Codex B.** Para R2 usamos las V del mapa
clásico C. El atajo T incluye la división que sigue a cada paso impar.
Ambos mapas conservan la llegada a 1. Las dos fechas siguientes son de T.

Sean \(X_q=a+bq,\ Y_q=c+dq\) las [dos progresiones emparejadas](../../depuracion/fase5_20261221/UVES_Y_NUEVES.md#el-primer-cruce-entre-ramas-distantes),
con \(a,b,c,d>0,\ q\ge0\). En cada pareja \(X_q\sim Y_q\).
Separamos las clases en las que llegan a 1 y las que no. Supongamos
que ambos grupos existen.

1. Por [F4-352](../../depuracion/fase4_20261218/PUENTE_ESCALA.md#f4-352-cambios-entre-vecinos-dentro-de-cada-progresión),
   los índices q donde \(X_q\) llega a 1 y \(X_{q+1}\) no llega
   satisfacen \(\sum 1/X_q=\infty\). En ellos \(X_q\not\sim Y_{q+1}\).
2. Sea \(E=\{x>1:H(x)\ne H_{\rm pr}(x)\}\), con las definiciones de
   [primer precio](../../depuracion/fase4_20261218/PRIMER_PRECIO.md).
   Por [F4-360](../../depuracion/fase4_20261218/PRIMER_PRECIO.md#f4-360-lo-que-pueden-costar-todos-los-desacuerdos),
   \(\sum_{x\in E}1/x<\infty\).
3. Para cualquiera de \(Z_q=X_q,Y_q,X_{q+1},Y_{q+1}\), la función
   \(q\mapsto Z_q\) es inyectiva y \(Z_q\le K X_q\) con K constante.
   Luego \(\sum_{q:Z_q\in E}1/X_q\le K\sum_{x\in E}1/x<\infty\).
   Quitar esas cuatro series finitas deja una serie divergente.

El mismo argumento funciona en la otra orientación. Que una serie
diverja no afirma que haya una proporción positiva de cambios. Tampoco
afirma que existan dos grupos. La hipótesis de partida sigue abierta.

## R2082–2160 · 24 de diciembre de 2026 · Avocetas y los padres

* [R2082–2097](CodexBAvocetasCruceDeMetodos.md) compara redes,
  plazos y reglas afines con los mismos orígenes. [R2098–2105](CodexBAvocetasFronteraFinita.md)
  prolonga las citas a una visita al destino y certifica fronteras
  para los primeros supervivientes. El extremo sin límite ternario
  utiliza un dato externo sobre el primer descenso.
* [R2106–2120](CodexBAvocetasRelojesEnCadaPadre.md) combina una
  inversión por restos con las cotas de presión. Se aplica al
  [lector](CodexBAvocetasLectoresPorPadre.md) y a la
  [repetición de planos](CodexBAvocetasPlanosQueVuelven.md).
  El [ejemplo de siete](CodexBAvocetasSieteReglas.md) cuenta
  esquinas en un plano de dos precisiones.
* [R2145–2151](CodexBAvocetasNumeroDeReglas.md) fija una sola
  progresión y cuenta reglas para cubrir su cola. El [caso de tres](CodexBAvocetasTresReglasNecesarias.md)
  y el [caso de cinco](CodexBAvocetasCincoReglasNecesarias.md)
  requieren las exclusiones de cada padre. El [descuento a 50 tritos](CodexBAvocetasCincuentaTritos.md)
  usa los saldos de F4-362 y otros cálculos.
* [R2157–2160](CodexBAvocetasTodasLasFechas.md) combina la
  coordenada límite de R1354 con el corte de F4-361. Una sola
  cota controla una fecha por precisión en los permanentes de
  coordenada acotada. Queda abierta la existencia de un permanente.

---

Cada entrada conserva su número. Al revisar un cruce se añade la fecha,
qué cambió, su fuente y qué queda por decidir. Una medición o un recuento
exacto en un tramo se identifican por separado de una prueba universal.
