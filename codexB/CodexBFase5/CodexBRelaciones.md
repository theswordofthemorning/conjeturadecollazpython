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

---

Cada entrada conserva su número. Al revisar un cruce se añade la fecha,
qué cambió, su fuente y qué queda por decidir. Una medición o un recuento
exacto en un tramo se identifican por separado de una prueba universal.
