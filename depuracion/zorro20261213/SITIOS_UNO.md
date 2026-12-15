# Gatas y Ratón · Qué decisiones reservar y cuáles cambiar

14 de diciembre de 2026 · [Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Patrón y fecha de uno](PATRON_UNO.md) · [Base del laboratorio](VARIACIONES.md)

**En cada plazo hay tantas máscaras de visitas admisibles como máscaras de posiciones que permiten garantizarlo.** Tienen la misma distribución de costes, aunque las máscaras que funcionan pueden ser disjuntas. Por ejemplo, en i=206, con 19 pasos adicionales, la primera pregunta admite exactamente las 2048 máscaras que terminan en 0. La segunda admite las otras 2048.

Con primera visita de cuatro en 85 se obtienen tres garantías para el plazo óptimo de uno.

| Qué se elige | Desde i | Peor caso | Alcance suficiente antes de i |
|---|---:|---:|---:|
| Dejar abierto un tramo final | 123 | 6 candidatas | 53 pasos |
| Reservar de antemano posiciones que pueden estar separadas | 123 | 4 posiciones | 53 pasos |
| Corregir el patrón tras leer una cifra elegida por el calendario | 188 | 3 posiciones | 351 pasos |

Los seis límites de cantidad y alcance se alcanzan. En la tercera fila se puede necesitar retroceder más para gastar una corrección menos. Las decisiones se refieren a una prescripción de visitas antes de construir el origen.

## Población

T sobre enteros positivos divide por dos en pares y toma (3x+1)/2 en impares. Continúa tras 1. Sean xⱼ=Tʲn, yⱼ=Tʲ(n+1), y pⱼ,qⱼ los pesos de entradas impares de cada lado en [0,j). Se exige xⱼ≥n y 2 max(xⱼ,yⱼ)≤17n hasta H inclusive, con x_H=y_H y p_H=q_H. Una visita de J en k significa que Tʲu=xₖ para algún 0<u<n y 0≤j≤min(k,J).

Se fija la primera visita de cuatro en h=85 y la de uno en i≥123. Escribimos S(k)=3ᵖ/2ᵏ con el menor entero p que da S(k)>1. Se exige 1<S(i)<3/2. El plazo D(S) es el mínimo H−i de las [once ventanas](CALENDARIO_UNO.md#las-once-ventanas) con S=S(i). El presupuesto es H−i≤D(S)+δ para un entero δ≥0. En cada realización se permite variar n.

De 86 a i−1 se numeran de izquierda a derecha las m candidatas con 3/2<S(k)<27/16. El bit bajo de la máscara representa la primera. Como **patrón**, un 1 prescribe una visita de cuatro en esa fecha exacta, y un 0 su ausencia. Como **reserva**, un 1 permite fijar esa cifra y un 0 la deja a elección de quien plantea el problema. También se estudia la distancia mínima de Hamming desde una palabra propuesta a un patrón admisible.

Por [la clasificación de patrones](PATRON_UNO.md#el-mínimo-al-fijar-todo), la necesidad para cualquier origen está demostrada hasta i=1617915882. Sin tope en i se clasifica la existencia de orígenes arbitrariamente grandes con fechas y patrón fijos. El límite de probabilidad de esta ficha usa esa segunda población. Se cuenta cada máscara una vez, con independencia de cuántos orígenes la realicen.

## Seis formas de la condición

Un enlace entre dos candidatas consecutivas está habilitado si la segunda tiene fase menor que 51/32. Sea E la aparición de un **01** sobre algún enlace habilitado. La primera visita fija en 85 tiene cifra 1 y nunca inicia un 01. Sea Zⱼ la condición de acabar en al menos j ceros, con Z₀ siempre cierta y Z∞ siempre falsa.

Se leen las primeras tres columnas de [la tabla de 24 filas](PATRON_UNO.md#el-mínimo-al-fijar-todo) y se llama a al primer índice 0, 1 o 2 cuyo exceso es ≤δ. Si ninguno sirve, a=∞. Se repite con las tres columnas de regreso para obtener b. La condición exacta es

    Zₐ  o bien  (Zᵦ y E).

[ReservaFija.lean](ReservaFija.lean) comprueba la monotonía en cada terna de columnas y que sólo se dan (0,0), (1,0), (1,1), (2,1), (∞,1), (∞,2). Basta δ de 0 a 65 porque ningún exceso finito supera 65. En el cálculo, 3 codifica el umbral infinito y 99 una entrada imposible de la tabla.

Al plazo óptimo δ=0 basta esta reducción.

| Banda de S(i) | (a,b) | Sitios fijos mínimos |
|---|---|---:|
| (1,17/16) | (∞,2) | 4 |
| (17/16,9/8) | (1,0) | 1 |
| (9/8,153/128) | (2,1) | 2 |
| (153/128,2228224/1594323) | (∞,1) | 3 |
| (2228224/1594323,262144/177147) | (1,0) | 1 |
| (262144/177147,3/2) | (∞,1) | 3 |

Los extremos se excluyen por los factores 2 y 3 a estas alturas.

## Qué reservas sirven

Las últimas b posiciones deben estar reservadas y se fijan en 0. De faltar una se podría imponer allí un 1. Quedan N=m−b posiciones. Si a=b ya se ha terminado. En los otros casos hay que conseguir un 01 habilitado dentro de las N posiciones, pues los ceros de la cola no pueden terminarlo. Cuando a es finito y a=b+1, se añade al final un **1 auxiliar**, siempre disponible, con el último enlace habilitado. Así se incluye la posibilidad de fijar otro cero real al final.

Se cortan los tramos donde el enlace está deshabilitado. Dentro de cada tramo todos los enlaces están habilitados. **La reserva sirve exactamente cuando hay dos posiciones reservadas en un mismo tramo**, contando el 1 auxiliar si existe.

* Con dos posiciones se escribe 0 en la primera y 1 en la segunda. En algún lugar entre ambas hay un 01. El valor de las demás cifras es irrelevante.
* Si hay a lo sumo una en cada tramo, se imponen unos a su izquierda y ceros a su derecha. Un tramo sin reservas se puede llenar de unos. En el tramo del 1 auxiliar se imponen unos. Así nunca hay un ascenso, cualquiera que sea la respuesta en las posiciones reservadas.

En particular, **elegidas las posiciones**, ver el exterior antes de darles valor no mejora la garantía. [ReservaFija.lean](ReservaFija.lean) prueba ambas direcciones para una cadena arbitraria de enlaces, incluso si se exige 1 en la última posición controlada al construir el testigo. En un tramo de longitud tres se pueden reservar sólo sus extremos.

Si a es finito bastan y hacen falta a posiciones en total. Si a=∞ se necesitan b+2. La existencia de los enlaces dentro de las últimas seis candidatas se sigue de [la reserva final anterior](PATRON_UNO.md#cuántas-decisiones-hay-que-dejar-abiertas). Se pueden usar las mismas fechas y suprimir las decisiones superfluas. Ninguna elección separada acorta la anticipación mínima, pues dejar libre toda la ventana que contiene una reserva válida también sirve.

En i=439 basta reservar 386, 394, 421 y 432 y fijarlas en 0,1,0,0. Las decisiones 405 y 413 son libres, al igual que todas las anteriores a 386. Con 52 pasos faltaría 386. El caso exige cuatro sitios y 53 pasos.

## Por qué coinciden los conteos

Para cada patrón x sea f(x) su exceso mínimo, usando 99 si es imposible. Se recorre una vez cada coordenada. En cada pareja de máscaras que difieren sólo en esa cifra, se deja el coste menor en la que lleva 1 y el mayor en la que lleva 0. Cada paso permuta los costes y preserva el número de éxitos a cualquier corte.

Al final, en la máscara R se han aplicado mínimos en las posiciones de R y máximos en las demás, en el orden elegido. Si una asignación de la reserva funciona frente a todo exterior, el resultado es ≤δ. Si el resultado es ≤δ, cada exterior fijo admite alguna respuesta de la reserva. Se ve por inducción al añadir una cifra, o interpretando mínimo como «existe» y máximo como «para todo» al comparar con δ. Por la equivalencia anterior, los dos extremos coinciden para cada R. El resultado de ordenar es por tanto el exceso mínimo garantizado por esa reserva, **en cualquier orden de las coordenadas**. [OrdenReserva.lean](OrdenReserva.lean) prueba la identificación bajo la equivalencia de cuantificadores y la conservación del conteo para todo coste natural sobre palabras binarias.

Esto determina además el solapamiento al interpretar una misma máscara de las dos maneras. Si b≥1, patrón y reserva exigen valores opuestos de la última cifra y sus éxitos son disjuntos. Si b=0, su unión lo cubre todo. En efecto, a es 0 o 1 y la última cifra o bien permite el patrón al valer 0 o bien se puede fijar en 0 por estar reservada.

## Una lectura y tres cambios

Ahora se recibe un patrón cualquiera y se permite modificarlo. La meta sigue siendo D(S). Se pueden fijar las b últimas cifras en 0 y, si a es finito, basta poner a ceros finales. El patrón de unos muestra que en este último caso hay que poder cambiar a cifras, ya que tras imponer los b ceros todavía falta un cero o un 01.

Cuando a=∞ hay que producir un 01 antes de la cola. Si dos enlaces habilitados comparten centro, se lee sólo ese centro. Si vale 0 se escribe 1 a la derecha. Si vale 1 se escribe 0 a la izquierda. Basta una corrección además de las b finales. El patrón de unos exige al menos b+1. Sin ese triple, los enlaces son disjuntos y se puede imponer **10 en cada uno** y unos en la cola. Cada posible regreso cuesta dos cambios. Así el peor coste es b+2, incluso teniendo acceso al patrón completo.

Estos argumentos valen también al limitar la zona editable a una ventana final. Se pueden llenar de unos todas las cifras anteriores a la ventana para impedir cualquier ayuda del exterior. Para usar un solo cambio en un regreso se necesita el triple completo dentro de la zona editable y antes de los ceros obligatorios.

### La distancia exacta de 351

Dos enlaces habilitados consecutivos tienen necesariamente saltos de ocho y ocho. Al llegar por once la fase supera 6561/4096. Multiplicar por 243/256 muestra que el último elemento del triple tiene fase en (3/2,12393/8192), la [banda de primera visita estricta](RELOJ_CUATRO.md#el-adelanto-estricto). Recíprocamente, desde esa banda los dos saltos inversos son de ocho y las dos últimas fases son bajas. No hay tres enlaces habilitados seguidos porque al salir de la banda estricta se salta once. Si u es el final de un triple, las dos candidatas siguientes son u+11 y u+19.

La primera marca estricta posterior a 85 es 169. El primer triple disponible es 153,161,169. Para i=187 se deben omitir 169 y 180, con lo que el triple no está disponible. Los cuatro pares anteriores son 96–104, 115–123, 134–142 y 153–161. Escribir 10 en cada uno y 11 al final da el único patrón a distancia cuatro en esa fecha.

Para una fecha admisible i≥188, que necesariamente supera 188, se puede elegir una marca u≥169 con u+19<i y i≤u+335. En efecto, se parte de 169 y las [marcas siguientes](RetornoCuatro.lean) distan a lo sumo 317. Si u es la última que deja dos candidatas posteriores antes de i, la siguiente marca v cumple v+19≥i. La igualdad es imposible porque v+19 es candidata e i está en la banda de uno. Luego i≤u+335. El triple comienza en u−16, a lo sumo **351 pasos** antes de i. Por tanto bastan tres correcciones y una lectura desde i=188. El umbral es óptimo por 187.

En i=4804 la fase es 3³⁰³¹/2⁴⁸⁰⁴ y el plazo óptimo es cuatro. Los dos ceros finales ocupan 4786 y 4797. La única marca estricta entre 4469 y 4804 es 4786, ya ocupada por esa cola de ceros. El triple más reciente utilizable es 4453,4461,4469. Con 350 pasos su primera cifra queda fuera. El argumento de los pares 10 da entonces un patrón que exige cuatro cambios. Con 351 se lee la cifra de 4461 y se puede corregir uno de sus vecinos.

[TresCambios.lean](TresCambios.lean) prueba la regla de una lectura, la obstrucción sin triple, las desigualdades de la banda, la existencia de las cinco fases en el alcance indicado y el descarte de un triple más reciente en 4804. La lectura de una cifra puede llevar a corregir otra anterior. Se modifica la prescripción antes de escoger n, sin alterar una órbita ya fijada.

## Reservar posiciones al azar

En las fechas con a=∞ se reservan las b últimas posiciones y se elige un subconjunto uniforme de k de las N anteriores, sin reemplazo. Se estudia la probabilidad de que esa reserva permita garantizar D. La ley se refiere a **sitios**, sin hipótesis aleatoria sobre órbitas.

Si hay u tramos de una posición, v de dos y w de tres, el número de subconjuntos de tamaño k que fallan es el coeficiente de zᵏ en

    (1+z)ᵘ (1+2z)ᵛ (1+3z)ʷ.

Cada tramo permite a lo sumo una reserva para que todavía haya fallo. Si se prueba sólo con parejas contiguas se pierde la posibilidad de usar los dos extremos de una terna. En esa regla restringida el último factor es (1+3z+z²)ʷ. La probabilidad de éxito es uno menos el coeficiente dividido por el binomial de N sobre k. Por ejemplo, para i=206 quedan diez posiciones tras la cola y hay 210 maneras de reservar cuatro. La regla contigua falla en 86, la completa en 68. En i=4804 quedan 503 posiciones y hacen falta 26 o 25 para cubrir al menos la mitad de las elecciones, respectivamente.

### Escala de la mediana

Al crecer N por las fechas con a=∞, si k/√N tiende a c≥0, la probabilidad de éxito tiende a **1−exp(−ρc²)**. La constante para la regla completa es

    ρ = (log(17/16) + log(4131/4096)) / log(9/8).

Para la regla contigua se omite el segundo sumando. Las medianas mínimas divididas por √N tienden así a √(log 2 / ρ), aproximadamente 1,0867 y 1,1605. Se da una demostración para la ley de máscaras del calendario sin límite de fecha.

La coordenada log(s/(3/2)) de una candidata recorre una rotación de longitud log(9/8). Los dos incrementos posibles, log(243/256) y log(2187/2048), difieren en esa longitud. La rotación es irracional por los exponentes de 2 y 3. La [prueba por rejillas](ROTACION_VISITA.md#cómo-elegir-la-salida) da las frecuencias de intervalos por longitud. Un enlace habilitado cuenta una pareja contigua y tiene frecuencia log(17/16)/log(9/8). Un triple cuenta además una pareja entre extremos y su frecuencia es log(4131/4096)/log(9/8). Quitar las posiciones de borde altera en una cantidad acotada el recuento. Hay pues ρN+o(N) parejas aptas.

Para justificar el límite, en inclusión y exclusión de orden fijo j≥1 se eligen j parejas distintas. Las selecciones disjuntas son (ρN)ʲ/j!+o(Nʲ), ya que cada pareja toca un número acotado de otras. La probabilidad de incluir sus 2j posiciones es (k)₂ⱼ/(N)₂ⱼ, con productos descendentes. Su aportación tiende a (ρc²)ʲ/j!. Entre las selecciones con solapamiento, si hay r componentes de parejas enlazadas por posiciones comunes, hay O(Nʳ) elecciones porque cada componente está dentro de un tramo de tamaño acotado. Cubren al menos 2r+1 posiciones, así que su contribución es O(N⁻¹ᐟ²). Los truncamientos pares e impares acotan la probabilidad de fallo y convergen a exp(−ρc²). La monotonía en k se obtiene tomando los k primeros elementos de una permutación uniforme. El límite es continuo y estrictamente creciente para el éxito, lo que da las medianas.

## Tablas A/B/C/D de Fase 3

Todas las comparaciones parten de corte cero con la población fija dentro de cada índice. A y B cuentan la fórmula sola al inicio y al nuevo corte. C y D cuentan la unión de las dos reglas en los mismos cortes. La columna D se distingue del plazo D(S). Las dos últimas columnas restan C y D de la población. [El lote completo](sitios_uno_20261214.jsonl) guarda 560 puntos con 475188 votos y genera 514 comparaciones en [SQLite](VARIACIONES.md).

### Patrón y reserva sobre la misma máscara

En `abc_patron_reserva` el índice es i y el corte es δ en pasos. La fórmula interpreta la máscara como patrón. La otra regla la interpreta como reserva. Se mide el solapamiento de dos preguntas distintas. En i=206 con δ=19 la unión cubre la población porque las mitades se complementan. Cada pregunta por separado deja abierta la mitad.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|125|27|16|5|8|10|16|6|0|
|128|27|16|2|13|4|16|12|0|
|141|19|32|2|16|4|32|28|0|
|150|19|64|14|64|28|64|36|0|
|193|19|2048|808|1940|1616|2048|432|0|
|193|65|2048|808|1940|1616|2048|432|0|
|206|8|4096|808|808|1616|1616|2480|2480|
|206|19|4096|808|2048|1616|4096|2480|0|
|206|38|4096|808|3772|1616|4096|2480|0|
|206|65|4096|808|4096|1616|4096|2480|0|

### Qué reservas garantizan el presupuesto

En `abc_sitios_uno` se mantienen i, δ y las máscaras. La fórmula comprueba los ceros finales y el par contiguo cuando haga falta. Se admite la última cifra real con el 1 auxiliar. La segunda regla añade los pares separados dentro de un tramo, también con el auxiliar. Un pendiente es una reserva que permite a algún exterior frustrar el plazo.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|125|27|16|5|8|5|8|11|8|
|128|27|16|2|10|2|13|14|3|
|141|19|32|2|16|2|16|30|16|
|141|46|32|2|32|2|32|30|0|
|177|19|512|431|512|485|512|27|0|
|187|19|1024|175|512|175|512|849|512|
|187|38|1024|175|889|175|916|849|108|
|193|19|2048|754|1778|808|1940|1240|108|
|193|65|2048|754|1778|808|1940|1240|108|
|206|8|4096|754|754|808|808|3288|3288|
|206|19|4096|754|2048|808|2048|3288|2048|
|206|38|4096|754|3691|808|3772|3288|324|
|206|65|4096|754|4096|808|4096|3288|0|

### Cambios por patrón

En `abc_distancia_uno` el índice es i y se cuentan patrones de partida. Se fija δ=0 y se mueve la cantidad de cifras que pueden cambiar. La fórmula fija la cola y el último enlace habilitado, incluido el auxiliar cuando exista. La regla ampliada elige el enlace que requiere menos cambios tras ver la palabra. Cuando el patrón ya sirve, el coste ampliado es cero.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|141|3|32|2|30|2|30|30|2|
|141|4|32|2|32|2|32|30|0|
|150|1|64|8|32|14|44|50|20|
|150|2|64|8|56|14|62|50|2|
|177|1|512|256|512|485|512|27|0|
|187|1|1024|64|320|175|605|849|419|
|187|2|1024|64|704|175|941|849|83|
|187|3|1024|64|960|175|1023|849|1|
|187|4|1024|64|1024|175|1024|849|0|
|193|1|2048|256|1024|808|1832|1240|216|
|193|2|2048|256|1792|808|2048|1240|0|
|206|1|4096|256|1280|808|2640|3288|1456|
|206|2|4096|256|2816|808|3880|3288|216|
|206|3|4096|256|3840|808|4096|3288|0|

### Garantía para todo patrón

En `abc_editar_uno` el índice es el tope de i. Se cuenta una vez cada fecha con fase de uno desde 123. Se mueve la cantidad de posiciones que pueden necesitar corrección. La fórmula fija de antemano los sitios y valores. Se añade la estrategia que lee el centro de un triple cuando se exige regreso. Hasta 8192 hay 448 fechas que necesitan cuatro posiciones fijas. En 444 de ellas una lectura reduce el coste a tres. Las cuatro excepciones son 141, 160, 168 y 187.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|512|2|143|0|62|0|114|143|29|
|512|3|143|0|122|0|139|143|4|
|512|4|143|0|143|0|143|143|0|
|1100|2|360|0|155|0|298|360|62|
|1100|3|360|0|306|0|356|360|4|
|4096|2|1466|0|630|0|1236|1466|230|
|4096|3|1466|0|1244|0|1462|1466|4|
|8192|1|2978|0|834|0|834|2978|2144|
|8192|2|2978|0|1282|0|2522|2978|456|
|8192|3|2978|0|2530|0|2974|2978|4|
|8192|4|2978|0|2978|0|2978|2978|0|

### Alcance para tres cambios

En `abc_ventana_uno` se cuentan las fechas admisibles desde 188 hasta el índice. Se permiten como máximo tres correcciones en los últimos L pasos antes de i, incluyendo i−L. Se comparan los sitios fijos con la posibilidad de elegir qué vecino del centro cambiar. La última ampliación incorpora 4804, 5858, 6912 y 7966.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|512|53|119|0|102|0|105|119|14|
|512|240|119|0|102|0|119|119|0|
|4096|267|1442|0|1224|0|1442|1442|0|
|4096|286|1442|0|1224|0|1442|1442|0|
|8192|10|2954|0|1272|0|1272|2954|1682|
|8192|40|2954|0|2510|0|2510|2954|444|
|8192|52|2954|0|2510|0|2510|2954|444|
|8192|53|2954|0|2510|0|2575|2954|379|
|8192|156|2954|0|2510|0|2848|2954|106|
|8192|240|2954|0|2510|0|2908|2954|46|
|8192|267|2954|0|2510|0|2934|2954|20|
|8192|286|2954|0|2510|0|2938|2954|16|
|8192|305|2954|0|2510|0|2942|2954|12|
|8192|324|2954|0|2510|0|2946|2954|8|
|8192|332|2954|0|2510|0|2950|2954|4|
|8192|350|2954|0|2510|0|2950|2954|4|
|8192|351|2954|0|2510|0|2954|2954|0|

### Cuándo se cubre la mitad de las reservas

En `abc_mitad_uno` se cuentan las fechas desde 123 hasta el índice que requieren un 01 al plazo óptimo. Los b ceros finales ya están reservados. El corte k permite tomar hasta k posiciones adicionales, saturando en N. Se cuenta cada fecha si el éxito alcanza al menos la mitad de las elecciones uniformes. La fórmula usa parejas contiguas y la regla ampliada también las separadas. Se redujo la mediana en una posición para 681 fechas, en dos para 873 y en tres para 15. En las otras 127 quedó igual.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|512|6|81|0|54|0|61|81|20|
|512|7|81|0|71|0|78|81|3|
|512|8|81|0|81|0|81|81|0|
|4096|20|836|0|596|0|680|836|156|
|4096|24|836|0|836|0|836|836|0|
|8192|4|1696|0|18|0|22|1696|1674|
|8192|8|1696|0|88|0|102|1696|1594|
|8192|12|1696|0|208|0|244|1696|1452|
|8192|16|1696|0|381|0|430|1696|1266|
|8192|20|1696|0|596|0|680|1696|1016|
|8192|24|1696|0|850|0|969|1696|727|
|8192|28|1696|0|1158|0|1316|1696|380|
|8192|30|1696|0|1326|0|1509|1696|187|
|8192|31|1696|0|1409|0|1611|1696|85|
|8192|32|1696|0|1505|0|1696|1696|0|
|8192|34|1696|0|1696|0|1696|1696|0|

## Controles y límites

El [control principal](control_sitios_uno.py) recupera 62538 votos de las decisiones consecutivas y 99840 votos sobre patrones en `afirmaciones.db`. Ordena los costes en ambos sentidos y los contrasta con la prueba de los tramos. La mediana se calcula por recurrencia desde el último sitio. Se guardan [los conteos y bordes](evidencia_sitios_uno.txt).

El [cotejo independiente](verificar_sitios_uno.py) busca las fusiones por entradas individuales. Para las fechas seleccionadas hasta 206 usa las palabras completas. Cuantifica los bits de cada reserva en ambos órdenes, calcula distancias recorriendo el cubo binario y compara los dos eventos de cada máscara. Para las fechas posteriores hasta 8192 usa el recorrido sobre las últimas seis decisiones con las demás a uno. Recupera los tramos anteriores por potencias enteras para revisar los triples y usa el producto de polinomios para contar fallos. Comprueba los 475188 votos del lote o de la base generada.

La opción de órbitas produce los tres enteros de partida y recorre ambos lados hasta la fusión. En i=187 se corrige el único patrón de distancia cuatro cambiando 96, 104, 169 y 180. El resultado se realiza con H=191 y n=5760787460968239934637089678734883504874900399765732613115. Para i=4804 se prueban los dos valores del centro 4461. Con centro 1 se corrige 4453 y con centro 0 se corrige 4469, además de los dos ceros finales. Las órbitas se fusionan en H=4808 con 487 y 488 visitas anteriores de cuatro respectivamente. Se comprueba cada visita por el árbol inverso.

```sh
python3 -B control_sitios_uno.py --salida sitios_uno_20261214.jsonl
python3 -B verificar_sitios_uno.py --lote
python3 -B verificar_sitios_uno.py
python3 -B verificar_sitios_uno.py --solo-orbitas
```

La formalización en Lean es parcial. Queda enlazar las palabras binarias y las reservas con las órbitas para obtener un único teorema formal, y formalizar el límite de probabilidad. El trabajo conserva el alcance físico de la tabla de entrada. La transferencia al representante para un origen fijo sigue siendo una pregunta distinta.
