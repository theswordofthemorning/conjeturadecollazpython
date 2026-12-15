# Gatas y Ratón · Fijar el patrón de cuatro y la fecha de uno

14 de diciembre de 2026 · [Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Visitas intermedias](INTERMEDIAS.md) · [Las primeras fechas](FECHAS_JUNTAS.md) · [SQLite](VARIACIONES.md)

**Con primera visita de cuatro en 85, desde i=123 basta reservar las seis últimas candidatas para alcanzar el plazo óptimo de la primera visita de uno en i.** Las decisiones anteriores se pueden fijar libremente. La primera fecha que necesita las seis es 439. Allí hay que empezar a decidir 53 pasos antes. Si se fija todo el patrón, hay elecciones imposibles y las posibles necesitan a lo sumo **69 pasos** desde i hasta la fusión. Los tres límites se alcanzan.

Si se permiten [posiciones separadas](SITIOS_UNO.md), bastan cuatro. Desde 188 una lectura permite bajar a tres cambios a costa de ampliar la ventana hasta 351 pasos.

## Población y pregunta

En enteros positivos, T divide por dos en pares y toma (3x+1)/2 en impares. Se continúa tras 1. Sean xⱼ=Tʲn, yⱼ=Tʲ(n+1) y pⱼ,qⱼ sus pesos de entradas impares en [0,j). Para 0≤j≤H se exige xⱼ≥n y 2 max(xⱼ,yⱼ)≤17n, con x_H=y_H y p_H=q_H. Se llama visita de J en k a la existencia de 0<u<n con Tʲu=xₖ para algún 0≤j≤min(k,J).

Fijamos la **primera** visita de uno en i y el conjunto **exacto** E de fechas k<i con visita de cuatro. Añadir una sola visita cambia la pregunta. Se minimiza d=H−i variando n, con todas las condiciones en un mismo origen. Para E vacío rige [el empate](RELOJ_CUATRO.md). Aquí E es finito y no vacío, h=min E, b=max E. Los resultados de necesidad valen para todos los orígenes con i≤1617915882. Sin tope en i se clasifica la existencia a fechas fijas con n arbitrariamente grande. Las construcciones dan clases módulo 2ᴴ en sus levantamientos suficientemente altos. La cota de 69 es sobre los mínimos.

Sea S(k)=3ᵖ/2ᵏ con p el menor entero que da S(k)>1. Son necesarias las condiciones

* 3/2<S(h)<12393/8192 y h≥85,
* 3/2<S(k)<27/16 en cada k de E,
* 1<S=S(i)<3/2.

De h a i−1 se escriben, en orden, todas las candidatas con fase entre 3/2 y 27/16. Se marca 1 si la fecha está en E y 0 si se omite. La primera cifra es 1. Se toman dos datos.

* ε vale 1 cuando aparece **01** en cifras consecutivas y la segunda fecha tiene fase menor que 51/32. Vale 0 en otro caso.
* t es el número de ceros al final, truncado en dos. Se cuentan desde la última candidata anterior a i, aunque esté omitida.

## El mínimo al fijar todo

El plazo de referencia D(S) es el primer d de las [once ventanas](CALENDARIO_UNO.md#las-once-ventanas) que cumple 1<S·3ᵃ/2^(d−4)<17/16. Antes de 123 también usamos D como referencia. Buscamos la fila de S en intervalos abiertos. Se **suma a D** la entrada de la columna (ε,t). La cruz significa imposibilidad para cualquier plazo en la población indicada. Las fases no alcanzan los límites por factorización.

| Desde | Hasta | (0,0) | (0,1) | (0,2) | (1,0) | (1,1) | (1,2) |
|---:|---:|---:|---:|---:|---:|---:|---:|
|1|153122387330596864/150094635296999121|57|19|19|38|19|0|
|153122387330596864/150094635296999121|292057776128/282429536481|65|19|19|38|19|0|
|292057776128/282429536481|134217728/129140163|65|19|19|46|19|0|
|134217728/129140163|557056/531441|46|19|19|27|19|0|
|557056/531441|17/16|46|27|27|27|27|0|
|17/16|74766790688768/68630377364883|19|0|0|0|0|0|
|74766790688768/68630377364883|142606336/129140163|27|0|0|0|0|0|
|142606336/129140163|9/8|19|0|0|0|0|0|
|9/8|19140298416324608/16677181699666569|×|19|0|×|0|0|
|19140298416324608/16677181699666569|36507222016/31381059609|×|27|0|×|0|0|
|36507222016/31381059609|153/128|×|19|0|×|0|0|
|153/128|9345848836096/7625597484987|×|19|19|×|0|0|
|9345848836096/7625597484987|17825792/14348907|×|27|27|×|0|0|
|17825792/14348907|81/64|×|19|19|×|0|0|
|81/64|2392537302040576/1853020188851841|×|19|19|19|0|0|
|2392537302040576/1853020188851841|4563402752/3486784401|×|27|27|27|0|0|
|4563402752/3486784401|1168231104512/847288609443|×|19|19|19|0|0|
|1168231104512/847288609443|536870912/387420489|×|27|27|27|0|0|
|536870912/387420489|2228224/1594323|×|8|8|8|0|0|
|2228224/1594323|729/512|×|0|0|0|0|0|
|729/512|299067162755072/205891132094649|19|0|0|0|0|0|
|299067162755072/205891132094649|570425344/387420489|27|0|0|0|0|0|
|570425344/387420489|262144/177147|19|0|0|0|0|0|
|262144/177147|3/2|19|19|19|19|0|0|

Si k es la última candidata, sólo se descarta por completo el patrón cuando k está ocupada y ocurre alguna de dos cosas. O bien i=k+2, o bien i=k+5 y ε=0. Dejar dos ceros finales tras un regreso bajo asegura D. **En i=122** las candidatas son 85, 96, 104 y 115. El patrón 1000 exige 4+19=23 pasos y 1111 exige 4+65=69. El segundo se realiza en H=191. También se necesitan 69 para el patrón de todas las candidatas en i=206.

## Cuántas decisiones hay que dejar abiertas

Se quiere alcanzar D para **cualquier** prefijo ya escrito. Se permite elegir las últimas K cifras posteriores a h. El valor L mide los pasos desde la primera cifra reservada hasta i. Los mínimos simultáneos son los siguientes.

| Desde | Hasta | K candidatas | L pasos |
|---:|---:|---:|---:|
|1|2195382771/2147483648|4|34|
|2195382771/2147483648|282429536481/274877906944|6|53|
|282429536481/274877906944|17/16|5|45|
|17/16|2187/2048|1|7|
|2187/2048|9/8|1|10|
|9/8|153/128|2|10|
|153/128|19683/16384|4|29|
|19683/16384|334611/262144|3|21|
|334611/262144|43046721/33554432|5|40|
|43046721/33554432|177147/131072|4|32|
|177147/131072|2228224/1594323|3|24|
|2228224/1594323|729/512|1|5|
|729/512|262144/177147|1|8|
|262144/177147|3/2|4|35|

Para cualquier h admisible hace falta espacio, **i−h>L**. Cuando se cumple, una misma terminación sirve para todos los prefijos, cambiando el origen. Cuando falla, ni siquiera hay un patrón con esa primera h que alcance D. Para h=85 se cumple siempre desde i=123. Hasta 138 las fechas a comprobar son 125, 128, 131, 133 y 136, con L respectivamente 10, 32, 8, 10 y 21. A partir de 139 basta la cota de 53.

**Caso extremo.** Para i=439, p=277 y D=4 las seis candidatas finales son 386, 394, 405, 413, 421, 432. Si se eligen todas hasta 375, las terminaciones de plazo cuatro son 010000, 011000, 010100 y 011100. Necesitan omitir 386 y volver en 394. Fijar también 386 a uno eleva el mínimo a 23, incluso optimizando las otras cinco. Si se eligen las 38 fechas desde 85, son 69. Se verifican órbitas hasta H=443, 462 y 508, respectivamente.

**Por qué basta comprobar el prefijo de unos.** Ese prefijo carece de un 01 y termina en 1. Si la columna sin regreso da exceso cero con t ceros finales, basta reservar esos t. Si se usa un regreso, se numeran las candidatas hacia atrás desde cero. Se requiere una fase menor que 51/32 en algún índice j≥t y un cero en j+1. Reservar j+2 posiciones basta, rellenando con unos las demás salvo los t ceros finales. En el prefijo de unos todo regreso exige dejar libres al menos esas posiciones. Para los demás prefijos, un regreso adicional o una racha final más larga de ceros nunca encarece el cierre, como se ve columna a columna. Esto da la necesidad y la suficiencia. También prueba el criterio de espacio porque h nunca se puede convertir en el cero que inicia el regreso.

Para obtener la tabla se parte de la última candidata. Sea r=i−k y a la diferencia de los pesos mínimos. En la última fecha la fase vale S·2ʳ/3ᵃ. El [retorno de ocho u once](OchoOnce.lean) exige r≤10 y, si r≥8, fase menor que 128/81. Al multiplicar las cotas sólo quedan cinco posibilidades.

| Banda de S | r | a |
|---|---:|---:|
| (1,2187/2048) | 7 | 4 |
| (2187/2048,9/8) | 10 | 6 |
| (9/8,81/64) | 2 | 1 |
| (81/64,729/512) | 5 | 3 |
| (729/512,3/2) | 8 | 5 |

Al retroceder desde una fase s, se multiplica por 256/243 y se restan ocho fechas si s<6561/4096. Por encima se multiplica por 2048/2187 y se restan once. Es la inversa de la rotación en las candidatas. Se divide además en 51/32 para identificar los regresos. Bastan los índices de 0 a 4 para hallar una opción en todas las filas. La comprobación recursiva agota cada intervalo y obtiene siempre K≤6 y L≤53. [ReservaSeis.lean](ReservaSeis.lean) contrasta las subdivisiones con estas catorce filas y verifica las desigualdades de i=439. El primer caso se determina por enumeración entera.

## Prueba de los plazos

Se usa Wⱼ=3^(pⱼ)/2ʲ. En el tramo necesario, las [cotas físicas](VentanaFisica.lean) con fecha i sirven hasta min(H,i+150). Antes de uno se usa también la [equivalencia de las visitas puntuales](UmbralIntermedio.lean) desde 85. Para n arbitrariamente grande se fija la palabra hasta la última fecha necesaria pasando a una subsucesión. Al dividir por n, los términos aditivos desaparecen y los extremos de las desigualdades quedan excluidos por los factores 2 y 3.

El [control racional](control_patron_uno.py) lleva intervalos abiertos de W por cada terna (z,c,u) de [las visitas intermedias](INTERMEDIAS.md#construcción-de-cualquier-patrón). Aquí u=xⱼ mod 81. Se hacen dos cálculos.

1. **Entrada en b.** Para descartar, dieciséis avances desde las 190 ternas previas, con todas las alturas permitidas, dejan nueve ternas de visita. Si ε=0 se quitan (1,2,20) y (1,2,47) por [el cierre de la primera llegada](INTERMEDIAS.md#por-qué-no-se-puede-fusionar-antes). Para construir basta (0,11,47), y con ε=1 se añade (1,2,20). La construcción previa puede terminar en (1,2,47) en vez de (1,2,20). El paso siguiente tiene que ser impar porque W_b<2. Tras él los restos coinciden módulo 81.
2. **Hasta la siguiente candidata.** Se separan los saltos de ocho y once cortando la fase en 128/81. En una candidata de fase s sólo caben W=s y W=3s por suelo y techo. Para cada bit a se actualiza W por 3ᵃ/2 y el resto por 41(3ᵃu+a) módulo 81. El nuevo W debe quedar entre 1 y 17/6 si z=0 o entre 1 y 17/2 si z>0. En cada paso se recoge por separado la posible llegada de uno por entrada par, resto 2 módulo tres y W<3/2. Para seguir sin visita, en el descarte se impone W>3/2 ante resto 2 módulo tres y W>27/16 en restos 20 y 47. En la construcción se exige W mayor que todas las ganancias 3ᵃ/2ʲ de antecesores de profundidad j≤4 y peso a. Se excluye la marca final (0,2,59) al seguir. En la siguiente candidata se conserva únicamente la omisión.
3. **Fechas fijas.** En los extremos de un salto se cruza con la banda de la fase calculada o su triple. Para una fase concreta al llegar, la fase y el salto anteriores son únicos. En la salida a uno, S y r recuperan también la fase anterior. Por inducción, al volver por las bandas de una construcción se reconstruyen precisamente las fechas fijadas desde b. En cada arista basta invertir el factor de pendiente y elegir una banda que la contenga. El prefijo hasta b viene dado por el patrón. La unión de abiertos que se tocan es inocua en las fechas efectivas. Cada extremo proviene de una cota local con denominador de parte diádica a lo sumo 2¹² trasladada m pasos, con parte diádica a lo sumo 2^(m+12), o de un retroceso desde el cierre, que no la aumenta. La pendiente de una palabra desde j≥85 tras m pasos tiene denominador reducido 2^(j+m). No puede caer en el contacto. Al comparar capas iguales se usa esta misma observación en cada iteración finita.
4. **Fusión.** En i basta guardar el par (z,c) porque ya se han decidido todas las visitas pedidas. Como en [las dos fechas](FECHAS_JUNTAS.md), se retrocede en el par desde (0,2). El descarte admite 1<W<532/500 por la marca obligada. Para la construcción se toma 1<W<17/16 y la cola 1101, que acaba en (1,0). Las transiciones del par dependen sólo del bit de x y del propio par. Las restricciones de pendiente aseguran los márgenes en los levantamientos altos de la palabra completa. Se readmite la cola en cada capa para permitir todo plazo menor.
5. **Cierre finito.** En cada número de omisiones se cotejan las uniones por r para cada presupuesto de 4 a 93. También se compara el soporte final con un descarte que permite llegar a la marca o seguir sin ella 150 pasos. Esto cubre incluso plazos arbitrarios. Las capas tras tres omisiones en el descarte y cinco en la construcción son iguales a sus sucesoras, con 76 ternas sin regreso y 100 con él. Los costes ya son constantes desde dos omisiones. En todos los casos coinciden los dos cálculos para cada presupuesto. La subdivisión por extremos de las bandas y las once ventanas da las 24 filas.

[UltimaCandidata.lean](UltimaCandidata.lean) formaliza los cinco pares y sus intervalos a partir de las condiciones de fase. [TablaPatron.lean](TablaPatron.lean) comprueba las columnas imposibles, la última columna y la cota de 69 bajo la tabla de excesos y el mínimo de las once ventanas. Las dos tablas de Lean se cotejan con los cálculos racionales. Falta formalizar el transporte de conjuntos de intervalos con sus testigos, la identificación completa de los mínimos con órbitas y el argumento del peor prefijo.

## Tablas A/B/C/D de Fase 3

El corte inicial es cero. A y B cuentan la fórmula sola al inicio y al final. C y D cuentan la unión con la regla adicional en esos mismos cortes. La D del cruce se distingue del plazo D(S). Cada fila usa la misma población en ambos cortes. Los conteos son por patrones o fechas, sin ponderar por orígenes. [Los 399 puntos](patron_uno_20261214.jsonl) producen 370 comparaciones en [la base](VARIACIONES.md).

### Un voto por patrón

En `abc_patron_uno` se fija h=85. El índice es i y el corte, los pasos extra sobre D(S). Cada máscara decide todas las candidatas de 86 a i−1, con la primera en el bit bajo. La fórmula usa la columna de ε=0. La regla adicional usa la de ε=1 sólo si hay un 01 válido. Al llegar a 65 quedan exactamente las imposibilidades. Así, en i=193 quedan 108 incluso con plazo libre. En i=206, de los 3288 pendientes al inicio, 324 necesitan todo el aumento de 65.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|98|19|2|0|1|0|1|2|1|
|98|65|2|0|1|0|1|2|1|
|103|19|2|0|1|0|1|2|1|
|103|57|2|0|2|0|2|2|0|
|117|19|8|0|4|1|4|7|4|
|117|65|8|0|4|1|4|7|4|
|120|19|8|0|4|1|5|7|3|
|122|19|8|0|4|0|4|8|4|
|122|38|8|0|4|0|5|8|3|
|122|64|8|0|4|0|5|8|3|
|122|65|8|0|8|0|8|8|0|
|125|27|16|4|8|5|8|11|8|
|125|65|16|4|8|5|8|11|8|
|128|27|16|0|8|2|13|14|3|
|128|65|16|0|8|2|13|14|3|
|150|19|64|0|64|14|64|50|0|
|193|19|2048|0|1024|808|1940|1240|108|
|193|65|2048|0|1024|808|1940|1240|108|
|206|19|4096|0|2048|808|2048|3288|2048|
|206|38|4096|0|2048|808|3772|3288|324|
|206|64|4096|0|2048|808|3772|3288|324|
|206|65|4096|0|4096|808|4096|3288|0|

### Seis decisiones finales

En `abc_seis_uno` se eligen todas las candidatas anteriores a las seis últimas y se varían las 64 terminaciones, con las mismas dos reglas y unidades. En i=439 las cuatro terminaciones óptimas tienen máscaras 2, 6, 10 y 14.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|160|27|64|0|32|4|46|60|18|
|168|38|64|0|32|7|55|57|9|
|193|65|64|0|32|16|56|48|8|
|206|19|64|0|32|8|32|56|32|
|206|38|64|0|32|8|52|56|12|
|439|19|64|0|32|4|32|60|32|
|439|38|64|0|32|4|46|60|18|
|439|64|64|0|32|4|46|60|18|
|439|65|64|0|64|4|64|60|0|

### Un voto por fecha de uno

En `abc_reserva_uno` y `abc_anticipacion_uno` el índice es la fecha superior de la muestra completa desde 123 con 1<S<3/2. Se conserva i en el campo resto. La fórmula garantiza D con ceros finales sin necesitar un regreso. Se añade el recurso de formar un 01 de regreso bajo entre las últimas seis posiciones libres. Se permite el solapamiento. El corte cuenta candidatas en la primera serie y pasos antes de i en la segunda. Un pendiente indica que todavía no está garantizado D para todo prefijo.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|512|5|143|0|62|0|142|143|1|
|512|6|143|0|62|0|143|143|0|
|1100|5|360|0|155|0|356|360|4|
|1100|6|360|0|155|0|360|360|0|
|4096|5|1466|0|630|0|1451|1466|15|
|4096|6|1466|0|630|0|1466|1466|0|
|8192|1|2978|0|834|0|834|2978|2144|
|8192|2|2978|0|1282|0|1282|2978|1696|
|8192|3|2978|0|1282|0|1979|2978|999|
|8192|4|2978|0|1282|0|2660|2978|318|
|8192|5|2978|0|1282|0|2944|2978|34|
|8192|6|2978|0|1282|0|2978|2978|0|

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|512|52|143|0|62|0|142|143|1|
|512|53|143|0|62|0|143|143|0|
|4096|52|1466|0|630|0|1451|1466|15|
|4096|53|1466|0|630|0|1466|1466|0|
|8192|8|2978|0|451|0|451|2978|2527|
|8192|10|2978|0|1282|0|1282|2978|1696|
|8192|24|2978|0|1282|0|1979|2978|999|
|8192|35|2978|0|1282|0|2660|2978|318|
|8192|40|2978|0|1282|0|2694|2978|284|
|8192|45|2978|0|1282|0|2944|2978|34|
|8192|52|2978|0|1282|0|2944|2978|34|
|8192|53|2978|0|1282|0|2978|2978|0|

## Reproducción y contraste

El [cálculo principal](control_patron_uno.py) lee `fase3ramas` para H=126,145,164 y `fase3arbol` para H=172,191,210,229,248,256. Se recuperan pares (i,máscara) con primera fecha 85. Todos respetan sus cotas y están presentes los que deben alcanzar el mínimo en cada H. En H=256 son 157294 pares distintos, 89556 en su mínimo. Se conserva [la salida por horizonte](evidencia_patron_uno.txt).

El [control independiente](verificar_patron_uno.py) comienza en 85. Usa representantes enteros, preimágenes y una entrada por paso. No usa la rotación ni los intervalos para buscar fusiones. Para cada i hasta 206 guarda todas las máscaras y después fija a uno las cifras anteriores a las seis últimas. Comprueba 27282 costes o ausencias hasta 69 pasos, incluyendo las 64 terminaciones de i=439, y 215826 decisiones al plazo D(S) hasta i=8192. El descarte a cualquier plazo procede del cierre de bandas. Se verifican [seis órbitas enteras](orbita_patron_uno.txt) incluso por el árbol inverso, y cada uno de los 209982 votos guardados.

Desde esta carpeta, con la base generada, se puede reproducir el contraste.

```sh
python3 -B control_patron_uno.py --salida patron_uno_20261214.jsonl
python3 -B verificar_patron_uno.py
```

Queda estudiar la transferencia cuando la primera visita de cuatro es temprana. La regla de mínimos varía n. Una excepción de transferencia fija el origen y quedaría fuera del tramo físico demostrado. En particular, el recuento de patrones libres no permite tratar las elecciones de ese origen como aleatorias.
