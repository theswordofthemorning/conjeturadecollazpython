# Gatas y Ratón · Fijar las dos primeras fechas

14 de diciembre de 2026 · [Método de Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Calendario de uno](CALENDARIO_UNO.md) · [Reloj de cuatro](RELOJ_CUATRO.md) · [SQLite](VARIACIONES.md)

**Desde i=123, toda primera visita posible de uno se realiza a plazo mínimo con cuatro en h=85.** También puede elegirse un origen en que cuatro llegue entre 38 y 354 pasos antes. El extremo de 354 es necesario por primera vez en i=4823. Al fijar además h, las únicas distancias que impiden realizar dos fechas de fases compatibles son 2 y 5.

## Qué se fija

T divide por dos en pares positivos y toma (3x+1)/2 en impares, continuando tras 1. Sean xⱼ=Tʲn, yⱼ=Tʲ(n+1), pⱼ y qⱼ los pesos respectivos de entradas impares en [0,j). Se exige xⱼ≥n y 2 max(xⱼ,yⱼ)≤17n para 0≤j≤H, con x_H=y_H y p_H=q_H. La primera fecha τ_J es el menor k≤H en que hay 0<u<n con Tʲu=xₖ para algún j≤min(k,J).

Se fijan h=τ₄ e i=τ₁ y se minimiza d=H−i variando n. Cada realización exige las dos primeras fechas **en el mismo origen**. Los mínimos para pares distintos pueden corresponder a orígenes distintos. La ley vale en las poblaciones del [reloj de cuatro](RELOJ_CUATRO.md#por-qué-se-pueden-usar-las-pendientes).

* Para **todos los n positivos** si i≤1617915882, sin hipótesis externa.
* Sin tope en i si se pide existencia con n arbitrariamente grande a fechas y presupuesto fijos. Las construcciones dan una clase entera de levantamientos suficientemente altos.
* Para n≥2ⁱ sin tope en i, bajo la [premisa de Rhin](CALENDARIO_UNO.md#la-premisa-de-rhin-y-su-alcance). Para i mayor que el primer tope sigue abierta la necesidad en toda la población, incluidos los n pequeños.

## Ley del par

Sea W(k)=3ᵖ/2ᵏ con el mínimo p entero que da W(k)>1. Para h=i se aplica la [tabla del empate](RELOJ_CUATRO.md#calendario-completo-de-cuatro). Para h<i, sea g=i−h. Se requieren ambas fases

    A < s=W(h) < B,    A=3/2,    B=12393/8192,
    1 < S=W(i) < 3/2.

Con esas fases hay realización si y sólo si **g≥8**. En g=1,…,7 sólo 2 y 5 admiten las fases. Sea D(S) el primer plazo de las [once ventanas](CALENDARIO_UNO.md#las-once-ventanas), es decir, el primer d de la lista para el que 1<S·3ᵃ/2^(d−4)<17/16. Escribimos D aunque la fecha sea anterior al umbral del resultado previo. El mínimo del par es D salvo en la tabla.

| g | D | Mínimo de H−i | Aumento |
|---:|---:|---:|---:|
| 8 | 33 | 52 | 19 |
| 10 | 31 | 50 | 19 |
| 13 | 28 | 47 | 19 |
| 16 | 25 | 44 | 19 |
| 18 | 4 | 23 | 19 |
| 24 | 36 | 55 si S<c, 63 si S>c | 19 o 27 |
| 37 | 4 | 23 | 19 |

Aquí c=17·2⁴⁷/3³². La igualdad es imposible por el factor 17. En g=24 los pares (253,277) y (337,361) caen a lados opuestos. Dan H=332 y 424. Si se fija h=85 en vez de esas h, los mismos i dan H=313 y 397.

### Si sólo se fija uno

Desde i=123 se tiene i−85≥38. Así, siempre que 1<S<3/2 se realiza D con h=85. Es también el mínimo al liberar h. El descarte de [las once ventanas](control_calendario_uno.py) usa sólo i−16≥21, la banda de pendientes en las fechas usadas y el paso por la marca de uno antes o en H−4. Cubre también el caso h=i. El umbral 123 es exacto porque i=122 permite el plazo 23 y exige más que D=4.

Antes de 123 basta comparar la tabla de empate y, desde 86, la posibilidad h=85, primera fecha estricta y única anterior a 123. Se obtienen todos los pares (i,mínimo libre) con i<123.

    (28,52) (33,74) (47,60) (52,74) (66,41) (68,77) (71,74) (74,71)
    (84,61) (87,77) (90,74) (93,52) (95,50) (98,47) (101,44) (103,23)
    (106,39) (109,55) (112,33) (114,31) (117,28) (120,25) (122,23)

Desde **83** ya basta la fase de uno para la existencia. En 82 la fase es admisible pero no se puede llegar. Las primeras once fechas de la lista exigen empate. Desde 93 sirve siempre h=85 a plazo óptimo. El peor mínimo libre es **77**, en 68 y 87. Esto no limita el plazo de un origen particular.

## Descarte y construcción

El [control exacto](control_fechas_juntas.py) usa intervalos abiertos de fracciones. Se conserva z=1+pⱼ−qⱼ, cⱼ=yⱼ−3xⱼ si z=0 o cⱼ=3^(z−1)yⱼ−xⱼ si z≥1, y t=xⱼ mod 81. Por [la ventana física](VentanaFisica.lean) con la fecha i, hasta min(H,i+150) y desde 3 la pendiente Wⱼ=3^(pⱼ)/2ʲ supera 1. Es mayor que 3/2 si t≡2 módulo tres y aún falta uno. Es menor que 17/2, o 17/6 con z=0. Al llegar uno se tiene t≡2 módulo tres y Wᵢ<3/2. En h se llega necesariamente a la marca (0,11,47) con A<Wₕ<B. Por unicidad de la potencia en cada intervalo, Wₕ=s y Wᵢ=S. Para las otras poblaciones se usa la justificación de pendientes enlazada arriba.

### De 1 a 380 pasos

1. Para cada g se intersecta (1,3/2) con (A,B)·3ᵃ/2ᵍ, 0≤a≤g. A lo sumo un a da intervalo no vacío. Hay 142 distancias con fase.
2. Desde la marca de cuatro se avanza con ambos bits posibles. Se recorta en cada paso por las cotas anteriores. Antes de i se permiten sólo las 190 ternas previas a la [marca de uno](UnaMarca.lean). En i se permite además esa marca (0,2,59) y se exige llegada por entrada par, pues una impar daría 2xᵢ=3xᵢ₋₁+1>3n. Se guardan intervalos y palabras. En cada estado se pueden eliminar palabras si las demás ya cubren su intervalo. Sólo se unen abiertos que se solapan.
3. Para el descarte se aplica el [retroceso del reloj](control_reloj_cuatro.py) olvidando t desde i. Se parte de (0,2) con 1<W<532/500. Por cada presupuesto de 4 a 63 se admite alcanzar esa marca en a lo sumo d−4 pasos. Para excluir todo presupuesto en g=2,5 se usa también la capa libre de 150 retrocesos. Esta permite alcanzar la marca en esos 150 pasos o permanecer hasta el final en cualquier par previo admisible.
4. Para ocupar los intervalos se construyen cierres con cola 1101 desde (0,2) y 1<W<17/16. En i se unen las palabras por el mismo par y por intersección de pendientes. Se recorre cada palabra completa desde h, comprobando las restricciones a la escala de entrada, la primera visita de uno en i y el final z=1,cⱼ=0 con cⱼ positivo antes. Una igualdad previa con pesos distintos conservaría su diferencia de pesos hasta H. La entrada desde el origen se toma de la [construcción de cuatro](RELOJ_CUATRO.md#el-adelanto-estricto).
5. Para las 142 distancias y cada d se comprueba igualdad de tres uniones de intervalos. Son la permitida por descarte, la construida y la predicha. Se conservan 983 rutas para 140 distancias. En g=24, a d=63 se comprueba la cobertura de todo el intervalo, incluso del corte formal c.

### Desde 381 pasos

La palabra **101110101101101010** de 18 pasos y peso 11 lleva toda la banda (A,B) desde la marca de cuatro a (0,7,28) sin visita de uno. Se comprueba prefijo a prefijo. Sólo hará falta el resto módulo tres, igual a 1. La pendiente de salida W₀=s·3¹¹/2¹⁸ está en el intervalo (βR/α,R), donde R=17/16, α=3¹²/2¹⁹ y β=3¹⁷/2²⁷.

Se elige una de las [74 rutas](rutas_minimas.txt) que realiza D(S). La palabra P hasta la visita tiene longitud a lo sumo 363 y peso e. Para llegar a su entrada quedan v=g−18−|P|≥0 pasos de peso a=pᵢ−pₕ−11−e. La pendiente requerida W′=W₀·3ᵃ/2ᵛ está en el mismo intervalo por la verificación de la ruta. El entero k=8a−5v cumple

    3ᵏ=(W′/W₀)⁸·(256/243)ᵛ > (243/256)⁸ > 1/3.

Por tanto k≥0. Se toman k bloques de la [rotación](ROTACION_VISITA.md#una-construcción-para-los-dos-extremos). Desde pendiente W se toma la subida si αW<R y la bajada en otro caso. Sus controles de prefijos para uno dependen sólo del resto módulo tres, que regresa a 1. Cada bloque aporta una unidad a 8a−5v. La pendiente producida y W′ difieren por una potencia entera de 256/243, porque 8Δa=5Δv. Ambas están en [βR/α,R), cuya razón es precisamente 256/243. Coinciden, y por factorización coinciden el peso y la longitud. Esto prueba la realización para todo g≥381.

Cada palabra completa fija una clase módulo 2ᴴ. Los márgenes estrictos dan el marco y las visitas para todos los levantamientos suficientemente altos. Aparte de la prueba por intervalos, se verificaron [146 órbitas](evidencia_fechas_juntas.txt) con n igual al representante de la palabra más 2ᴴ, mediante iteración entera de ambos lados y árbol de preimágenes. Incluyen las 140 distancias cortas, ambos costes en g=24 y casos largos.

## El adelanto más cercano a plazo mínimo

Para volver de (A,B) al mismo intervalo, el factor 3ᵃ/2ᵍ debe estar en (A/B,B/A). Hasta 317, el barrido entero sólo permite los pasos 84,168,233,252,317, con factores u,u²,v,u³,uv para u=3⁵³/2⁸⁴>1 y v=3¹⁴⁷/2²³³<1. Los pasos 168 y 252 ya implican retorno en 84. Como A<B/u<A/v<B, la primera vuelta tarda

* 84 si s<B/u,
* 233 si s>A/v,
* 317 en la zona intermedia, pues A<Bv<Au<B.

Las igualdades con B/u y A/v son imposibles por factorización. Desde 85 los tres retornos ocurren, por ejemplo de 85 a 169, de 337 a 570 y de 4469 a 4786. Para i≥123 basta tomar la última h≤i−38. Siempre existe y la siguiente está a lo sumo a 317, luego 38≤i−h≤354. [RetornoCuatro.lean](RetornoCuatro.lean) prueba el recubrimiento por inducción y comprueba el borde con potencias enteras.

En i=4823, p=3043, se tiene S<17/16 y D=4. El último h estricto anterior es 4786. Como i−h=37 exigiría 23 pasos, a plazo 4 hay que volver a 4469. [Desfase354.lean](Desfase354.lean) prueba directamente que para H=4827 toda primera fecha de cuatro es ≤4469. Si hubiera empate, la marca obligada (0,2,59) caería en i y no podría tener una firma simultánea. Para 4469<h<4823 la criba sólo deja 4786. Entonces H=h+41 obligaría a la visita de uno en 4804. La órbita de (4469,4823) alcanza la cota. Hasta 8192 el salto final de 353 a 354 incorpora precisamente 4823, 5877, 6931 y 7985.

Al [elegir las visitas intermedias](INTERMEDIAS.md) se puede fijar todo el conjunto de fechas de cuatro anterior a la primera de uno. La última de cuatro se prescribe y la de uno se deja libre. Al [fijar también i](PATRON_UNO.md) se necesitan hasta 69 pasos después de i. Desde 123, con h=85 basta dejar libres como máximo las seis últimas decisiones para alcanzar D.

## Aplicación a la transferencia

Con [los nuevos cupos](RETORNO_ESTRECHO.md#cuánto-se-tendrían-que-acercar-las-potencias), h^800≥i^441 ya da el exponente 17/4. Se conserva la deducción con los anteriores para comparar los dos alcances.

Aquí se sigue **un origen fijo**. Supóngase que la primera visita de uno en i no se transfiere al representante r=n mod 2ⁱ y sea h la primera de cuatro en ese origen. Se reutilizan las [dos vías del cupo](CUPO_RESTO.md#dos-maneras-de-obtener-la-misma-desigualdad). Se sabe i>2⁴⁰⁹⁶ y L≥512 para la menor L con r≤1024·2ᴸ. Si h²⁵≥i²¹, existen q>2⁴⁰⁹⁶ y a≥0 que satisfacen

    0 < q log 2 − a log 3 < 1 / (2048·(q+1)^(17/4)).

En efecto, antes de h sirven las 102 ternas usadas para el empate. En [Simultanea.sinCuatro](Simultanea.lean) basta que aún falte cuatro en la fecha examinada. Con las ventanas de longitud L y el mismo producto de cupos N que en [el caso de empate](CUPO_RESTO.md#ventanas-desde-512), se tiene (N+L+22)²⁵≤2⁴ᴸ.

* Si h>N+L+21, las primeras N+1 ventanas caben antes de h. La repetición da la comparación de potencias del cupo con q+1≤N+L+22.
* Si h≤N+L+21 se usa q=i−1. Entonces (q+1)²¹=i²¹≤h²⁵≤2⁴ᴸ.

En ambas vías (q+1)²¹≤2⁴ᴸ y r>512·2ᴸ. [BrechaTardia.lean](BrechaTardia.lean) prueba la reducción entera con la codificación y el tamaño del cupo como hipótesis. La [separación hasta 2⁴⁰⁹⁶](CUPO_RESTO.md#la-separación-por-fracciones-vecinas) excluye q hasta ese límite, pues (q+1)²≤2^(8L/21). Para λ=q log 2−a log 3 y G=⌈1/λ⌉ la desigualdad 9r≤2(q+1)(G+1) da 2+1/λ>2304(q+1)^(17/4). Se obtiene el resultado indicado.

**Consecuencia condicional.** Si se acepta el [teorema 1.2 de Sadeghi, Ma y Pasumarthi](https://hexagonmath.org/pdf/2612.01142v1#page=2), cualquier fallo requiere h<i^(21/25). Con K=a≥2 y L=q−a≥1 en su notación dan λ>exp(−4,235·(0,46057+log a))>1/(32 q^4,235), incompatible con 17/4=4,25. Los casos a≤1 quedan fuera por el tamaño de λ. Sólo se ha contrastado el enunciado externo. El caso de h pequeño sigue abierto. La existencia de otro origen con h≥i−354 no da información sobre la transferencia para el origen fijado. La elección h=85 muestra que las fases solas permiten adelantos muy tempranos.

## Tablas A/B/C/D de Fase 3

En cada índice se conserva la población al cambiar el corte. A y B cuentan la fórmula en el corte inicial y el indicado. C y D cuentan la unión de fórmula y copa en esos mismos cortes. Las dos últimas columnas cuentan N−C y N−D. Las tablas seleccionan filas de los [128 puntos completos](fechas_juntas_20261214.jsonl). En estas tablas la columna D es la cobertura ampliada, distinta del plazo D(S).

### Coste de fijar ambas fechas

En `abc_coste_pareja`, un voto por par h<i≤b con ambas fases, guardado como h(b+1)+i. El corte inicial es cero pasos adicionales sobre D(S). La fórmula admite los pares que cumplen D(S) y la copa añade los que requieren un suplemento de hasta el corte.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|164|19|29|20|20|20|27|9|2|
|164|27|29|20|20|20|27|9|2|
|512|19|442|406|406|406|433|36|9|
|512|27|442|406|406|406|434|36|8|
|1100|19|1920|1839|1839|1839|1900|81|20|
|1100|27|1920|1839|1839|1839|1902|81|18|
|4096|18|26535|26220|26220|26220|26220|315|315|
|4096|19|26535|26220|26220|26220|26457|315|78|
|4096|26|26535|26220|26220|26220|26457|315|78|
|4096|27|26535|26220|26220|26220|26465|315|70|

En b=4096 el aumento de 18 a 19 recupera 237 pares y el de 26 a 27 otros 8. Quedan 70, dos distancias prohibidas por cada una de las 35 fechas estrictas. Se distinguen así los casos que requieren espera y aquellos en que ningún plazo sirve.

### Distancia sin pagar más

En `abc_cercania_cuatro` se vota por fecha i de uno entre 123 y b. Se busca un h<i con coste D(S), a distancia a lo sumo el corte. Se empieza en 37. La fórmula prueba la última h de fase estricta. Si falla por la distancia 2, 5 o uno de los siete sobrecostes, la copa prueba la h precedente. Basta una vuelta más porque los retornos miden al menos 84.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|512|167|143|15|114|15|141|128|2|
|512|173|143|15|116|15|143|128|0|
|1100|269|360|40|288|40|358|320|2|
|1100|270|360|40|288|40|360|320|0|
|4096|233|1466|170|1160|170|1403|1296|63|
|4096|269|1466|170|1160|170|1459|1296|7|
|4096|270|1466|170|1160|170|1466|1296|0|
|8192|38|2978|325|325|325|325|2653|2653|
|8192|84|2978|325|1444|325|1444|2653|1534|
|8192|173|2978|325|1939|325|2389|2653|589|
|8192|233|2978|325|2269|325|2719|2653|259|
|8192|270|2978|325|2325|325|2874|2653|104|
|8192|316|2978|325|2393|325|2942|2653|36|
|8192|317|2978|325|2393|325|2942|2653|36|
|8192|353|2978|325|2393|325|2974|2653|4|
|8192|354|2978|325|2393|325|2978|2653|0|

A 8192 la fórmula sola deja 585 fechas incluso con corte 354. La vuelta anterior cubre todas. El máximo observado hasta 4096 habría subestimado la distancia universal en 84.

### Plazo para uno sin fijar cuatro

En `abc_reloj_pareja` se vota por fecha realizable de uno hasta b. El corte es el presupuesto para H−i, empezando en 4. La fórmula fija h=85 y la copa permite h=i. Se conservan los solapamientos. Esas dos elecciones ya alcanzan el mínimo libre para toda fecha posible.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|122|23|23|0|2|0|2|23|21|
|122|47|23|0|9|0|10|23|13|
|122|52|23|0|11|0|13|23|10|
|122|55|23|0|12|0|14|23|9|
|122|61|23|0|12|0|16|23|7|
|122|74|23|0|12|0|21|23|2|
|122|76|23|0|12|0|21|23|2|
|122|77|23|0|12|0|23|23|0|
|512|47|166|21|152|21|153|145|13|
|512|77|166|21|155|21|166|145|0|
|1100|47|383|54|369|54|370|329|13|
|1100|77|383|54|372|54|383|329|0|
|4096|46|1489|222|1459|222|1460|1267|29|
|4096|47|1489|222|1475|222|1476|1267|13|
|4096|55|1489|222|1478|222|1480|1267|9|
|4096|74|1489|222|1478|222|1487|1267|2|
|4096|77|1489|222|1478|222|1489|1267|0|

A 4096 la fórmula sola se estabiliza en 1478 de 1489. Las once faltantes son las fechas anteriores a 93. Con plazo 74 sólo quedan 68 y 87. En la base anterior los 33 pares distintos con ambas visitas de `fase3ramas` alcanzan el mínimo del par en alguna de sus filas. En `fase3arbol` lo alcanzan 72 de 105. En los 33 restantes el menor plazo registrado es mayor. Los ceros de los nodos no se interpretan como visitas.

## Reproducción y límites

Desde esta carpeta, con la base generada, ejecutar `python3 -B control_fechas_juntas.py --salida fechas_juntas_20261214.jsonl`. Lee las dos tablas históricas de [afirmaciones.db](../../afirmaciones.db) en modo de sólo lectura. El [registro de series](series.json) incorpora el lote a `fase3variaciones` y `fase3abcd` al regenerar la base.

Se usó Lean 4.32.2 y se revisó `#print axioms` sin `sorryAx`. La formalización cubre el retorno suficiente, el descarte físico del borde, las ternas previas y la reducción entera del cupo. El cálculo de intervalos, la construcción de rutas, la enumeración de primeras fechas y la separación logarítmica quedan fuera de esos lemas. La ley conjunta combina esos cálculos exactos con la prueba escrita. Los conteos A/B/C/D y las órbitas son verificaciones finitas.
