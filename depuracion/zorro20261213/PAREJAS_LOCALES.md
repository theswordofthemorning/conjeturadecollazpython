# Gatas y Ratón · Visitas y pares en un origen fijo

14 de diciembre de 2026 · [Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Frecuencia](FRECUENCIA_CUATRO.md) · [Calendarios](ORDEN_CUATRO.md) · [Base](VARIACIONES.md)

**Contar las visitas y saber cuáles tienen otra cerca da más información que acotar las dos cantidades por separado.** Si falta la transferencia y no se produce la aproximación correspondiente, en cada tramo de la escala g=2250 menos de 171/271 de las visitas tienen antecesora cercana. En la escala g=2373 la fracción debe quedar estrictamente entre 16/201 y 47/120. Son condiciones necesarias para un fallo. No se conoce ningún origen que lo realice.

## Qué se cuenta

Para n entero positivo, T divide los pares por dos y toma (3x+1)/2 en los impares, continuando tras 1. Sean xⱼ=Tʲn, yⱼ=Tʲ(n+1). Los pesos pⱼ,qⱼ cuentan las entradas impares en [0,j). Se pide xⱼ≥n y 2 max(xⱼ,yⱼ)≤17n para 0≤j≤H, con x_H=y_H y p_H=q_H.

Sea i la primera fecha con T(u)=xᵢ para algún 0<u<n. Se supone que falta [F(1,i)](RETORNO_ESTRECHO.md#pregunta-en-un-origen-fijo), el certificado para los levantamientos del resto mínimo. Poner r=n mod 2ⁱ y tomar L mínimo con r≤1024·2ᴸ. Por [la transferencia](RETORNO_ESTRECHO.md#consecuencia-para-la-transferencia) y [la comparación local](FRECUENCIA_CUATRO.md#recuperar-un-sitio-lejos-del-origen) se tiene i>2^65536, n≥2ⁱ, L≥275985 y 512·2ᴸ<r. Para un entero 250≤g≤2374 fijar

    D=2^⌊gL/10000⌋,   α=10000/g−1.

La alternativa aritmética es que existan enteros a≥0 y 2^65536<q≤i con

    0 < q log 2 − a log 3 < 1/(2048·(q+1)^α).                            (1)

Los logaritmos son naturales. Si no hay tal par se sabe que i>D. En **cada** tramo I=[u,u+D)⊆[0,i) del mismo origen se definen

* V como el número de fechas j de I con Tᵃw=xⱼ para algún 0<w<n y 0≤a≤min(4,j). Cada fecha cuenta una vez.
* P como el número de esas visitas con otra en I en los once pasos anteriores. Se cuenta la visita de llegada, también en una racha de tres o más. La primera del tramo nunca suma en P.
* v=10000V/D y p=10000P/D como frecuencias por diez mil fechas. Cuando V>0 se escribe z=P/V.

La [ficha de orden](ORDEN_CUATRO.md) medía también P/(V−1) sobre las separaciones. Aquí el denominador es V. En particular, una visita aislada da z=0.

## Restricción para un solo tramo

Para cada fila (d,e,R) de la tabla de pesos de esta ficha se cumple, en ausencia de (1),

    d v + e p < R + 2 − g.                                                (2)

Una sola infracción basta para deducir (1) si falta F(1,i). El valor de D cambia con g. La tabla reúne ejemplos sin redondear los dos conteos.

| g | Consecuencia necesaria sin (1) | α |
|---:|---|---:|
| 1900 | v<1233/2 | 81/19 |
| 2221 | 3P<2V | 7779/2221 |
| 2250 | 95/2<v<418 y 271P<171V | 31/9 |
| 2321 | 2P<V | 7679/2321 |
| 2332 | P>0 y 281P<135V | 1917/583 |
| 2350 | 46P>V y 263P<117V | 153/47 |
| 2373 | 139<v<295, 16<p<94 y 16/201<z<47/120 | 7627/2373 |
| 2374 | 140<v<294, 17<p<93 y 17/203<z<93/239 | 3813/1187 |

En g=2250 las dos filas (−2,3) y (−1,2) dan 3p−2v<−29 y 2p−v<71. Multiplicar la primera por 71 y la segunda por 29 y sumar cancela las constantes. En g=2374 se tiene 17<p<93 y 2p+53<v<2p+169. Por tanto 17v<203p y 239p<93v. Sólo con las cotas de v y p por separado se habría obtenido 17/294<z<93/140.

En g=2373 las filas (0,−1), (0,1), (−1,2) y (1,−3) dan 16<p<94 y 2p+52<v<3p+153. Se deducen 16v<201p y 120p<47v. El [nuevo cálculo de los márgenes](MARGEN_CORTES.md) demuestra que, si falta el certificado, para g=2374 ya se obtiene (1) a toda longitud sin consultar las visitas. Se conserva esa fila para comparar la fuerza de las reglas por separado. Con esa cota, para g=2373 sólo hacía falta estudiar 276095≤L≤887579. El [enlace de los cortes](ENLACE_CORTES.md#qué-queda-para-las-visitas-y-los-pares) también cubre ese intervalo y aplica la prueba de pares a g=2372.

## Por qué bastan once pasos

No hay visitas de cuatro hasta 21 por [el reloj](RELOJ_CUATRO.md#pregunta-y-alcance). Desde entonces toda visita antes de i satisface 3n<2x y 16x<27n, con x el sitio de llegada, por [la caracterización puntual](VisitaIntermedia.lean). Si y=Tʲx también es visita, 1≤j≤11 y a es el peso de ese segmento, escribir A=3ᵃ y B=2ʲ. Se tiene

    Ax ≤ By ≤ A(x+B),    8A < 9B,    24Bn < 27An+16AB.

Si 8B>9A, se sigue 3n<16AB, imposible desde n≥2³² ya que AB≤6¹¹. Recorrer 0≤a≤j≤11 con j positivo, 8A<9B y 8B≤9A sólo deja (j,a)=(8,5) y (11,7). Esto sigue valiendo para visitas tardías bajo la hipótesis sobre n. No exige haber clasificado el calendario a todas las fechas.

Al añadir marcas a un conjunto sólo se pueden ganar llegadas con antecesora cercana. Si se parte el intervalo, el P completo es la suma de ambos P más cero o uno. La primera llegada de la derecha es la única que puede necesitar a la izquierda. Estas dos propiedades siguen siendo ciertas con marcas de un recuento relajado, incluso si sus huecos difieren de 8 y 11.

## Contar con dos pesos

Se parte de las [ventanas con comienzo en la franja](FRECUENCIA_CUATRO.md#sumas-ponderadas). En j=21+t con 1≤3ʷ/2ᵗ<769/768 se registra el bit del triple de la fase baja, la terna (1+pⱼ−qⱼ,c,xⱼ mod 81) y las l paridades izquierdas desde j. Aquí c=yⱼ−3xⱼ cuando qⱼ=pⱼ+1 y c=3^(pⱼ−qⱼ)yⱼ−xⱼ en otro caso. Se exige j+l<i. El peso del código es el máximo de 2^(dV+eP) en sus realizaciones, con ambos conteos en [j,j+l). La suma Z(l) corre por códigos distintos, sin ley de probabilidad sobre n.

Para calcular un mayorante C(l) se usan las 190 ternas y los dos exponentes de [la frecuencia](FRECUENCIA_CUATRO.md#cómo-acotar-la-suma). En cada capa se relaja la fase dentro de [A,B) de razón 769/768 con los mismos filtros. En el exponente bajo, tras los filtros, se marca si el resto es 20 o 47 módulo 81 y A<27/16. Es una visita posible. Se considera segura cuando además B≤(27/16)·999999/1000000. Sólo se admiten esos restos si B>(3/2)·999999/1000000. El exponente alto no admite visita.

Para cada coeficiente positivo se usa su conjunto de posibles y para cada negativo su conjunto de seguras. La monotonía permite elegir conjuntos distintos para V y P. Para el segundo se recuerda la distancia a la última marca de **su** conjunto, con 12 para toda distancia mayor que 11 o si falta. La fecha j+l sólo filtra. Los factores negativos se representan con un denominador común potencia de dos.

Sea E=max(e,0). Para c=24727 y 25781 se comprueba

    2^(1+E) C(c) ≤ 2^⌊Rc/10000⌋,     C(l) ≤ 2^(⌊Rl/10000⌋+A₀)   para 0≤l≤25781.

En l mayor se elige una realización de peso máximo y se parte en uno de esos dos retornos. Los dos códigos y el corte determinan el original. Al separar los tramos se puede perder un par y se paga a lo sumo 2ᴱ. De ahí

    Z(l) ≤ 2ᴱ ∑ Z(c) Z(l−c),       Z(l) ≤ 2^(⌊Rl/10000⌋+A₀).

La segunda desigualdad sigue por inducción, pues cada sumando con su factor cabe en la mitad de la cota. La recurrencia se aplica a realizaciones de códigos. El recuento relajado sólo se usa en las longitudes iniciales.

### Admitir todos los comienzos

Sea j≥21 cualquiera con j+L<i. Por [el retorno corto](PesoLocal.lean), existe t entre 0 y 1053 tal que j+t está en la franja. Elegir el primero. Guardar t, un prefijo de longitud t que termina en la franja y el código anterior de longitud L−t a partir de j+t. El prefijo conserva la terna inicial y sus t bits de paridad. El bit de fase en la unión se guarda en el segundo código.

Si dos comienzos de I dan los mismos datos, las fases en sus uniones tienen cociente entre 768/769 y 769/768. Al deshacer los mismos t bits se conserva ese cociente en los comienzos. Sus sitios en el representante coinciden módulo 81 y módulo 2ᴸ. La [comparación local](FRECUENCIA_CUATRO.md#recuperar-un-sitio-lejos-del-origen) da igualdad de los sitios y por tanto (1) si los comienzos son distintos. En ausencia de (1) cada conjunto de datos se usa como máximo una vez.

Para acotar el coste del prefijo se cuentan caminos **hacia atrás** desde las dos fases de la franja y las 190 ternas. Se permite incluso la terna final que el segundo tramo filtraría. Al retroceder k pasos desde la franja la fase baja está en

    [A,B) con A=(3¹⁴/2²¹)·2ᵏ·3ᵃ,   B=769A/768,

donde a es el menor entero, posiblemente negativo, con B>999999/1000000. La otra fase está en [3A,3B). Se aplican los filtros en las fechas del prefijo, desde la última hasta la primera. En sentido inverso contar llegadas con antecesora equivale a contar salidas con sucesora, porque cada separación de hasta once pasos tiene dos extremos. El programa conserva la misma distancia saturada. La suma inversa se acota por 2^(⌊Rt/10000⌋+B₀).

Para cada t se pueden multiplicar ambas cotas, pagando 2ᴱ por la unión y permitiendo incluso prefijos y sufijos incompatibles. Como 1054≤2¹¹, las ventanas físicas de todos los comienzos de I con j≥u+21 y j+L<u+D satisfacen

    ∑ 2^wⱼ ≤ 2^(⌊RL/10000⌋+K),   K=A₀+B₀+11+E,    wⱼ=dVⱼ+ePⱼ.             (3)

Aquí Vⱼ y Pⱼ se cuentan desde cero dentro de [j,j+L). La inyección utiliza las L paridades completas. Pedir sólo unicidad del sufijo más corto no bastaría.

### Tasas y márgenes

Cada R es el menor entero que pasa los dos cortes del recuento directo para esa fila. A₀ y B₀ son las menores constantes enteras que sirven en los respectivos cálculos finitos con esa R. Los dos márgenes son ⌊Rc/10000⌋−⌈log₂ C(c)⌉−E. Se requiere al menos uno en cada columna. La [evidencia](evidencia_parejas_locales.txt) conserva además las dos huellas de cada fila.

| d | e | R | A₀ | B₀ | K | 24727 | 25781 |
|---:|---:|---:|---:|---:|---:|---:|---:|
|-5|0|2082|16|16|43|3|3|
|-3|0|2112|16|16|43|1|1|
|-2|0|2153|16|15|42|2|2|
|-1|0|2232|15|15|41|1|1|
|1|0|2666|14|14|39|2|2|
|2|0|3131|13|13|37|3|3|
|3|0|3801|12|12|35|1|2|
|4|0|4638|11|12|34|2|2|
|6|0|6575|11|14|36|1|2|
|8|0|8648|12|16|39|1|3|
|0|-8|2330|15|15|41|3|2|
|0|-4|2332|15|15|41|1|1|
|0|-2|2342|15|15|41|3|2|
|0|-1|2355|15|15|41|2|2|
|0|1|2465|14|14|40|1|1|
|-4|5|2122|16|15|47|3|3|
|-3|4|2157|15|15|45|2|2|
|-2|3|2219|15|15|44|1|2|
|-1|2|2319|15|15|43|2|2|
|1|-8|2508|15|14|40|1|1|
|1|-4|2516|14|14|39|3|3|
|1|-3|2524|14|14|39|3|3|
|1|-2|2541|14|14|39|3|2|

Las filas con e=0 mantienen las tasas anteriores. Las desigualdades con ambos coeficientes distintos de cero se eligieron tras explorar pendientes. La proyección se refiere exactamente a estas filas. Otras ponderaciones podrían estrecharla.

## De la suma a la frecuencia

Poner M=D−L−21 y B=⌊RL/10000⌋+K−⌊gL/10000⌋. Hay M comienzos en (3). Para todo entero z se tiene z≤2ᶻ. Aplicarlo a wⱼ−B da

    ∑ wⱼ ≤ MB + D.

Sea X(k) la puntuación dV+eP de las primeras k fechas de I, contando los pares dentro del prefijo. Para 0≤j<M,

    X(21+j+L)−X(21+j) ≤ w_{u+21+j}+E.

En la suma de las diferencias se cancelan los términos centrales. Queda la suma de X(D−L+k)−X(21+k) para k=0,…,L−1. Cada término es al menos X(D)−9(L+21), pues una fecha aumenta X a lo sumo en |d|+|e|≤9. Así se obtiene

    L·(X(D)−9(L+21)) ≤ M·(B+E)+D.

Usar B+E≥−L y K+E≤52. Resulta

    L X(D) ≤ D·((R−g)L/10000+54) + 10L(L+21).

Para L≥275985 y g≥250, [la reserva](DensidadLocal.lean) da 10⁶L<2^(⌊3L/10000⌋−21). Al cuadrar basta para 100000L(L+21)<D. Como 54+1/10000<2L/10000, se deduce (2) con desigualdad estricta. En [Lean](RazonLocal.lean) se trabaja con exponentes desplazados por una constante s, por ejemplo s=10L, para que los pesos sean enteros.

## Tablas A/B/C/D de Fase 3

El [lote](parejas_locales_20261214.jsonl) guarda 151 puntos con 241880 votos. Los 144 cruces de las cinco series aparecen completos a continuación y en `fase3abcd` de [afirmaciones.db](../../afirmaciones.db). A y B cuentan la regla de partida en el corte inicial y en el nuevo. C y D cuentan la unión respectiva. La regla ampliada contiene a la primera en cada caso. Las dos columnas finales son N−C y N−D. La letra D de la tabla designa una cobertura, distinta de la longitud del tramo.

### Frecuencias con todos los comienzos

En `abc_solape_pocas` y `abc_solape_muchas` se retoman los 28152 votos de la ampliación de [frecuencia](FRECUENCIA_CUATRO.md#tablas-abcd-de-fase-3) de la base. Se fija un umbral entero x por voto y se mueve g desde 250. La pregunta es si v≤x, o respectivamente v≥x, basta para forzar (1) al faltar la transferencia. Se usa primero la familia de cotas de bloques del trabajo anterior y luego (2) sólo con e=0. Se conserva en ambos casos la regla de cero visitas para g≥2075. Cada paso de g compara la misma lista de umbrales y cambia a la vez D y α.

**Pocas visitas** con x de 0 a 150

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|150|359|151|0|0|0|0|151|151|
|150|500|151|0|0|0|0|151|151|
|150|767|151|0|0|0|0|151|151|
|150|1000|151|0|0|0|0|151|151|
|150|1293|151|0|0|0|0|151|151|
|150|1600|151|0|0|0|0|151|151|
|150|1800|151|0|0|0|0|151|151|
|150|1900|151|0|0|0|0|151|151|
|150|1904|151|0|0|0|0|151|151|
|150|2000|151|0|0|0|0|151|151|
|150|2074|151|0|0|0|0|151|151|
|150|2075|151|0|1|0|1|151|150|
|150|2100|151|0|3|0|4|151|147|
|150|2160|151|0|15|0|16|151|135|
|150|2200|151|0|29|0|29|151|122|
|150|2204|151|0|30|0|31|151|120|
|150|2238|151|0|41|0|42|151|109|
|150|2250|151|0|47|0|48|151|103|
|150|2300|151|0|72|0|73|151|78|
|150|2314|151|0|79|0|81|151|70|
|150|2350|151|0|115|0|117|151|34|
|150|2374|151|0|139|0|141|151|10|

**Muchas visitas** con x de 0 a 1072

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1072|359|1073|18|32|23|36|1050|1037|
|1072|500|1073|18|55|23|60|1050|1013|
|1072|767|1073|18|100|23|104|1050|969|
|1072|1000|1073|18|159|23|163|1050|910|
|1072|1293|1073|18|232|23|236|1050|837|
|1072|1600|1073|18|335|23|338|1050|735|
|1072|1800|1073|18|403|23|406|1050|667|
|1072|1900|1073|18|453|23|456|1050|617|
|1072|1904|1073|18|455|23|458|1050|615|
|1072|2000|1073|18|503|23|506|1050|567|
|1072|2074|1073|18|540|23|543|1050|530|
|1072|2075|1073|18|541|23|544|1050|529|
|1072|2100|1073|18|553|23|556|1050|517|
|1072|2160|1073|18|583|23|586|1050|487|
|1072|2200|1073|18|604|23|606|1050|467|
|1072|2204|1073|18|606|23|609|1050|464|
|1072|2238|1073|18|640|23|643|1050|430|
|1072|2250|1073|18|652|23|655|1050|418|
|1072|2300|1073|18|702|23|705|1050|368|
|1072|2314|1073|18|716|23|719|1050|354|
|1072|2350|1073|18|752|23|755|1050|318|
|1072|2374|1073|18|776|23|779|1050|294|

Así, para g=2250 se gana el máximo x=47 y los mínimos x=418,419,420. La mejora no necesita saber P.

### Qué añade contar los pares conjuntamente

Se pide, con V>0, si z≥t/1000 o z≤t/1000 obliga a (1), con un voto por entero t de 0 a 1000. En `abc_razon_alta` y `abc_razon_baja` se mueve g desde 2100. Primero se usan sólo las filas con d o e igual a cero, luego todas. Se trabaja sobre frecuencias reales con v>0 y 0≤p<v. Un voto pendiente indica que esas desigualdades aún admiten una respuesta. No supone que exista una órbita ni una pareja de conteos enteros para ese voto.

Para eliminar v escribir h=R+2−g. Una fila con h≤0 exige d+ez<0. Si además hay otra de coeficientes x,y con c>0 en su lado derecho, se exige

    (ce−hy) z < hx−cd.

En efecto se necesita v>h/(d+ez) cuando h<0 y v<c/(x+yz) cuando x+yz>0. La condición anterior compara los dos límites y es automática si x+yz≤0. Para h=0 basta la primera condición. Se obtienen todas las restricciones porque sólo hay finitas filas. La segunda implementación corta directamente por cada pendiente t/1000 y comprueba la factibilidad con aritmética racional. La pendiente 1/4 siempre es interior en las escalas medidas. Por convexidad se pueden decidir ambos sentidos de la pregunta.

**Proporción alta**

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1000|2120|1001|1|1|1|89|1000|912|
|1000|2121|1001|1|1|1|119|1000|882|
|1000|2122|1001|1|1|1|148|1000|853|
|1000|2123|1001|1|1|1|175|1000|826|
|1000|2124|1001|1|1|1|201|1000|800|
|1000|2159|1001|1|1|1|251|1000|750|
|1000|2160|1001|1|1|1|252|1000|749|
|1000|2200|1001|1|1|1|300|1000|701|
|1000|2220|1001|1|1|1|332|1000|669|
|1000|2221|1001|1|1|1|334|1000|667|
|1000|2250|1001|1|1|1|370|1000|631|
|1000|2300|1001|1|1|1|453|1000|548|
|1000|2320|1001|1|1|1|498|1000|503|
|1000|2321|1001|1|1|1|501|1000|500|
|1000|2331|1001|1|1|1|518|1000|483|
|1000|2332|1001|1|1|1|520|1000|481|
|1000|2333|1001|1|1|1|522|1000|479|
|1000|2344|1001|1|1|1|543|1000|458|
|1000|2350|1001|1|1|1|556|1000|445|
|1000|2360|1001|1|151|1|578|1000|423|
|1000|2370|1001|1|287|1|601|1000|400|
|1000|2373|1001|1|324|1|609|1000|392|
|1000|2374|1001|1|336|1|611|1000|390|

**Proporción baja**

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1000|2120|1001|0|0|0|0|1001|1001|
|1000|2121|1001|0|0|0|0|1001|1001|
|1000|2122|1001|0|0|0|0|1001|1001|
|1000|2123|1001|0|0|0|0|1001|1001|
|1000|2124|1001|0|0|0|0|1001|1001|
|1000|2159|1001|0|0|0|0|1001|1001|
|1000|2160|1001|0|0|0|0|1001|1001|
|1000|2200|1001|0|0|0|0|1001|1001|
|1000|2220|1001|0|0|0|0|1001|1001|
|1000|2221|1001|0|0|0|0|1001|1001|
|1000|2250|1001|0|0|0|0|1001|1001|
|1000|2300|1001|0|0|0|0|1001|1001|
|1000|2320|1001|0|0|0|0|1001|1001|
|1000|2321|1001|0|0|0|0|1001|1001|
|1000|2331|1001|0|0|0|0|1001|1001|
|1000|2332|1001|0|1|0|1|1001|1000|
|1000|2333|1001|0|1|0|1|1001|1000|
|1000|2344|1001|0|8|0|14|1001|987|
|1000|2350|1001|0|13|0|22|1001|979|
|1000|2360|1001|0|26|0|43|1001|958|
|1000|2370|1001|0|44|0|67|1001|934|
|1000|2373|1001|0|55|0|80|1001|921|
|1000|2374|1001|0|58|0|84|1001|917|

En g=2250 sólo t=1000 se resuelve por separado en la serie alta. Con las dos filas mixtas citadas se cubre desde t=631 hasta 1000. En g=2332 entra t=0 en la serie baja porque −8p<0. En g=2374 se resuelven 611 umbrales altos y 84 bajos. El primero de los altos es 390 y el último de los bajos es 83. Al comparar únicamente las cotas de frecuencias en g=2373, las altas pasan de 324 a 609 y las bajas de 55 a 80.

Para g=2373 la serie alta descarta t=392 y deja pendiente 391. La baja descarta 79 y deja 80. Un ejemplo en el plano de las frecuencias es v=160, p=80. Pasa todas las cotas por separado y viola 2p+52<v. Es un testigo de la diferencia entre sistemas de desigualdades. No se propone como frecuencia realizada por un origen.

Una consulta para seguir los votos en [la vista](VARIACIONES.md#tabla-abcd)

```sql
SELECT serie, inicial, plazo AS g, total, A, B, C, D, quedan_final
FROM fase3abcd
WHERE serie IN ('abc_razon_alta','abc_razon_baja')
  AND plazo IN (2250,2321,2332,2373,2374)
ORDER BY serie, plazo;
```

### La mitad de las visitas en calendarios finitos

En `abc_razon_mascaras` se separa el efecto de leer el orden. Se toma de `abc_patrones_cuatro` en plazo 57 un voto por máscara interior, extremos 85 y b obligatorios. Se permite variar n, i y H. Aquí se pregunta directamente si P/V≥t/1000, empezando en t=0. Estos calendarios cortos no están sometidos a (2).

Con m candidatas y V elegidas hay V−P rachas de unos. Caben como máximo min(V,m−V+1) rachas y se alcanza esa cantidad distribuyendo los ceros en los huecos entre unos, con extremos ocupados. Por tanto el mínimo P a V fijo es max(0,2V−m−1). La primera regla responde sólo si ese mínimo basta. La ampliada usa el orden de las visitas. Dos candidatas consecutivas distan 8 u 11 y dos saltos suman al menos 16, así que basta contar unos adyacentes.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|134|1|16|16|11|16|13|0|3|
|134|83|16|16|11|16|13|0|3|
|134|84|16|16|11|16|13|0|3|
|134|333|16|16|5|16|10|0|6|
|134|334|16|16|5|16|8|0|8|
|134|389|16|16|5|16|8|0|8|
|134|390|16|16|5|16|8|0|8|
|134|499|16|16|5|16|8|0|8|
|134|500|16|16|5|16|8|0|8|
|134|501|16|16|5|16|5|0|11|
|134|630|16|16|1|16|1|0|15|
|134|631|16|16|1|16|1|0|15|
|134|632|16|16|1|16|1|0|15|
|134|666|16|16|1|16|1|0|15|
|134|667|16|16|1|16|1|0|15|
|134|750|16|16|1|16|1|0|15|
|134|900|16|16|0|16|0|0|16|
|134|934|16|16|0|16|0|0|16|
|180|1|512|512|256|512|478|0|34|
|180|83|512|512|256|512|478|0|34|
|180|84|512|512|256|512|478|0|34|
|180|333|512|512|130|512|385|0|127|
|180|334|512|512|130|512|323|0|189|
|180|389|512|512|130|512|323|0|189|
|180|390|512|512|130|512|323|0|189|
|180|499|512|512|130|512|233|0|279|
|180|500|512|512|130|512|233|0|279|
|180|501|512|512|46|512|155|0|357|
|180|630|512|512|46|512|64|0|448|
|180|631|512|512|46|512|64|0|448|
|180|632|512|512|46|512|64|0|448|
|180|666|512|512|46|512|64|0|448|
|180|667|512|512|10|512|31|0|481|
|180|750|512|512|10|512|25|0|487|
|180|900|512|512|1|512|1|0|511|
|180|934|512|512|0|512|0|0|512|
|218|1|8192|8192|4096|8192|7959|0|233|
|218|83|8192|8192|4096|8192|7959|0|233|
|218|84|8192|8192|4096|8192|7959|0|233|
|218|333|8192|8192|2380|8192|6385|0|1807|
|218|334|8192|8192|2380|8192|5823|0|2369|
|218|389|8192|8192|2380|8192|5123|0|3069|
|218|390|8192|8192|2380|8192|5123|0|3069|
|218|499|8192|8192|1093|8192|3823|0|4369|
|218|500|8192|8192|1093|8192|3823|0|4369|
|218|501|8192|8192|1093|8192|2711|0|5481|
|218|630|8192|8192|378|8192|1202|0|6990|
|218|631|8192|8192|378|8192|1202|0|6990|
|218|632|8192|8192|378|8192|1202|0|6990|
|218|666|8192|8192|378|8192|842|0|7350|
|218|667|8192|8192|92|8192|532|0|7660|
|218|750|8192|8192|92|8192|247|0|7945|
|218|900|8192|8192|1|8192|1|0|8191|
|218|934|8192|8192|0|8192|0|0|8192|

**Por qué cambian 1112 respuestas sin que cambie B.** Para m=15, pasar de 500 a 501 retira exactamente los casos de igualdad P/V=1/2. Si la razón es mayor, excede 1/2 en al menos 1/(2V)≥1/30. La misma observación vale para la razón mínima. El mínimo sería exactamente la mitad si 3V=2(m+1)=32, imposible. Por eso la regla de partida sigue en 1093. En cambio la respuesta por orden pasa de 3823 a 2711.

En `fase3clases` con índice 218, la máscara 4097 elige las fechas 85, 96, 207 y 218. Tiene dos pares y responde a 500 pero deja de responder a 501. La máscara 2050 elige 85, 104, 199 y 218. Con el mismo V no tiene pares y queda fuera en ambos cortes.

Para tener P/V=1/2 se necesita V=2u y u rachas. En los calendarios medidos u≥2. Repartir 2u unos en u rachas no vacías y los m−2u ceros en u−1 huecos no vacíos da

    binom(2u−1,u−1) · binom(m−2u−1,u−2),    2≤u≤⌊(m+1)/3⌋.

Con m=15 salen 3, 80, 525 y 504 para u=2,3,4,5. En m=6 y m=11 salen 3 y 78 en total. En m=11 también cambia la regla basada en V, que pierde los 84 patrones con V=8. Las reglas siguen anidadas. En b=180 su diferencia pasa de 103 a 109 aunque ambas coberturas bajan.

## Verificación y límite

* El [control](control_parejas_locales.py) propaga por arcos, guarda la distancia desde la marca y elimina v entre desigualdades. El [contraste](verificar_parejas_locales.py) usa predecesores obtenidos de sitios enteros, fecha de última marca, cortes racionales y mínimos por enumeración en las máscaras. Se comparan 46 huellas para 617228 enteros. En cada longitud se concatenan cuatro bytes del exponente del denominador, cuatro de la longitud en bits del numerador y sus bytes mínimos, todos de mayor a menor peso.
* [ParejasLocales](ParejasLocales.lean) verifica los huecos, el efecto de partir y el recuento de la mitad. [SolapeLocal](SolapeLocal.lean) verifica la suma de las diferencias y la cota para pesos escalados. [RazonLocal](RazonLocal.lean) prueba el paso de esas hipótesis a (2) y las razones para g=2250 y 2374. [MargenCortes](MargenCortes.lean) verifica la de g=2373. Lean 4.32.2 con `#print axioms` sin `sorryAx`. La codificación de los prefijos, la justificación de los filtros, la inyección y la proyección general siguen como prueba escrita con los recuentos finitos verificados por dos programas.
* Sigue abierta la transferencia sin límite de fecha. Queda medir cuánto baja el coste al aprovechar la anchura real de la franja para acortar la palabra de paridades necesaria para identificar un sitio.

Desde esta carpeta se repiten el control y el contraste con la base mediante

```sh
python3 -B control_parejas_locales.py --procesos 4
python3 -B verificar_parejas_locales.py --procesos 4
```

El segundo admite `--lote` antes de regenerar la base y `--solo-votos` para repetir únicamente el contraste por clase.
