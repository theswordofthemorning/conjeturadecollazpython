# Gatas y Ratón · Una fase para toda la palabra

14 de diciembre de 2026 · [Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Itinerarios](ITINERARIOS.md) · [Base](VARIACIONES.md)

**La prueba de g=2372 pasa de 98686 a 29609 preguntas abiertas.** Exigir una misma fase en el tramo final deja 84571. La mayor ganancia llega al exigirla desde el principio de la palabra. El examen incluye las 476131 longitudes anteriores, con un voto por longitud. Las preguntas abiertas son casos donde la prueba no decide.

## Condición necesaria para un fallo

Para n entero positivo, T divide los pares por dos y envía los impares a (3x+1)/2. Se continúa tras 1. Poner xⱼ=Tʲn, yⱼ=Tʲ(n+1) y contar pⱼ,qⱼ entradas impares respectivas en [0,j). Suponer xⱼ≥n y 2 max(xⱼ,yⱼ)≤17n en 0≤j≤H, con x_H=y_H y p_H=q_H.

La primera visita de J es la primera fecha j con Tᵃu=xⱼ para algún entero 0<u<n y 0≤a≤min(j,J). Sean i la de uno y h la de cuatro. Tomar r=n mod 2ⁱ y L mínimo no negativo con r≤1024·2ᴸ.

Si falla [F(1,i)](RETORNO_ESTRECHO.md#pregunta-en-un-origen-fijo) entonces

    L ≥ 276285,    r > 2^276294.

Si además h≥i^β con 0≤β≤1, existen enteros a≥0 y 2^65536<q≤i que satisfacen

    0 < q log 2 − a log 3 < 1/(2048·(q+1)^α),
    α = max(381393/118607, 500000β/52411−1).                                   (1)

Los logaritmos son naturales. Basta β=0 para la primera rama. Si falta la aproximación en ese mismo dominio con exponente 1907/593, se requiere

    276285 ≤ L ≤ 315966,    h < i^(52411/118600).

Dentro de esas 39682 longitudes quedan 29609 preguntas y se excluyen 10073. Se mantienen los [límites sobre visitas](VENTANAS_INTERIORES.md#longitudes-abiertas-en-g2372). En cada tramo de 2^⌊2372L/10000⌋ fechas anterior a i se exige 15/199<P/V<95/241. Aquí V cuenta visitas puntuales de cuatro y P las visitas con otra en las once fechas anteriores del mismo tramo. Se desconoce si existe un fallo.

## Una sola fase de entrada

Usar las [ventanas interiores](VENTANAS_INTERIORES.md#reservar-las-fechas-exteriores) de l=L−8 paridades, con 64 pasos disponibles a cada lado, dentro de [21,i). En el comienzo j=21+u elegido por el [retorno estrecho](RETORNO_ESTRECHO.md#contar-las-ventanas), la fase y=3ʷ/2ᵘ está en [1,M), con M=22001/22000. Para [recuperar el sitio](ENLACE_CORTES.md#por-qué-se-ahorran-ocho-cifras) se usan los comienzos del muestreo con saltos de 24727 y 25781, que satisfacen la cota más estrecha y<1+1/22160. La franja hasta M sólo amplía el recuento. El código conserva el bit b inicial, una de las 190 ternas (z,c,t) y las paridades izquierdas. Aquí z=1+pⱼ−qⱼ, t=xⱼ mod 81 y c=yⱼ−3xⱼ para z=0 o c=3^(z−1)yⱼ−xⱼ para z≥1. La terna siguiente se determina con la terna y la paridad actuales.

En el desplazamiento s desde el comienzo, sea e=14+b más las entradas impares del prefijo de longitud s. La pendiente izquierda es exactamente

    W = y·3ᵉ/2^(21+s).

Se filtra desde s=0 hasta s=l inclusive. Sea m=999999/1000000. Se exige m<W<17/2, con piso 3m/2 si t≡2 mod 3 y techo 17/6 si z=0. Cada comparación impone una semirrecta abierta a **la misma y**. Para un código fijo, su intersección con [1,M) es un intervalo o el vacío. En los 64 pasos exteriores se conservan los filtros anchos de existencia de pasado y futuro. El pasado deja 87 estados iniciales y el futuro se aplica una vez al estado terminal.

### Contar al abrir

Se examinan 0≤s≤390223, incluidos los 64 pasos exteriores finales. Sea p el menor exponente con M·3ᵖ/2^(21+s)>m. Se comprueba 3ᵖ/2^(21+s)>17/18, luego sólo son posibles p y p+1. Al variar y en [1,M) sólo hay tres formas de modificar el filtro.

| Umbral para y | Cambio al aumentar y |
|---|---|
| m·2^(21+s)/3ᵖ | Se abre la altura baja para t≢2 mod 3 |
| (3m/2)·2^(21+s)/3ᵖ | Se abre la baja para t≡2 mod 3 |
| (17/6)·2^(21+s)/3ᵖ | Se cierran la baja con z=0 y la alta con z>0 |

La alta con z=0 está siempre prohibida. El [control](control_fase_constante.py) propaga dos extremos enteros en unidades de 2^(−100) y certifica que cada comparación se decide en el mismo sentido en ambos. Calcula sólo los umbrales interiores como fracciones exactas. El [contraste](verificar_fase_constante.py) encierra con 144 bits una potencia entre 1 y 3 y prueba los exponentes vecinos y las cuatro clases de terna. Ningún extremo coincide con un umbral.

Son **31 valores distintos en 46 fechas**. Cada uno de los 15 que abren actúa en dos fechas consecutivas a,a+1, con los dos primeros tipos de la tabla. Cada cierre actúa en una sola fecha. El [listado](evidencia_fase_constante.txt) muestra la parte entera de 10⁹(y−1), la primera fecha y el sentido del cambio. La comparación y el orden usan las fracciones originales.

Para cada código admisible, tomar el mayor de sus pisos interiores o 1 si no hay ninguno. Justo a la derecha de ese valor se satisfacen todos los pisos. Como los techos sólo pueden cerrar, también se satisfacen allí si existe cualquier fase admisible. La recíproca es inmediata. La desigualdad estricta en las fronteras impide que se pierda una solución aislada. Un intervalo admisible podría no contener ninguna fase física. Contarlo sigue dando una cota superior.

Se suma la fila inicial de y=1 y una por apertura. En la fila de una apertura sólo se cuentan los códigos que **usan** algún piso de esa apertura. No se cuenta nada antes de a. Si la palabra termina en a, se exige la altura baja en a. Si continúa, se exige esa altura en a o el estado recién permitido en a+1. Todo código que utiliza los dos pisos se cuenta una vez. Al pasar a una apertura mayor sin usarla queda excluido por esta misma regla.

El contraste calcula por predecesores la diferencia entre caminos admitidos después de abrir y caminos admitidos también antes. En las fechas a,a+1 parten del mismo vector y se resta antes del siguiente redondeo. La matriz diferencia tiene entradas no negativas porque los caminos comunes son un subconjunto. Por eso sigue sirviendo una entrada aproximada por exceso. Restar dos mayorantes redondeados por separado no daría esta garantía.

### Escala y error

Poner S(s)=⌊23715s/100000⌋. Se empieza con 2⁸⁰ unidades por estado inicial admisible. Cada 128 pasos se divide por dos elevado al incremento de S desde la división anterior y se redondea cada coordenada hacia arriba. El verificador usa 96 bits y divisiones cada 257 pasos, aplazándolas si interfieren con la resta. Si se han retirado h bits y se conservan B bits iniciales, cada unidad representa 2^(h−B) caminos. Los operadores de propagación, selección y suma son no negativos. De este modo se puede redondear al final de cada fila a un entero Vⱼ que acota su recuento en unidades de 2^(S(l)−32).

Los dos cálculos producen los mismos enteros finales en todas las longitudes estudiadas. En particular el coste directo de N códigos cumple

    N ≤ 2^(S(l)−32) ∑ⱼ Vⱼ.

Un primer ensayo con 32 bits internos dejaba una pregunta adicional en L=304160. La suma en esa longitud bajó de 37809115404 a 37807991516 al guardar más cifras durante la propagación. Se conservan los resultados con 80 y 96 bits.

## Qué se gana en cada tramo

Los [itinerarios](ITINERARIOS.md#qué-fase-permite-cada-itinerario) dejan todas las longitudes por encima de 390167 cubiertas para ambos parámetros de enlace k=103 y 128 en la prueba con margen. El cálculo nuevo abarca 276214≤L≤390167. En el resto se conserva la decisión anterior con margen. Para la variante sin margen se usa esa misma exclusión exterior como condición común a todos los ensayos.

Mientras queden al menos D+k pasos, elegir C=125743 si yd≥1 y D=126797 en otro caso. Los factores de actualización son respectivamente d=3^79335/2^125743 y U=3^80000/2^126797. En este intervalo hacen falta dos o tres cortes, pues 2D+128≤276214−8 y 4C>390167−8. Como en la prueba anterior, a lo sumo uno es largo. Las siguientes restricciones se acumulan.

| Escalón | Restricción |
|---:|---|
| 0 | Posición del largo, con fase ancha en el tramo final |
| 1 | Limitar también la entrada si hay tres cortos |
| 2 | Restringir la fase del tramo final según los cortes, aún variable entre fechas |
| 3 | Una fase común en el tramo final |
| 4 | Una fase común en la palabra completa, sin cortes ni enlace |

**Tres cortos.** Se necesita yd³≥1. Como 92000·2^377229>92001·3^238005 se puede exigir y>1+1/92000 en el primero. Su [coste de enlace](ITINERARIOS.md#coste-de-una-lista-de-cortes) en unidades de 2^(29819−32) baja de 3562427687 a 2195437414 para k=103 y de 3388781232 a 2088423333 para k=128. Las demás franjas de los prefijos se mantienen. La tercera decisión tras dos cortos se toma desde L=2C+D+k+8, es decir 378394 o 378419. En esos bordes y sus dos vecinos inmediatos ya se cubría la longitud. Las primeras ganancias aparecen en 378440 y 378523, respectivamente.

**Entrada del tramo final.** Tras un largo y un corto la fase es al menos Ud>1+1/27600. Tras un largo y dos cortos es al menos Ud²>1+1/31000, pero en ese caso quedan a lo sumo 11876 pasos. Hasta esa fecha no hay ningún umbral entre ambos límites. Se usa la misma tabla de filtros en los dos casos. Al exigir una fase común en esta tabla tampoco se pierde ningún camino adicional, pues hasta 126925 todas las aperturas quedan por debajo de 1+1/27600, y hasta 11876 no hay aperturas.

Tras dos cortos la cota superior es Md². Hasta 126925 todas las aperturas están por debajo de ella. Tras tres cortos sólo quedan 12930 pasos como máximo y la primera apertura es en 24706. En ambos casos el filtro variable del tramo final se mantiene igual que el ancho. El escalón 3 exige además que no haya un cierre usado antes del mayor piso en el orden de las fases.

**Enlace.** Ninguna frontera toca las fechas 0 a 128. En el escalón 3 los caminos del tramo final todavía tienen el prefijo común de k pasos. La condición de usar una apertura sólo actúa después de k. A estado fijo al cabo de k pasos, la columna de continuaciones, sumada sobre las aperturas, es no negativa e independiente de cómo se llegó allí. Esto mantiene la comparación por estado de los [itinerarios](ITINERARIOS.md#coste-de-una-lista-de-cortes). El precio por lista es el producto de los precios de los prefijos por el recuento final en su franja. El control agrupa las posiciones del largo y el contraste enumera todas las listas por separado. Para último corte c y tramo final de t pasos se exige D+k−c≤t<D+k. El escalón 4 prescinde del producto y suma directamente las 16 filas.

## Del recuento a la aproximación

Tomar V=2¹³²∑ⱼ Vⱼ en el cálculo directo. Para los demás ensayos se toman los productos en la [escala anterior](ITINERARIOS.md#redondeo-y-escala-común). En ambos casos el [cupo de comienzos](ITINERARIOS.md#de-la-longitud-al-exponente) satisface

    K=25781(N+2)+l+22 ≤ (25781V+1)·2^(S(l)−164).

Se compara con 2^(t/2500) usando bⱼ=⌊2^(32+j/2500)⌋, j=t mod 2500. Basta 25781V+1≤bⱼ·2^(132+⌊t/2500⌋−S(l)). Se verifican los siguientes límites.

* En todo el intervalo el cálculo directo pasa con t=⌊237214L/400⌋. Así K^1000000≤(2ᴸ)^237214 y K≤2^⌊l/3⌋. Bajar 237214 a 237213 deja de pasar la comparación en L=280697 incluso al sumar una unidad al numerador t. Eso sólo señala un límite de esta certificación.
* Para 276214≤L≤276284 se tiene K≤2^65536. La [separación previa](RETORNO_ESTRECHO.md) lo excluye bajo un fallo, porque en tal caso existen 2^65536<q≤i y q+1≤K. Las longitudes anteriores ya estaban excluidas. Por minimalidad de L, r>512·2ᴸ≥2^276294.
* En g=2372 se ensaya t=593L y luego t=593L+100, conservando en ambos la exclusión por separación. La segunda elección aprovecha 2049^593·2^100<2304^593.

En efecto, para λ=q log 2−a log 3>0 la [brecha anterior](ITINERARIOS.md#de-la-longitud-al-exponente) da 2+1/λ>2304·2ᴸ/(q+1). El primer límite de K da la primera rama de (1), pues 1000000/237214−1=381393/118607. El tercero con margen da 2+1/λ>2049(q+1)^(1907/593), suficiente para la constante 2048. Fuera del intervalo, L≥390168 ya obliga a esa aproximación por [el resultado previo](ITINERARIOS.md#cien-unidades-de-margen), de exponente mayor. Se conserva la [rama de h](VENTANAS_INTERIORES.md#del-código-al-tamaño) y se elige el mayor exponente, posiblemente con otro q.

## Tablas A/B/C/D de Fase 3

En [afirmaciones.db](../../afirmaciones.db) se añaden 74 puntos y 68 cruces. A y B son las coberturas de la primera regla en la condición inicial y la variada. C y D son las coberturas de la unión en esas condiciones. Se muestran los dos complementos N−C y N−D. En las dos primeras tablas se parte del escalón 0 y se vota una vez por cada L de 276214 a 752344. La distribución es uniforme sobre longitudes, sin ponderar por orígenes.

### Pasos de enlace

En `abc_enlace_constante` se compara k=103 con k=128, ambos con margen. Los dos terminan usando el mismo cálculo directo en el escalón 4.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|2372|1|476131|374567|379366|377445|381888|98686|94243|
|2372|2|476131|374567|380556|377445|383109|98686|93022|
|2372|3|476131|374567|388599|377445|391560|98686|84571|
|2372|4|476131|374567|446522|377445|446522|98686|29609|

Con k=128 se ganan sucesivamente 4443, 1221, 8451 y 54962 longitudes, sin perder ninguna en cada cambio. En particular las 69077 ganancias netas proceden de preguntas abiertas en la tabla anterior. Con 103 se pasa de 101564 a 29609 preguntas.

### Efecto del margen

En `abc_margen_constante` se compara 593L con 593L+100 para k=128 o para el cálculo directo en el escalón 4.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|2372|1|476131|376769|381304|377445|381888|98686|94243|
|2372|2|476131|376769|382511|377445|383109|98686|93022|
|2372|3|476131|376769|390867|377445|391560|98686|84571|
|2372|4|476131|376769|446005|377445|446522|98686|29609|

El margen recupera 517 longitudes al final. El escalón 3 gana 8451 longitudes respecto del 2 con margen, aunque sus extremos no cambian. Mirar sólo la última pregunta habría ocultado ese avance.

### Restos de L

En `abc_resto_constante` el índice es el escalón a comparar con el 0, con k=128 y margen. El corte es el primer L que se examina. Se vota una vez por resto módulo 2500. Una regla lo cubre cuando resuelve todas sus longitudes desde el corte hasta 752344. Se parte de 276214. Se omiten de la tabla los cruces iniciales donde ambas coberturas siguen a cero.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1|378394|2500|0|0|0|1033|2500|1467|
|1|378419|2500|0|0|0|1033|2500|1467|
|1|385931|2500|0|1929|0|2497|2500|3|
|1|385932|2500|0|1930|0|2498|2500|2|
|1|385948|2500|0|1946|0|2499|2500|1|
|1|385949|2500|0|1947|0|2500|2500|0|
|1|389113|2500|0|2499|0|2500|2500|0|
|1|389114|2500|0|2500|0|2500|2500|0|
|2|378394|2500|0|0|0|1102|2500|1398|
|2|378419|2500|0|0|0|1102|2500|1398|
|2|385931|2500|0|1929|0|2499|2500|1|
|2|385932|2500|0|1930|0|2500|2500|0|
|2|385948|2500|0|1946|0|2500|2500|0|
|2|385949|2500|0|1947|0|2500|2500|0|
|2|389113|2500|0|2499|0|2500|2500|0|
|2|389114|2500|0|2500|0|2500|2500|0|
|3|378394|2500|0|0|0|1102|2500|1398|
|3|378419|2500|0|0|0|1102|2500|1398|
|3|385931|2500|0|1929|0|2499|2500|1|
|3|385932|2500|0|1930|0|2500|2500|0|
|3|385948|2500|0|1946|0|2500|2500|0|
|3|385949|2500|0|1947|0|2500|2500|0|
|3|389113|2500|0|2499|0|2500|2500|0|
|3|389114|2500|0|2500|0|2500|2500|0|
|4|300000|2500|0|0|0|0|2500|2500|
|4|304160|2500|0|0|0|0|2500|2500|
|4|310000|2500|0|0|0|702|2500|1798|
|4|315965|2500|0|0|0|2499|2500|1|
|4|315966|2500|0|0|0|2499|2500|1|
|4|315967|2500|0|0|0|2500|2500|0|
|4|350000|2500|0|0|0|2500|2500|0|
|4|378394|2500|0|0|0|2500|2500|0|
|4|378419|2500|0|0|0|2500|2500|0|
|4|385931|2500|0|1929|0|2500|2500|0|
|4|385932|2500|0|1930|0|2500|2500|0|
|4|385948|2500|0|1946|0|2500|2500|0|
|4|385949|2500|0|1947|0|2500|2500|0|
|4|389113|2500|0|2499|0|2500|2500|0|
|4|389114|2500|0|2500|0|2500|2500|0|

El escalón 4 cubre 702 restos desde 310000 y todos salvo uno desde 315966. El único pendiente en ese punto es 966. A partir de la longitud siguiente ya están cubiertos todos. El recuento de restos puede permanecer inmóvil aun cuando bajen las preguntas de longitud.

### Reproducción

En `fase3longitudes` el carácter 0 representa una pregunta que sigue abierta para las dos reglas. La consulta devuelve 3, 0, 3, 0 y 3 en ese orden.

```sql
WITH prueba(L) AS (VALUES (276284),(276285),(304160),(315966),(315967))
SELECT L, substr(codigos, L-primero+1, 1)
FROM prueba JOIN fase3longitudes ON L BETWEEN primero AND primero+total-1
WHERE serie='abc_enlace_constante' AND indice=2372 AND plazo=4
ORDER BY L;
```

Desde este directorio, con la base generada y sin sobrescribir los lotes guardados, ejecutar

```sh
destino=$(mktemp -d)
python3 -B control_fase_constante.py --procesos 6 --salida "$destino" > "$destino/evidencia.txt"
cmp "$destino/evidencia.txt" evidencia_fase_constante.txt
cmp "$destino/longitudes_fase_constante_20261214.jsonl" longitudes_fase_constante_20261214.jsonl
cmp "$destino/restos_fase_constante_20261214.jsonl" restos_fase_constante_20261214.jsonl
python3 -B verificar_fase_constante.py --procesos 6 --base ../../afirmaciones.db
```

[FaseConstante.lean](FaseConstante.lean) importa Itinerarios. Sus doce comprobaciones con `#print axioms` cubren la existencia y unicidad del índice de cobro, la diferencia con entrada común, el redondeo, las cotas de los cortes, la escala y el paso al mínimo de r. La formalización es parcial. La traducción de cada camino a restricciones, el cálculo de fronteras y matrices, las pruebas numéricas longitud a longitud y el paso a logaritmos se justifican fuera de Lean.

## Contraste posterior

[Cuántos sitios caben por palabra](CONTINUACIONES.md) conserva la terna y usa las continuaciones para acotar los sitios distintos con una misma palabra más corta. Pasar de tres a cuatro sitios resuelve el último caso pendiente en g=2372.
