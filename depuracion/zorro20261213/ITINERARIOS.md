# Gatas y Ratón · El lugar del corte largo

14 de diciembre de 2026 · [Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Ventanas interiores](VENTANAS_INTERIORES.md) · [Enlace](ENLACE_CORTES.md) · [Base](VARIACIONES.md)

**Si falla la transferencia, L≥276272. Si además falta la aproximación de exponente 1907/593, quedan 98686 longitudes, la última 389113.** Se conserva la población anterior de 476131 longitudes. La posición del corte largo determina qué fases pueden tener los demás cortes. Cobrar el último tramo según su longitud permite aprovechar esa restricción.

## Enunciado

Para n entero positivo, T divide los pares por dos y toma (3x+1)/2 en impares. Se continúa tras 1. Sean xⱼ=Tʲn e yⱼ=Tʲ(n+1), con pⱼ,qⱼ entradas impares en [0,j) respectivamente. Suponer xⱼ≥n y 2 max(xⱼ,yⱼ)≤17n en 0≤j≤H, con x_H=y_H y p_H=q_H.

La primera visita de J es la primera fecha j tal que Tᵃu=xⱼ para algún entero 0<u<n y 0≤a≤min(j,J). Escribir i para J=1 y h para J=4. Tomar r=n mod 2ⁱ y L mínimo no negativo con r≤1024·2ᴸ. Ante un fallo del [certificado F(1,i) de transferencia](RETORNO_ESTRECHO.md#pregunta-en-un-origen-fijo) se cumple

    L≥276272,   r>2^276281.

Si h≥i^β con 0≤β≤1, existen enteros a≥0 y 2^65536<q≤i con

    0 < q log 2 − a log 3 < 1/(2048·(q+1)^α),
    α=max(762773/237227, 500000β/52411−1).                                    (1)

Los logaritmos son naturales. Para la cota sin información sobre h tomar β=0. Los resultados son condiciones necesarias para un fallo. No se sabe si existe alguno.

## Qué fase permite cada itinerario

Se conservan las [ventanas interiores](VENTANAS_INTERIORES.md#reservar-las-fechas-exteriores) anteriores a la primera visita de uno. El comienzo está en j=21+u con 64 fechas de pasado desde 21 y 64 de futuro tras la palabra. En él la fase y=3ʷ/2ᵘ pertenece a [1,1+1/22000). La pendiente Wⱼ=3^pⱼ/2ʲ es 3^(14+b)y/2²¹, con b=0 o 1. Se guarda el bit b, la terna (z,c,t) y la palabra de paridades izquierdas. Aquí z=1+pⱼ−qⱼ, t=xⱼ mod 81 y c=yⱼ−3xⱼ para z=0 o c=3^(z−1)yⱼ−xⱼ para z≥1.

Para la prueba nueva basta el intervalo 276214≤L≤521817. Tomar l=L−8. Si quedan al menos 126797+k paridades, cortar según la primera fila aplicable. El valor de k es 103 o 128. El itinerario es la lista de cortes hasta que ya no quedan tantas paridades.

| Corte | Pasos | Factor de fase | Selección |
|---|---:|---|---|
| Corto | 125743 | d=3^79335/2^125743 | yd≥1 |
| Largo | 126797 | U=3^80000/2^126797 | yd<1 |

Ambas elecciones vuelven a la franja. En particular un largo exige y<1+1/270000 por [la comparación anterior](VENTANAS_INTERIORES.md#por-qué-importa-la-fase-del-corte).

Como 5·125743>521817−8, caben a lo sumo cuatro cortes. Desde el primer largo la fase es al menos U. Aun tras dos cortos es al menos Ud², que supera 1+1/31000. A esa altura el paso siguiente es corto, pues (1+1/31000)d>1. Esto excluye un segundo largo en las cuatro posiciones posibles. Además

* En cualquier corto **anterior** al largo, si quedan m cortos hasta él contando el actual, yd^(m+1)<1 con 1≤m≤3. Luego yd⁴<1 y por tanto y<1+1/67000.
* En cualquier corto **posterior** al largo, la fase es mayor que 1+1/31000. Se conserva la cota superior de la franja ancha.
* Si todos los cortes son cortos se conserva la franja ancha completa.

Las dos verificaciones numéricas de las franjas se reducen a 67001·3^317340>67000·2^502972 y 31000·3^238670>31001·2^378283. Son condiciones necesarias. No hace falta que cada lista admitida se pueda realizar.

## Coste de una lista de cortes

Se reutilizan [las matrices por estado](VENTANAS_INTERIORES.md#sumar-las-ventanas-compatibles). P selecciona los estados con pasado de 64, A(t) cuenta caminos relajados de longitud t en la franja ancha y f(t) indica la posibilidad de 64 pasos más. El último tramo, de longitud t, tiene recuento

    Z(t)=1ᵀP A(t) f(t).

En los prefijos se usan cuatro matrices Aᵢ según la franja al empezar cada corte. Se permite variar la fase entre pasos dentro de la franja especificada. Se filtran las dos fechas extremas. En los cuatro casos las capas 0 a 128 coinciden. El menor exponente admitido al cortar es 14 más el incremento auxiliar de 79335 u 80000. La terna y el bit de salida sirven por tanto de entrada al fragmento siguiente.

Escoger una realización por código y su itinerario. Se empieza con P y se reinserta P al cortar. El sufijo real tiene los 64 pasos de pasado y los 64 de futuro requeridos. Para un itinerario fijo la matriz de cada fragmento está fijada, aun si su franja depende de que haya un largo más adelante. Como después de cada corte quedan al menos k pasos, su continuación se escribe P A(k) w con w no negativo. Para cortos anteriores o posteriores al largo esta igualdad usa la coincidencia de las primeras capas, incluida la k.

Con u=1ᵀP A(k) y vᵢ=1ᵀP Aᵢ P A(k), el máximo Mᵢ de vᵢ(s)/u(s) sobre los estados con denominador positivo acota el coste de anteponer el corte. Donde u(s)=0 también vᵢ(s)=0. Iterando la [comparación por estado](ENLACE_CORTES.md#cuánto-cuesta-pegar-una-rama), la lista completa cuesta a lo sumo Z(t) por el producto de los Mᵢ. Sumar sobre las listas cubre cada realización, aunque pueda incluir repeticiones.

### Redondeo y escala común

Poner s(l)=⌊23715l/100000⌋. Se guarda cada multiplicador Mᵢ de longitud c como el entero ⌈2³² Mᵢ/2^s(c)⌉. Las columnas siguientes expresan esa unidad. Para comparar precios deben tenerse en cuenta s(125743)=29819 y s(126797)=30069.

| k | Corto sin restricción | Largo | Corto antes del largo | Corto después del largo |
|---:|---:|---:|---:|---:|
| 103 | 3562427687 | 729291303 | 833817620 | 833817620 |
| 128 | 3388781232 | 693742834 | 793174136 | 793174136 |

Las dos últimas columnas coinciden al redondear. Sus huellas de vectores son distintas. Para el tramo final se comparan dos precios

1. Usar la menor potencia de dos que cubre Z(t).
2. Guardar ⌈2³² Z(t)/2^s(t)⌉ y recuperar la cota multiplicando por 2^s(t)/2³².

En el primer caso se expresa la potencia en la misma escala que en el segundo. Cada lista contiene como máximo cinco factores redondeados, incluido el último tramo. Al sumar dos longitudes la suma de sus pisos difiere del piso de la suma en cero o uno. Por tanto la cota total de códigos admite la forma

    N ≤ V·2^s(l)/2^164,   donde 164=5·32+4.

El [control](control_itinerarios.py) conserva V entero. Para anteponer un corte de precio x multiplica por x y desplaza 32 o 33 cifras según los pisos. Comprueba la divisibilidad en cada operación. El [contraste](verificar_itinerarios.py) enumera las palabras de uno a cuatro cortes por separado. Si el último corte mide c, la longitud residual t debe cumplir 126797+k−c≤t<126797+k. Suma los productos completos en la escala común y comprueba las decisiones una por una.

## De la longitud al exponente

Como en [la prueba con reservas](VENTANAS_INTERIORES.md#del-código-al-tamaño), poner

    K=25781(N+2)+l+22 ≤ (25781V+1)·2^s(l)/2^164.                            (2)

En efecto l+51584≤2^(s(l)−164). La reserva permite tomar los comienzos interiores de índices 1 a N+1 si i≥K. La repetición del código fuerza el mismo sitio del representante. Si i<K se toma q=i−1.

Para comparar el lado derecho de (2) con 2^(t/2500) se usa la tabla bⱼ=⌊2³²·2^(j/2500)⌋, 0≤j<2500. Si t=2500a+j, exigir

    25781V+1 ≤ bⱼ·2^(132+a−s(l)).                                          (3)

El primer cálculo encierra la raíz 2500 de dos con 80 bits fraccionarios y propaga ambos extremos hacia fuera. El segundo propone cada entero en decimal y lo certifica elevando ese entero y el siguiente a la potencia 2500. Un fallo de (3) sólo deja la pregunta pendiente.

Con k=128, franjas según la posición del largo y el segundo precio de Z(t), se verifica (3) para t=⌊237227L/400⌋ en todo el intervalo. De ahí K^1000000≤(2ᴸ)^237227. Para L≥521818 basta la cota 2^(⌊23715(L−8)/100000⌋+28) de las ventanas interiores, que también cumple la comparación. El [mínimo anterior](VENTANAS_INTERIORES.md#enunciado) ya excluía L<276243.

En particular K≤2^⌊(L−8)/3⌋. El [argumento de la brecha y la separación](ENLACE_CORTES.md#del-cupo-a-la-aproximación) entrega q+1≤K con 2^65536<q≤i y 3ᵃ<2ᑫ. Para λ=q log 2−a log 3>0 se tiene, tomando G=⌈1/λ⌉,

    2+1/λ ≥ G+1 ≥ 9r/(2(q+1)) > 2304·2ᴸ/(q+1).                              (4)

Para 276214≤L≤276271 el lado derecho de (2) no supera 2^65536. En 276272 ya no sirve esa exclusión. Por tanto L≥276272 y r>512·2ᴸ≥2^276281. La cota global de K aplicada a (4) da el primer exponente de (1). Para el segundo se mantiene [la prueba con h](VENTANAS_INTERIORES.md#del-código-al-tamaño). Se elige el mayor de los dos exponentes, posiblemente con otro q.

### Cien unidades de margen

En g=2372 el exponente pedido es 1907/593. En lugar de redondear el límite de K a 2^⌊593L/2500⌋ se puede usar (3) con t=593L. Aún se puede añadir **100 al numerador** porque 2049^593·2^100<2304^593. Si K^2500≤2^(593L+100) entonces

    (q+1)^(2500/593) ≤ 2ᴸ·2^(100/593) < 2ᴸ·2304/2049.

Por (4), 2+1/λ>2049(q+1)^(1907/593). Al quitar el 2 se obtiene la aproximación solicitada con constante 2048. En los tres ensayos se conserva además la exclusión por K≤2^65536.

Así, si falla F(1,i) y no existe la aproximación de exponente **1907/593** en el dominio indicado en (1), se necesita

    276272 ≤ L ≤ 389113,    h < i^(52411/118600).

Dentro de ese intervalo quedan **98686** longitudes abiertas y 14156 descartadas. En cada tramo de 2^⌊2372L/10000⌋ fechas anterior a i sigue siendo necesario [15/199<P/V<95/241](VENTANAS_INTERIORES.md#longitudes-abiertas-en-g2372), donde V cuenta visitas puntuales de cuatro y P las que tienen otra en las once fechas anteriores del mismo tramo. La letra V en esta razón no interviene en (2).

## Tablas A/B/C/D de Fase 3

En [afirmaciones.db](../../afirmaciones.db) se guardan 65 puntos y 58 cruces. A y B miden la primera regla en la condición inicial y en la indicada. C y D miden la unión en esas mismas condiciones. Se muestran por separado N−C y N−D. Las tres primeras series dan un voto a cada una de las 476131 longitudes de 276214 a 752344. Por encima de 521817 se conserva la exclusión del [cálculo anterior](VENTANAS_INTERIORES.md#conteo-de-todo-el-intervalo-anterior). No se interpreta esta distribución como una ley sobre orígenes físicos.

En las tres series el corte de la tabla es el escalón de cálculo, no la longitud de un prefijo. La condición inicial es 0.

| Escalón | Coste del último tramo | Comparación de la aproximación |
|---:|---|---|
| 0 | Cota global de las ventanas interiores | Piso del exponente |
| 1 | Menor potencia de dos que cubre Z(t) | Piso del exponente |
| 2 | 32 cifras binarias fraccionarias en la escala de Z(t) | Piso del exponente |
| 3 | Igual que en 2 | Numerador 593L |
| 4 | Igual que en 2 | Numerador 593L+100 |

### Qué se gana al prohibir dos largos consecutivos

En `abc_cola_itinerario` el índice es k. La primera regla admite todos los órdenes. La segunda prohíbe dos largos seguidos, sin otras restricciones añadidas a las ventanas interiores.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|103|1|476131|240321|347634|240321|348007|235810|128124|
|103|2|476131|240321|355754|240321|357040|235810|119091|
|103|3|476131|240321|364488|240321|365631|235810|110500|
|103|4|476131|240321|365150|240321|366262|235810|109869|
|128|1|476131|240321|350294|240321|350294|235810|125837|
|128|2|476131|240321|359095|240321|360306|235810|115825|
|128|3|476131|240321|367518|240321|368552|235810|107579|
|128|4|476131|240321|368137|240321|369185|235810|106946|

Con 103 pasos y precios en potencias de dos, el segundo filtro recupera 373 longitudes. Con 128 no recupera ninguna. Al pasar al escalón 2 gana 1286 y 1211 respectivamente. La respuesta sobre la utilidad de descartar dos largos seguidos depende de la precisión con que se cobra el último tramo.

### Qué cambia al localizar el largo

En `abc_fase_itinerario` el índice sigue siendo k. La primera regla permite como máximo un corte largo. La segunda distingue las franjas de los cortos según estén antes o después de ese largo. Cuando sólo hay cortos ambas usan la misma matriz.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|103|1|476131|240321|348007|240321|362018|235810|114113|
|103|2|476131|240321|357529|240321|366566|235810|109565|
|103|3|476131|240321|366002|240321|373973|235810|102158|
|103|4|476131|240321|366611|240321|374567|235810|101564|
|128|1|476131|240321|350294|240321|362043|235810|114088|
|128|2|476131|240321|360751|240321|369274|235810|106857|
|128|3|476131|240321|368859|240321|376769|235810|99362|
|128|4|476131|240321|369481|240321|377445|235810|98686|

En el escalón 2 con k=128 quedan 115825 longitudes al prohibir largos seguidos. Pasar a un solo largo deja 115380, una ganancia de 445. Distinguir su posición deja 106857, otras 8523. Con las franjas ya fijadas, recuperar la parte fraccionaria del exponente gana 7495 y el margen de (4) gana 676 adicionales. La reducción total desde 235810 es de **137124 preguntas**.

### Cuándo pierde cobertura una regla más larga

En `abc_pasos_itinerario` el índice es g. La fórmula prueba k=103 y la segunda regla k=128, ambas con las franjas por posición. Al cambiar k también cambia el umbral 126797+k que decide si se parte una ventana.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|2372|1|476131|240321|362018|240321|362049|235810|114082|
|2372|2|476131|240321|366566|240321|369274|235810|106857|
|2372|3|476131|240321|373973|240321|376769|235810|99362|
|2372|4|476131|240321|374567|240321|377445|235810|98686|

En el escalón 1, la regla de 128 cubre 362043 longitudes, 25 más que la de 103. La unión alcanza 362049. Entran 31 y se pierden seis al usar sólo 128. Las seis son **378394, 378398, 378407, 378408, 378411 y 378415**. Están en el intervalo donde tras dos cortos la tercera partición cabe con 103 y ya no con 128. No se debe deducir inclusión de la sola comparación de totales. Desde el escalón 2 ya no se pierde ninguna longitud en esta población.

### Restos de L que siguen teniendo preguntas

En `abc_resto_itinerario` el índice es k y se vota una vez por v=L mod 2500. El corte u es el primer L del tramo final [u,752344], con u inicial 276214. Un resto se cubre si no queda ninguna longitud abierta de esa clase en el tramo. La primera regla se coteja con los 47500 votos de `abc_tramo_interior`. La segunda usa la fase por posición en el escalón 4.

| Índice | Corte | N | A | B | C | D | Quedan al inicio | Quedan al final |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|103|380000|2500|0|0|0|0|2500|2500|
|103|385000|2500|0|0|0|943|2500|1557|
|103|389000|2500|0|0|0|2389|2500|111|
|103|389113|2500|0|0|0|2448|2500|52|
|103|389114|2500|0|0|0|2449|2500|51|
|103|390167|2500|0|0|0|2499|2500|1|
|103|390168|2500|0|0|0|2500|2500|0|
|103|521817|2500|0|2499|0|2500|2500|0|
|103|521818|2500|0|2500|0|2500|2500|0|
|128|379573|2500|0|0|0|0|2500|2500|
|128|379575|2500|0|0|0|1|2500|2499|
|128|380000|2500|0|0|0|1|2500|2499|
|128|381000|2500|0|0|0|25|2500|2475|
|128|382000|2500|0|0|0|158|2500|2342|
|128|383000|2500|0|0|0|469|2500|2031|
|128|384000|2500|0|0|0|994|2500|1506|
|128|385000|2500|0|0|0|1561|2500|939|
|128|386000|2500|0|0|0|1995|2500|505|
|128|387000|2500|0|0|0|2282|2500|218|
|128|388000|2500|0|0|0|2407|2500|93|
|128|389000|2500|0|0|0|2476|2500|24|
|128|389112|2500|0|0|0|2498|2500|2|
|128|389113|2500|0|0|0|2499|2500|1|
|128|389114|2500|0|0|0|2500|2500|0|
|128|390167|2500|0|0|0|2500|2500|0|
|128|390168|2500|0|0|0|2500|2500|0|
|128|521817|2500|0|2499|0|2500|2500|0|
|128|521818|2500|0|2500|0|2500|2500|0|

Para k=128 desde 389113 queda el resto 1613. Desde 389114 no queda ninguno. Para k=103 el último resto es 167 en 390167. Hacer desaparecer un resto entero y resolver una longitud individual son preguntas diferentes.

## Datos y comprobación

La [serie por longitud](longitudes_itinerarios_20261214.jsonl) conserva los 11903275 votos en 25 vectores comprimidos con huella. La [serie por resto](restos_itinerarios_20261214.jsonl) aporta otros 100000 en `fase3clases`. La tabla `fase3longitudes` usa bloques contiguos de hasta 3968 entradas. Cada carácter guarda 0 si falta respuesta, 1 si sólo acierta la primera regla, 2 si sólo acierta la segunda y 3 si aciertan ambas. Para recuperar una decisión puntual se usa L−primero+1 como posición de SQLite.

```sql
WITH consulta(L) AS (VALUES(276271),(276272),(389113),(389114),(389123))
SELECT L, substr(codigos,L-primero+1,1) AS voto
FROM consulta JOIN fase3longitudes ON L BETWEEN primero AND primero+total-1
WHERE serie='abc_fase_itinerario' AND indice=128 AND plazo=4
ORDER BY L;
```

Los códigos esperados son 2, 0, 0, 2 y 2 en ese orden. Para obtener la fila completa del cruce se puede usar el [lector](consultar.py). Los recuentos, las huellas de las matrices y los bordes están en la [evidencia](evidencia_itinerarios.txt).

Desde esta carpeta se puede reproducir sin cambiar la base

```bash
python3 -B consultar.py --abcd --serie abc_fase_itinerario --indice 128
python3 -B consultar.py --serie abc_fase_itinerario --indice 128 --plazo 4 --detalle --resto 389113
destino=$(mktemp -d)
python3 -B control_itinerarios.py --procesos 3 --salida "$destino" > "$destino/evidencia_itinerarios.txt"
cmp "$destino/evidencia_itinerarios.txt" evidencia_itinerarios.txt
cmp "$destino/longitudes_itinerarios_20261214.jsonl" longitudes_itinerarios_20261214.jsonl
cmp "$destino/restos_itinerarios_20261214.jsonl" restos_itinerarios_20261214.jsonl
python3 -B verificar_itinerarios.py --procesos 3
```

[Itinerarios.lean](Itinerarios.lean) importa VentanasInteriores. Se inspeccionan catorce enunciados con `#print axioms`. Incluyen las comparaciones de fase, el máximo de cortes, la composición y suma de cotas, el coste de las etiquetas, la tabla de potencias, la holgura y el paso del cupo a la brecha. La formalización es parcial. La interpretación de las matrices, la enumeración de los itinerarios, los certificados de recuento, las verificaciones en cada L y el paso a logaritmos se justifican fuera de Lean.

## Contraste posterior

[Una fase para toda la palabra](FASE_CONSTANTE.md#qué-se-gana-en-cada-tramo) estudia el borde L=2·125743+126797+k+8 para ambos k. Las primeras ganancias al limitar tres cortos aparecen en 378440 y 378523. Con una sola fase común quedan 29609 preguntas.
