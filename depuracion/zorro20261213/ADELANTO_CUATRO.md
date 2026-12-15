# Gatas y Ratón · Cuándo cuatro pasos se adelantan a uno

14 de diciembre de 2026 · [Método de Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Plazos](PLAZOS_FUSION.md) · [El quinto paso](ADELANTO_QUINTO.md) · [SQLite](VARIACIONES.md)

**La transferencia de visita física a certificado afín para todos los presupuestos de cero a quince se reduce al caso de un paso.** Si cuatro se adelanta a uno, la primera visita es la primera marca de cuatro. Si faltan exactamente 41 fechas para la fusión, la primera visita de uno ocurre 18 fechas después. Estas afirmaciones valen sin restringir la fecha a 1100.

## Dominio y relojes

En enteros positivos, T divide por dos en pares y aplica (3x+1)/2 en impares. Continúa después de 1. Escribimos xᵢ=Tⁱn, yᵢ=Tⁱ(n+1) y pᵢ,qᵢ para las cantidades respectivas de entradas impares en [0,i). Se supone xᵢ≥n y 2 max(xᵢ,yᵢ)≤17n en 0≤i≤H, con x_H=y_H y p_H=q_H. En los censos H es la primera fusión equilibrada. Para los teoremas basta una fusión equilibrada.

* V(J,K) pide 0<u<n y Tʲu=xᵢ para algún i≤K≤H y j≤min(i,J). Denotamos por τ_J la primera fecha i que sirve.
* F(J,K) pide que, en alguna fecha admisible, para r=n mod 2ⁱ haya 0<m<r y 0<b≤2ⁱ con Tʲ(m+bt)=Tⁱ(r+2ⁱt) para todo entero t≥0. Los demás levantamientos pueden salir del marco.
* Decimos que cuatro adelanta a uno si τ₄<τ₁. Se cuentan las visitas acumuladas hasta K. Una equivalencia de estas preguntas no identifica todos los sitios ni todos los orígenes de las visitas.

## Resultado sin límite de fecha

Si V(4,K) y falta V(1,K), en i=τ₄ se cumple

    qᵢ=pᵢ+1,    yᵢ=3xᵢ+11,    xᵢ ≡ 47 (mod 81),
    3n < 2xᵢ,    1000000 xᵢ ≤ 1512821 n.

Es la primera **marca** después de 21, definida por las dos primeras igualdades y xᵢ≡20 módulo 27. El corte inferior es estricto porque, de ser 2xᵢ≤3n, la inversa impar (2xᵢ−1)/3 daría una visitante menor. El [certificado de prefijo](PrefijoVisita.lean) tiene j=4, X=Tⁱr, m=(16X−23)/27, b=16·3^(pᵢ−3) y 5i<r. En particular F(4,K) vale desde el levantamiento cero.

[AdelantoCuatro.lean](AdelantoCuatro.lean) demuestra la necesidad y el recíproco bajo la ausencia de V(1,K). El teorema `bastaUno` dice, para cada n,H,K en el marco,

    (para todo J≤15, V(J,K) ⇔ F(J,K))  ⇔  (V(1,K) ⇒ F(1,K)).

En efecto, si uno ya llega se amplía su certificado al presupuesto J≥1. Si falta uno, [faltan también dos y tres](PRIMERAS_VISITAS.md). Si llega cuatro se usa la marca, y si tampoco llega cuatro se aplica [el quinto paso](ADELANTO_QUINTO.md) para 5≤J≤15. J=0 se descarta por el suelo. Al revés, basta tomar J=1. Todo certificado afín da la visita física en el levantamiento de n.

### Cierre antes de la marca

El [prefijo forzado](PrefijoVecinas.lean) da n≡1989627 módulo 2²¹ y los [primeros controles](PrimerasVisitas.lean) excluyen esas fechas iniciales. Guardamos z=1+p−q, c=y−3x si z=0 y c=3^(z−1)y−x en otro caso, t=x mod 81 y un intervalo [l,h] para 500x/n. En la fecha 21 se empieza con (2,4,44,[1140,1141]). Si t≡2 módulo tres y aún falta uno, se puede subir l a 750.

Con la paridad izquierda a, la derecha es (a+c) mod 2. La altura siguiente es (3ᵃx+a)/2. Además de la banda gruesa, cada fila guarda una cota superior L de 10⁶x/n. Se puede tomar L=2282000 al inicio. Como n≥1989627, al avanzar se redondea hacia arriba (3ᵃL+a)/2 y se toma el mínimo con 8500000, o con 2833334 si el nuevo z vale cero por el techo derecho.

[MarcaCuatro.lean](MarcaCuatro.lean) verifica las dos extensiones de cada una de las [157 filas](MarcaCuatroDatos.lean). Una salida queda excluida por el marco, por el [encierro](Encierro.lean) que impide fusionar o por la existencia de una visita de uno. De las restantes, 192 vuelven a una fila y sólo una llega a la marca, desde (1,7,13,[1422,1521]) con paridad cero. El [cálculo independiente](control_marca_cuatro.py) invierte las clases cortas y encuentra la misma salida. Al retroceder doce aristas desde ella lee únicamente `010111011100` en orden de avance. La [evidencia](evidencia_marca_cuatro.txt) conserva esta comprobación del grafo.

Antes de la salida, la ausencia de visitas de uno excluye hasta tres. Una visitante de cuatro cuya última paridad coincida con la del sitio precedente exigiría una visita anterior de tres por inyectividad en esa rama. Para la última paridad opuesta se comprueban todas las inversas con el resto ternario y el límite inferior de altura. En la salida la marca sí da la visitante. El núcleo comprueba el cierre y la cota de altura. La lectura de las doce entradas anteriores se hizo en Python.

### Cuando H=i+41

Por [DemoraCuatro](DemoraCuatro.lean) toda marca de este tipo exige i+41≤H. Si hay igualdad, la primera visita de uno se da en **H−23**. Las entradas izquierdas de i hasta H−1 tienen estas paridades en orden de avance.

    10110110110110110011101101101101101001101

[ArbolDemora.lean](ArbolDemora.lean) parte de z=0, c=11, t=47, con 500x/n en [750,757]. A cada paso quita las extensiones incompatibles con el marco o que necesitarían más tiempo del disponible según las filas de demora. Si quedan h pasos y una fila con índice k cubre el estado, debe cumplirse k+h≥41. También se comprueba si la palabra coincide y si la altura y el resto deciden la visita de uno. Antes de la entrada 18, en cada sitio posterior a la marca o bien x no es 2 módulo tres o bien 500x≥751n. A los 18 pasos sí es 2 módulo tres y 500x≤750n. Una rama que fallase cualquier control tendría que llegar a H con diferencia positiva. [DemoraExacta.lean](DemoraExacta.lean) demuestra que ningún camino de fusión lo hace. Fuera de la igualdad H=i+41 el desfase puede cambiar. En H=145, por ejemplo, hay 306 clases con τ₄=85 y τ₁=93.

## Calendario hasta 1100

El [reloj de cuatro](RELOJ_CUATRO.md) extiende la clasificación a fechas mayores, determina los empates y conserva los nueve adelantos estrictos de este intervalo.

Pongamos S=3ᵖ/2ⁱ en la marca. La [pendiente](PrefijoVisita.lean) da S≤xᵢ/n. Por [el coste bajo el suelo](CostoEscala.lean), (3n−i)xᵢ≤3n²S. Con i≤1100, n≥1989627 y 3n<2xᵢ se obtiene

    1499/1000 < S ≤ 1512821/1000000.

[CalendarioCuatro.lean](CalendarioCuatro.lean) excluye todas las fechas de 22 a 1100 salvo las nueve de la tabla. Para cada exclusión exhibe k con 1000·3ᵏ≤1499·2ⁱ y 1512821·2ⁱ<1000000·3^(k+1). La propuesta de k usa un cociente de enteros y el núcleo verifica las dos desigualdades exactas. No se limita H en esta exclusión.

| τ₄ | H mínimo | τ₁ | Clases módulo 2ᴴ en ese H con τ₄=i<τ₁ |
|---:|---:|---:|---:|
|85|126|103|51|
|169|210|187|31506|
|253|294|271|19370796|
|337|378|355|11909799816|
|570|611|588|119630160680976384|
|654|695|672|73903291027741999104|
|738|779|756|45437871333302247358464|
|822|863|840|27936691483653783781638144|
|1055|1096|1073|280615202834435843372778736582656|

La [salida del censo](evidencia_calendario_cuatro.txt) incluye un origen concreto por fila. Las nueve fechas se realizan, así que la lista es exacta en este intervalo. El paso de 84 entre las primeras cuatro no se prolonga a 421 ni a 505. La exclusión en Lean y las realizaciones y multiplicidades en Python son verificaciones distintas.

## Tablas A/B/C/D de Fase 3

Se conserva la población de cada fila. A y B miden la fórmula en el corte inicial y en K. C y D miden la unión con la regla adicional en esos dos cortes. Las columnas de pendientes cuentan N−C y N−D. Se muestran filas de la vista `fase3abcd` de [afirmaciones.db](../../afirmaciones.db).

### Descartes por altura

`abc_cuarta_criba` da un voto a cada fecha de 22 a 1100. El primer corte es 21. Se cuentan descartes entre las fechas ya examinadas. La fórmula usa el techo anterior 761/500 y la segunda regla el techo nuevo. Ambas usan el mismo límite inferior 1499/1000. Los pendientes incluyen las fechas por examinar y las que requieren testigo.

| Índice | K | N | A | B | C | D | Quedan al inicio | Quedan en K |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1100|337|1079|0|312|0|312|1079|767|
|1100|421|1079|0|395|0|396|1079|683|
|1100|505|1079|0|478|0|480|1079|599|
|1100|570|1079|0|542|0|544|1079|535|
|1100|822|1079|0|791|0|793|1079|286|
|1100|990|1079|0|957|0|961|1079|118|
|1100|1055|1079|0|1021|0|1025|1079|54|
|1100|1074|1079|0|1039|0|1044|1079|35|
|1100|1100|1079|0|1065|0|1070|1079|9|

Se eliminan cinco candidatas adicionales, 421, 505, 906, 990 y 1074. A K=1100 quedan nueve preguntas de realización tras el filtro, todas contestadas por la tabla anterior.

### Visitas en las nueve fechas extremas

`abc_cuarta_demora` da un voto por fecha de adelanto con H=i+41. El corte inicial es 84. Se compara uno con cuatro hasta min(K,H). Las fechas se ponderan por igual porque las clases de cada fila tienen los mismos dos relojes. Esta comparación no estima una proporción de orígenes.

| Índice | K | N | A | B | C | D | Quedan al inicio | Quedan en K |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1100|85|9|0|0|0|1|9|8|
|1100|102|9|0|0|0|1|9|8|
|1100|103|9|0|1|0|1|9|8|
|1100|168|9|0|1|0|1|9|8|
|1100|169|9|0|1|0|2|9|7|
|1100|186|9|0|1|0|2|9|7|
|1100|187|9|0|2|0|2|9|7|
|1100|253|9|0|2|0|3|9|6|
|1100|337|9|0|3|0|4|9|5|
|1100|570|9|0|4|0|5|9|4|
|1100|822|9|0|7|0|8|9|1|
|1100|1055|9|0|8|0|9|9|0|
|1100|1073|9|0|9|0|9|9|0|
|1100|1100|9|0|9|0|9|9|0|

### Visitas por clase de origen

En `abc_escala_cuatro` se fijan todas las clases de primera fusión H, con un voto por clase módulo 2ᴴ, incluidas las que no adelantan. Se compara uno con cuatro desde K=26. Se añadieron 44 cortes en las seis poblaciones de H=172 a 256.

| Índice | K | N | A | B | C | D | Quedan al inicio | Quedan en K |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|210|84|164999656655593|0|164974490570419|0|164974490570419|164999656655593|25166085174|
|210|85|164999656655593|0|164974490570419|0|164995992383089|164999656655593|3664272504|
|210|88|164999656655593|0|164974601746099|0|164996103558769|164999656655593|3553096824|
|210|168|164999656655593|0|164999579555998|0|164999656624087|164999656655593|31506|
|210|169|164999656655593|0|164999579555998|0|164999656655593|164999656655593|0|
|210|172|164999656655593|0|164999591583022|0|164999656655593|164999656655593|0|
|210|186|164999656655593|0|164999625383527|0|164999656655593|164999656655593|0|
|210|187|164999656655593|0|164999638417330|0|164999656655593|164999656655593|0|
|256|84|7841782021137826515|0|7840584038899220871|0|7840584038899220871|7841782021137826515|1197982238605644|
|256|85|7841782021137826515|0|7840584038899220871|0|7841607010212554478|7841782021137826515|175010925272037|
|256|88|7841782021137826515|0|7840589392647145242|0|7841612363960478849|7841782021137826515|169657177347666|
|256|168|7841782021137826515|0|7841778221677319502|0|7841782019041547367|7841782021137826515|2096279148|
|256|169|7841782021137826515|0|7841778221677319502|0|7841782020859695615|7841782021137826515|278130900|
|256|172|7841782021137826515|0|7841778797909780298|0|7841782020866228811|7841782021137826515|271597704|
|256|186|7841782021137826515|0|7841780687846207963|0|7841782021122946619|7841782021137826515|14879896|
|256|187|7841782021137826515|0|7841780967269942663|0|7841782021122946619|7841782021137826515|14879896|

En H=256 pasar de 168 a 169 no añade ninguna visita de uno. Con cuatro se resuelven 1818148248 preguntas y quedan 278130900. En cambio, de 186 a 187 aumenta la fórmula de uno y se mantienen las 14879896 preguntas tras la unión. La fila de 169 conserva también ventajas que venían de 85. Para medir las nuevas hay que restar las coberturas en ambos cortes.

## Censo y reproducción

El [control del calendario](control_calendario_cuatro.py) recorre las paridades izquierdas por (i,z,c,p), añadiendo el resto módulo 81 antes del adelanto. Una palabra fija una clase módulo 2ᴴ. Se usa [el encierro](Encierro.lean) para excluir z≥5 o c≥29 y el marco para excluir z negativo. Al alcanzar z=1 y c=0 se detiene la rama. Se cuentan las continuaciones de cada estado hasta H=256 y, para las fusiones posteriores, basta la mínima para cada estado. Se llega a 1141 para cubrir el margen de 41.

* La separación entre potencias se comprueba para todos los pesos por monotonía, usando los dos vecinos de cada umbral. Si S<1, el coste impide el suelo. Para S≥1 el suelo es automático. Para el techo se propagan por separado los máximos de las constantes U,V en 2ⁱx=3ᵖn+U y 2ⁱy=3ᑫn+V sobre las ramas viables. El control en n=1989627 basta por monotonía.
* Después de 21, para x≡2 módulo tres la inversa (2x−1)/3 decide uno. Para x≡20 módulo 27 sirve (16x−23)/27 si es menor que n. Bajo el suelo, el control entero separa S de 3/2 y 27/16 incluso con el término aditivo. Por la necesidad de la primera marca, el segundo ensayo recoge todos los adelantos de cuatro. A igualdad de peso y resto estas decisiones se conservan en la clase.
* El contraste independiente añade cifras altas al origen, evalúa las dos trayectorias enteras y genera todas las preimágenes hasta cuatro. Se cuentan los sufijos hasta i+41. Los dos recorridos coinciden en cada multiplicidad extrema. Para cada testigo se vuelven a comprobar físicamente todos los sitios, los pesos, el marco y ambas primeras visitas.
* Hasta H=256 se contrasta cada par (i,H) con `fase3ramas` y `fase3arbol` de SQLite, contando caminos y sufijos. Los 13 pares con adelanto coinciden. Para H mayores se conservan las multiplicidades extremas como enteros en la evidencia, incluso cuando superan el entero de 64 bits de SQLite. Las [observaciones por fecha](calendario_20261214.jsonl) guardan i en el campo `resto`.

Desde esta carpeta, con una base que ya contenga las series de [plazos](PLAZOS_FUSION.md) y [escala](ESCALA_PREFIJO.md), se puede reproducir así.

```sh
python3 -B control_marca_cuatro.py --salida /tmp/MarcaCuatroDatos.lean
cmp /tmp/MarcaCuatroDatos.lean MarcaCuatroDatos.lean
python3 -B control_calendario_cuatro.py --base ../../afirmaciones.db --hasta 1100 --salida /tmp/calendario.jsonl
cmp /tmp/calendario.jsonl calendario_20261214.jsonl
python3 -B consultar.py --abcd --serie abc_cuarta_criba --indice 1100
python3 -B consultar.py --abcd --serie abc_cuarta_demora --indice 1100
python3 -B consultar.py --abcd --serie abc_escala_cuatro --indice 256
```

Tras [AdelantoQuinto](AdelantoQuinto.lean), compilar MarcaCuatroDatos, MarcaCuatro, AdelantoCuatro, CalendarioCuatro, ArbolDemora y DemoraExacta, en ese orden. Lean 4.32.2 verifica las tres tablas por el núcleo sin axiomas. Los teoremas conjuntos usan a lo sumo propext, Classical.choice y Quot.sound según `#print axioms`.

La [prueba posterior sobre el tamaño](TAMANO_VISITANTE.md) completa la transferencia para 4≤J≤15 incluso si uno y cuatro llegan juntos.

**Pendiente.** Para la primera visita de uno, estudiar si el resto mínimo r puede quedar por debajo o justo en el origen inverso (2Tⁱr−1)/3 cuando n ya tiene una visitante menor. El [resultado de escala](ESCALA_PREFIJO.md) excluye ese fallo hasta K=1617916032. El caso general, los presupuestos mayores que quince y el reloj libre j>i quedan fuera de la reducción.
