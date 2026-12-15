# Comparar las variaciones en SQLite

[Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Recorrido](RECORRIDO.md) · [Base del laboratorio](../../afirmaciones.db) · [Definiciones](series.json) · [Primer lote](observaciones_20261213.jsonl) · [Cortes de Ratón](cortes_20261213.jsonl) · [Intercambios](intercambios_20261213.jsonl) · [Orden](orden_20261213.jsonl) · [Precisión](precision_20261213.jsonl)

**[Abrir la tabla dentro del mapa](../mapa20261011/MapaDependenciasComplex.html#base)**. En «Base de datos» se abre `fase3variaciones`. Elige `tres_cimas`, selecciona el campo `plazo` y escribe 9. En el índice 22 se cubren los ocho casos. En el 23 queda un hueco aunque F+C=5/4. En `fase3clases` se puede buscar el resto 324.

Las 165 series incluyen 9191 variaciones con 4179344 observaciones en `fase3clases`, 40471135 votos por longitud, 22319229 máscaras de banda, 5398 prefijos de 66 cifras, 39258 prefijos de longitud variable, 59859 nodos de paridades hasta un paso, 21403 hasta cuatro, 6222 clases con sus levantamientos, 437 cortes de precisión y 1109 conteos agregados. Cada fila fija la serie, fecha del lote en Santiago, índice y plazo. Se usa el atajo T con clases de igual peso dentro de cada población.

## Tabla A/B/C/D

La [ficha del 14 de diciembre](TABLA_FASE3.md) separa los censos de Tritonas, las muestras y el borde, y compara las visitas de Gatas y Ratón sobre los mismos orígenes. La vista `fase3abcd` cruza cada plazo con el primero de su serie, fecha e índice en `fase3variaciones`. Hay 7569 puntos de series `abc_*` y 6941 comparaciones incluyendo las [primeras visitas](PRIMERAS_VISITAS.md) y los [cortes hasta H=256](ESCALA_PREFIJO.md). En [el calendario del adelanto](ADELANTO_CUATRO.md#tablas-abcd-de-fase-3), `abc_cuarta_criba` y `abc_cuarta_demora` cuentan fechas y guardan i en `fase3clases.resto`. La comparación por clase con los mismos cortes se hace en `abc_escala_cuatro` hasta H=256. En [el límite físico](ROTACION_VISITA.md#tablas-abcd-de-fase-3), `abc_rotacion_visita` cuenta cada fecha de salida una vez y conserva i en el mismo campo. Allí el plazo se expresa en millonésimas del origen. Se comprobó la misma partición de las 6935 salidas al incluir el representante mínimo. En [el calendario de uno](CALENDARIO_UNO.md#tablas-abcd-de-fase-3) se usa un voto por fecha y se guarda i en `fase3clases.resto`. El plazo de `abc_calendario_uno` cuenta los pasos disponibles para fusionar después de i. El de `abc_umbral_uno` cuenta las cifras del origen para certificar la transferencia en todas las ramas de esa fecha. En [el reloj de cuatro](RELOJ_CUATRO.md#tablas-abcd-de-fase-3) también se guarda i. `abc_reloj_cuatro` cubre fechas desde 22. `abc_simultaneas` mide qué firmas empatan en las fechas de uno desde 384. `abc_coste_empate` mide el aumento del plazo mínimo en las fechas comunes. En [la transferencia al representante](CUPO_RESTO.md#tablas-abcd-de-fase-3), `abc_impares_resto` guarda 4i+modo. Las series `abc_cupo_uno`, `abc_cupo_empate` y `abc_exponente_ventana` guardan la longitud L. En [las dos fechas](FECHAS_JUNTAS.md#tablas-abcd-de-fase-3), `abc_coste_pareja` guarda h(b+1)+i para el tope b, cuatro en h y uno en i. Tanto `abc_cercania_cuatro` como `abc_reloj_pareja` conservan i. En [las visitas intermedias](INTERMEDIAS.md#tablas-abcd-de-fase-3), `abc_vueltas_cuatro` usa el índice desde cero del prefijo ordenado por resto. Tanto `abc_patrones_cuatro` como `abc_memoria_cuatro` usan la máscara de candidatos interiores con el más temprano en el bit bajo. En [el patrón con fecha de uno fija](PATRON_UNO.md#tablas-abcd-de-fase-3), `abc_patron_uno` guarda la máscara de todas las decisiones tras 85 y `abc_seis_uno` la de las seis últimas, con la primera decisión en el bit bajo. Tanto `abc_reserva_uno` como `abc_anticipacion_uno` conservan la fecha i. En [los sitios reservados](SITIOS_UNO.md#tablas-abcd-de-fase-3), `abc_patron_reserva` compara las dos interpretaciones de una máscara, `abc_sitios_uno` la usa como reserva y `abc_distancia_uno` como patrón de partida. Las series `abc_editar_uno`, `abc_ventana_uno` y `abc_mitad_uno` guardan la fecha i. En [los retornos](RETORNO_ESTRECHO.md#tablas-abcd-de-fase-3), `abc_malla_uno`, `abc_malla_cuatro` y `abc_alcance_retorno` guardan la longitud L. En `abc_brecha_retorno` se guarda el numerador de β en milésimas. En [la frecuencia de cuatro](FRECUENCIA_CUATRO.md#tablas-abcd-de-fase-3), `abc_tramo_cuatro` recupera las máscaras de `abc_patrones_cuatro`, `abc_ventana_cuatro` guarda el umbral de visitas k y `abc_pocas_cuatro` y `abc_muchas_cuatro` el numerador b de una frecuencia por 10000. En [el orden de las visitas](ORDEN_CUATRO.md#tablas-abcd-de-fase-3), `abc_orden_cuatro` y `abc_rescate_cuatro` separan las máscaras de 85 a 218 por número de visitas. `abc_pares_cuatro` codifica las elegidas interiores de 7m saltos y `abc_radio_pares` guarda m. En [visitas y pares de un origen](PAREJAS_LOCALES.md#tablas-abcd-de-fase-3), `abc_solape_pocas` y `abc_solape_muchas` mantienen los umbrales anteriores. `abc_razon_alta` y `abc_razon_baja` guardan umbrales en milésimas de P/V. `abc_razon_mascaras` guarda máscaras interiores con extremos fijos. En [el margen de los dos cortes](MARGEN_CORTES.md#tabla-abcd-de-fase-3), `abc_margen_cortes` registra L al permitir hasta siete rondas de particiones. En [el enlace de las ventanas](ENLACE_CORTES.md#tablas-abcd-de-fase-3), `abc_reparto_enlace` y `abc_tasa_enlace` varían los pasos comunes. `abc_cifras_enlace` guarda el tamaño y el bit de fase. `abc_largo_enlace`, `abc_exponente_enlace` y `abc_razon_enlace` comparan longitudes, hipótesis sobre h y umbrales de pares. En las [ventanas interiores](VENTANAS_INTERIORES.md#tablas-abcd-de-fase-3), `abc_entrada_interior` guarda el identificador de estado, `abc_cargo_interior` el cargo, `abc_tasa_interior` y `abc_fase_interior` la tasa. `abc_reparto_interior`, `abc_largo_interior` y `abc_exponente_interior` guardan la cuota, L y la hipótesis de h respectivamente. `abc_tramo_interior` registra L mod 2500. La letra C en el cruce es la **unión inicial**. El campo `copa` de un punto mide sólo la regla adicional, incluidos sus solapamientos.

```sql
SELECT indice, inicial, plazo, total, A, B, C, D,
       quedan_inicial, quedan_final, cambio
FROM fase3abcd WHERE serie='abc_tritonas' AND indice=26 ORDER BY plazo;

SELECT antes, despues, cantidad, primero
FROM fase3movimientos
WHERE serie='abc_tritonas' AND indice=26 AND plazo=30 AND antes<>despues
ORDER BY antes,despues;
```

En el lector se puede usar `python3 -B depuracion/zorro20261213/consultar.py --abcd --serie abc_tritonas --indice 26`. Para los otros cruces usar `abc_empates`, `abc_firmas`, `abc_herencia`, `abc_borde`, `abc_borde_tritonas`, `abc_visitas`, `abc_cuatro`, `abc_prefijo`, `abc_afines_uno`, `abc_margen_uno`, `abc_margen_cuatro`, `abc_afines` o `abc_forma`. Las muestras de 2048 sitios sólo se consultan como `abc_tritonas_muestra` y `abc_empates_muestra`.

En [el lugar del corte largo](ITINERARIOS.md#tablas-abcd-de-fase-3), `abc_cola_itinerario`, `abc_fase_itinerario` y `abc_pasos_itinerario` conservan los dos votos para cada L entero. En `fase3longitudes` los caracteres de `codigos` se leen desde `primero` de uno en uno hasta completar `total`, en bloques de hasta 3968. Los códigos 0, 1, 2 y 3 significan ninguna, sólo fórmula, sólo segunda regla y ambas. El [lote de longitudes](longitudes_itinerarios_20261214.jsonl) guarda los bytes comprimidos y su huella. La serie `abc_resto_itinerario` usa el resto de L módulo 2500 en `fase3clases`.

Para [una fase común](FASE_CONSTANTE.md#tablas-abcd-de-fase-3), `abc_enlace_constante` y `abc_margen_constante` vuelven a recorrer las 476131 longitudes. El [lote de decisiones](longitudes_fase_constante_20261214.jsonl) se descomprime en `fase3longitudes`. La serie `abc_resto_constante` compara la cobertura de los restos en `fase3clases`.

En [las continuaciones](CONTINUACIONES.md#tablas-abcd-de-fase-3), `abc_sitios_continuacion` y `abc_margen_continuacion` guardan los [votos de longitud](longitudes_continuaciones_20261214.jsonl) en `fase3longitudes`. Las series `abc_minimo_continuacion` y `abc_resto_continuacion` miden la exclusión por tamaño y la cobertura de los restos en `fase3clases`. Los [testigos de las 6652 ventanas](testigos_continuaciones_20261214.jsonl) dan las distancias antes de decidir los votos.

En [la terna terminal](TERMINAL.md#abcd-en-las-908-longitudes), `abc_terminal_dos` y `abc_terminal_sitios` comparan 908 longitudes L guardadas en `fase3clases.resto`. El plazo codifica altura, resto y terna con 0, 1 y 2. Las [661 ventanas](testigos_terminal_20261215.jsonl) se distinguen de la [comprobación posterior](segunda_ventana_20261215.jsonl).

En [los ocho vecinos](SALIDA_OCHO.md#qué-gana-la-copa), `abc_vecinos` conserva en `fase3clases.resto` el padre módulo 589824, incluso cuando se abre una subclase. El plazo es k, desde 1 hasta 8. En `fase3conteos`, `cruce_salida` compara el corte binario h con el ensayo de 21 pasos tras la racha. El denominador es 6800·2²⁸. No representa una enumeración hasta ese entero.

```sql
SELECT plazo, total, formula, copa, ambas, ganancia, huecos
FROM fase3conteos WHERE serie='cruce_salida' ORDER BY plazo;
```

En [el primer corte directo](CORTE_EXACTO.md#distribución-de-la-espera), `abc_espera29` conserva el índice del padre módulo 589824 en `indice` y el parámetro de su progresión módulo 512 en `resto`. El plazo L cuenta pasos desde 154. El indicador `copa` dice que la terna ya basta y `formula` que F alcanza su primera fecha o una posterior.

Los censos completos de las cuatro primeras series de Tritonas reutilizan la misma máscara por x y K en `fase3bandas`. Los enteros avanzan de doce en doce desde `primero`. El código es el valor Unicode del carácter menos 65. Las marcas 1, 2, 4, 8 y 16 significan adelanto en h, empate libre en h, firma repetida en K, Corto en K y recorte h<K. Para la herencia se consulta también el código en K=H. Las cuatro series iniciales del quinto paso conservan sus multiplicidades en `fase3prefijos`. Las seis series de [plazos de fusión](PLAZOS_FUSION.md) y las tres físicas que varían el corte desde 26 usan `fase3ramas`. Las tres series de [escala](ESCALA_PREFIJO.md) usan `fase3arbol`. El cambio de origen se guarda en `fase3elevaciones`. Las [firmas del quinto paso](ADELANTO_QUINTO.md) se leen en `fase3firmas` y la precisión ternaria en `fase3prefijos`. Las demás series nuevas se despliegan en `fase3clases`.

En `fase3ramas` cada resto identifica una clase módulo 2^uno. Su peso cuenta las continuaciones a la primera fusión H. Dos prefijos de un mismo H no se solapan. Las columnas uno, tres, cuatro, cinco y doce miden la primera fecha con ese presupuesto máximo. La marca vale H−4 y la demora H−41. Los campos `f1,f3,f4,f5,f15` proceden del [cálculo físico con j≤i](fisicas_20261214.jsonl), agrupado por H y vector de fechas. Las series `abc_fisica_tres` y `abc_fisica_quince` comparan uno frente a tres y cinco frente a quince. En `abc_fisica_cuatro` se contrasta la visita afín con la física para J=4.

En `fase3arbol` los [subárboles iguales](escala_20261214.jsonl) se comparten dentro de cada H. Las series `abc_escala_cuatro`, `abc_escala_cinco` y `abc_escala_quince` comparan los presupuestos 1/4, 4/5 y 1/15 con j≤i. Cada hoja pesa sus caminos de entrada por sus sufijos. Para esas tres series, `primero` en `fase3movimientos` es el resto del primer prefijo terminal en orden lexicográfico de paridades, con par antes de impar. Ese orden puede diferir del numérico.

Desde la raíz se puede ejecutar `python3 -B depuracion/zorro20261213/consultar.py --serie abc_escala_cinco --indice 256 --plazo 195 --detalle`. El lector da un testigo por hoja con toda su masa. Con `--resto R` se sigue un único prefijo y se cuentan sólo sus sufijos. Conviene comparar los conteos dentro de cada H y plazo. Sumar los totales de todos los plazos vuelve a contar los mismos orígenes y puede desbordar el entero de 64 bits de SQLite. Incluso en una sola fila para H=256, sumar `formula+copa` antes de descontar la intersección puede pasar a punto flotante. Para contar la unión con enteros usa `total-huecos` o `formula+ganancia`. Para comprobar la partición compara `total-formula` con `ganancia+huecos`.

En [los levantamientos](LEVANTAMIENTOS.md), `fase3elevaciones` identifica cada clase por su representante mínimo N de H cifras. El plazo s indica el origen N+s·2ᴴ. Las columnas par, modulo, salto y exacto son los primeros s suficientes para cada regla. Las series `abc_elevacion`, `abc_salto` y `abc_umbral` comparan parejas consecutivas de reglas. Para mostrar los 368 casos que aún requieren el umbral, ejecutar desde la raíz `python3 -B depuracion/zorro20261213/consultar.py --serie abc_salto --indice 164 --plazo 0 --detalle` y seleccionar las filas «pendiente».

En `fase3firmas`, cada hoja de [la proyección](firmas_20261214.jsonl) registra las primeras fechas de cuatro pasos, de cuatro pasos o la firma 4070, y de cinco pasos. Las series `abc_quinto_4070`, `abc_quinto_4232` y `abc_quinto_total` comparan respectivamente las dos primeras fechas, las dos últimas y las de los extremos. La masa de cada hoja se calcula como en `fase3arbol`. El resto terminal se expresa en tantas cifras binarias como el campo cuatro. Para seguir un ejemplo usar `python3 -B depuracion/zorro20261213/consultar.py --abcd --serie abc_quinto_4232 --indice 164`.

En `abc_quinto_cifras` se usa el aviso de tres cifras ternarias como regla adicional. Aquí **ganancia cuenta falsos positivos**. Para contar orígenes que todavía carecen de visita usar `total-formula`. La columna `huecos` cuenta cuántos siguen sin aviso. Las dos cifras aparecen juntas en [la comparación de precisión](ADELANTO_QUINTO.md#abcd-al-suprimir-una-cifra).

Las tres series `abc_libre_*` usan [un período ternario completo](capas_20261214.jsonl) de la progresión n=6190647521217374363920795327483+2¹⁰⁷t. El resto almacenado es t. La precisión de SQLite cuenta cifras **binarias de t**. Los módulos ternarios de la prueba se describen en la [ficha](PRIMERAS_VISITAS.md). El [lote de ocho testigos](optimo_20261214.jsonl) usa en cambio los enteros físicos completos.

```sql
SELECT indice, sum(cantidad), max(uno), max(cuatro), max(doce),
       sum(cantidad*(uno=marca))
FROM fase3ramas GROUP BY indice ORDER BY indice;

SELECT inicial, plazo, A, B, C, D, quedan_inicial, quedan_final
FROM fase3abcd WHERE serie='abc_plazos_cuatro' AND indice=164 ORDER BY plazo;
```

```sql
SELECT plazo, unicode(substr(codigos,1+(74055680-primero)/12,1))-65 AS mascara
FROM fase3bandas
WHERE indice=26 AND 74055680>=primero AND 74055680<primero+12*total
ORDER BY plazo;
```

Los resultados 11, 11, 3 muestran una pérdida de Corto sin pérdida de adelanto ni de empate.

En [un quinto paso](CINCO_PASOS.md), `abc_uno_cuatro`, `abc_cinco`, `abc_cinco_forma` y `abc_cinco_doce` comparan los presupuestos y la forma explícita. Cada fila de [la proyección](cinco_20261214.jsonl) representa todas las clases que tienen ese mismo prefijo de 66 cifras. Los campos de fecha de visita valen 67 cuando no hubo acierto hasta el corte 66. El menor testigo de un movimiento es aquí el menor resto de 66 cifras. Para contar clases se suma `cantidad`.

```sql
SELECT indice, sum(cantidad) AS total,
       sum(cantidad*(cuatro>66)) AS faltan_cuatro,
       sum(cantidad*(cinco>66)) AS faltan_cinco
FROM fase3prefijos GROUP BY indice ORDER BY indice;
```

Las series `abc_tardias`, `abc_tardias_tres` y `abc_tardias_cinco` conservan en [otro lote](tardias_20261214.jsonl) el seguimiento de las 51 clases con H=126 y `cuatro=67` en la proyección. La condición de selección permanece fija en el corte 66. En `fase3clases` se registra el origen de 126 cifras, en `fase3prefijos` su resto de 66 cifras.

En [tamaño de la visitante](TAMANO_VISITANTE.md#tablas-abcd-de-fase-3), `abc_tamano_cuatro` y `abc_tamano_cinco` fijan la primera visita de J=4 o de J=5. El campo `plazo` mide diezmilésimas del origen. El código reconstruye ambos árboles a partir de `fase3firmas`, conserva la multiplicidad de cada camino y vuelve a calcular las cifras necesarias para cada límite. La primera fila de cada comparación usa 7500.

## Consulta desde la terminal

Desde la raíz se puede usar el [lector](consultar.py), que abre la base en modo de sólo lectura.

```bash
python3 -B depuracion/zorro20261213/consultar.py --series
python3 -B depuracion/zorro20261213/consultar.py --supera-uno --huecos
python3 -B depuracion/zorro20261213/consultar.py --serie tres_cimas --indice 23 --plazo 9 --detalle
python3 -B depuracion/zorro20261213/consultar.py --serie tres_cimas --plazo 9 --resto 324
```

La última consulta busca ocasiones en que ese resto quedó pendiente. Para seguirlo al abrir otra cifra hay que consultar sus dos hijos. El resto 324 módulo 512 se divide en 324 y 836 módulo 1024.

Para comparar las dos reglas de [Ratón y Leonas](QUINCE_MENOS.md) en los pasos 16, 17 y 18 se ejecuta lo siguiente.

```bash
python3 -B depuracion/zorro20261213/consultar.py --serie raton_dos
python3 -B depuracion/zorro20261213/consultar.py --serie raton_dos_uno
```

En [Tritonas y Leonas](INTERCAMBIOS.md) se puede buscar el primer plazo en que una fusión aporta un caso sin descenso del argumento de inducción. Ambas series dan 13 con el tercer lote.

```sql
SELECT serie, fecha, MIN(plazo) AS primera_ganancia
FROM fase3variaciones
WHERE serie IN ('intercambio_6','intercambio_7') AND ganancia>0
GROUP BY serie, fecha;
```

## Cuando intervienen dos bases

Para los [órdenes de Tritonas](ORDEN.md), `orden_6` y `orden_7` separan los casos por k=v₃(x+1). Cada índice de 1 a 8 da el valor exacto. El 9 agrupa k≥9, pues entonces el criterio ya no cambia. Son cortes condicionados. Para reunir las capas a plazo fijo se ponderan los índices k<9 por 2·3^(8−k) y el último por 1, con denominador 6561. Los pesos de las dos series en la unión son 2/3 y 1/3.

```bash
python3 -B depuracion/zorro20261213/consultar.py --serie orden_6 --indice 7 --plazo 11
python3 -B depuracion/zorro20261213/consultar.py --precision --plazo 11 --ternarias 9
```

En [la selección conjunta](PRECISION.md) se pueden sumar los conteos de ambas filas porque son disjuntas y comparten módulo. La siguiente consulta devuelve los 96 cortes. La primera fila tiene 41 clases cuya inclusión está decidida y 114 que admiten las dos respuestas.

```sql
SELECT fecha, bits, ternarias, sum(total) AS total, sum(descenso) AS descenso,
       sum(descartada) AS descartadas, sum(seleccion) AS incluidas,
       sum(solo_binaria) AS falta_dos, sum(solo_ternaria) AS falta_tres,
       sum(ambas) AS faltan_ambas, sum(indecisas) AS indecisas
FROM fase3precision
WHERE serie IN ('orden_6','orden_7')
GROUP BY fecha, bits, ternarias
ORDER BY fecha, bits, ternarias;
```

## Ver qué cambia cuando la regla se afina

En [la tercera fila](RUPTURA.md) las series `doble_6`, `doble_7` y `doble_11` se suman sólo entre sí a igual h,J. El [lote binario](ruptura_20261213.jsonl) fija min(k,10) y orígenes admitidos. La regla F sólo depende de la capa y de los bits. Para recuperar los conteos de descenso sobre **todas** las unidades de [precisión mixta](doble_20261213.jsonl) se pondera cada resto de capa k<10 por 2·3^(J−k−1) y el último por 3^(J−10). Las filas pesan 32/49, 16/49 y 1/49 en la unión.

[El ensayo de las hojas](HOJAS.md) tiene cuatro [series de precisión](hojas_20261213.jsonl) adicionales. Cada una ya representa toda la unión. La referencia exacta se recupera sumando las tres filas de la segunda marca. Esta consulta compara la regla media con la exacta. En h=16 y J=13 da 229 indecisas más y 18172 posibles menos.

```sql
WITH exacta AS (
  SELECT fecha,bits,ternarias,sum(total) AS n,sum(indecisas) AS u,
         sum(seleccion+indecisas) AS posibles
  FROM fase3precision
  WHERE serie IN ('doble_6','doble_7','doble_11')
  GROUP BY fecha,bits,ternarias
)
SELECT e.bits,e.ternarias,e.n,e.u-m.indecisas AS cambio_indecisas,
       e.posibles-m.seleccion-m.indecisas AS cambio_posibles
FROM exacta e JOIN fase3precision m USING(fecha,bits,ternarias)
WHERE m.serie='hojas_media' AND e.n=m.total AND e.ternarias=13
ORDER BY e.bits;
```

El [lote de Gatas](vigentes_20261213.jsonl) compara dos órdenes a plazos y pesos iguales. En [las agrupadas y las repartidas](VIGENTES.md) F y C son controles de pendientes. Para pedir ambos a la vez consultar `ambas`, pues la cobertura de la vista mide la unión. Las dos series pueden compartir una receta en K=1.

```sql
SELECT serie,indice,plazo,total,formula,copa,ambas
FROM fase3variaciones
WHERE serie IN ('gatas_agrupadas','gatas_repartidas')
ORDER BY indice,serie;
```

## Cajas, tramos y palabras

[Las cajas](CAJAS.md) conservan [quince etiquetas](cajas_20261213.jsonl) por cada escalón y plazo. La etiqueta es el menor representante de la receta, escrito en un campo común de 90 bits. Cada receta llega por primera vez a su propio plazo h≤90. Las clases son disjuntas por su primera llegada y por sus restos a igual h. La precisión en esta serie distingue **los representantes registrados**. Las recetas tienen el mismo peso aunque sus módulos originales difieran.

[Los empalmes](EMPALMES.md) usan el plazo H como exponente del módulo. El [lote individual](empalmes_20261213.jsonl) permite ver todas las posiciones de una o dos letras U para las cuatro salidas. Los [conteos de permutaciones](permutaciones_20261213.jsonl) llegan hasta catorce U con la salida de 85. Se comparan en los dos plazos comunes. En [los diez huecos](PERMUTACIONES.md) se reconstruyen las palabras sin almacenar toda la población.

~~~bash
python3 -B depuracion/zorro20261213/consultar.py --serie cajas --indice 5 --plazo 40 --detalle
python3 -B depuracion/zorro20261213/consultar.py --serie empalmes --plazo 1225
python3 -B depuracion/zorro20261213/consultar.py --conteos --supera-uno --huecos
~~~

La primera fila de la consulta siguiente da b=9, plazo 4620 y diez huecos. El filtro compara enteros, incluso cuando la diferencia es demasiado pequeña para distinguirla en un cociente redondeado.

```sql
SELECT indice, plazo, total, formula, copa, ambas, ganancia, huecos
FROM fase3conteos
WHERE serie='permutaciones' AND fecha='2026-12-13'
  AND formula>total-copa AND huecos>0
ORDER BY indice;
```

[El coste de permitir 00](COSTE.md) añade [ocho recetas](coste_20261213.jsonl) con igual peso y etiquetas de 61 bits. F y la condición sobre |c| se acumulan hasta la llegada de cada receta. Las columnas de precisión conciernen a los ocho representantes. Esta consulta muestra el primer cruce positivo a C=20 entre las siete cotas del tablero.

```sql
SELECT indice, total, formula, copa, ambas, huecos
FROM fase3variaciones
WHERE serie='coste' AND fecha='2026-12-13' AND plazo=61
ORDER BY indice;
```

## Medir en el mismo estado y en la misma fecha

El [lote de distancia siete](siete_20261214.jsonl) compara dos prefijos que llegan al mismo estado con una diferencia de once pasos. Los índices 20 y 29 identifican las cajas y sus presupuestos. Las series `siete_16` y `siete_18` cambian el techo de ambas pendientes, manteniendo la condición inferior F y la población de palabras. Son conteos exactos en [el grafo de las continuaciones](SIETE.md). Se cuentan las palabras que llegan con el prefijo ya fijado, incluidas las que pierden F.

A igual h se comparan las mismas continuaciones. A igual H se ven las [ternas de plazos](TERNAS.md). En H=61,62,63 hay una clase por fecha en 20 y 24 por fecha en 29. La siguiente consulta pone ambas familias en reloj total.

```sql
SELECT indice AS caja, plazo AS h,
       plazo + CASE indice WHEN 20 THEN 27 ELSE 16 END AS reloj_total,
       total, formula, copa, ambas
FROM fase3conteos
WHERE serie='siete_18' AND fecha='2026-12-14' AND ambas>0
ORDER BY reloj_total, caja;
```

Para comparar palabras al mismo h se puede usar el lector.

~~~bash
python3 -B depuracion/zorro20261213/consultar.py --conteos --serie siete_18 --plazo 100
~~~

En [visitas y picos](FINAL_VECINAS.md) el índice H fija el primer encuentro y el plazo i recorre de 0 a H. En `fase3conteos` elegir `picos_vecinas`. Para H=107 e i=35, 5921 clases tienen visita, 172 alcanzaron su pico y 86 cumplen ambas condiciones. Quedan 70 sin ninguna. Los 278 cortes comparten [un lote](picos_20261214.jsonl).

```sql
SELECT indice AS H, plazo AS i, total, formula, copa, ambas, ganancia, huecos
FROM fase3conteos
WHERE serie='picos_vecinas' AND indice=107 AND plazo IN (28,35,54,66,100)
ORDER BY plazo;
```

## Campos y significado

| Objeto | Contenido |
|---|---|
| `fase3series` | Familia, clave estable de la afirmación de referencia, significado del índice, dominio, unidad del reloj, reglas F y C, evidencia. |
| `fase3variaciones` | Serie, fecha ISO, índice, plazo, exponente del módulo binario, total de clases, conteos de fórmula, copa y ambas. Ganancia y huecos se derivan de esos enteros. |
| `fase3clases` | Clave del punto, resto, indicador de F e indicador de C. El resto se guarda en texto decimal canónico para conservar incluso los de 1225 bits. Orden numérico por `length(resto),resto`. |
| `fase3abcd` | A y B son las dos medidas de F. C y D son las dos uniones. Se incluye (D−B)−(C−A), las preguntas restantes y las dos coberturas. |
| `fase3movimientos` | Para cada pareja de cortes, cantidad y primer testigo por transición entre 0 ninguna, 1 sólo F, 2 sólo copa y 3 ambas. |
| `fase3bandas` | Hasta 3968 máscaras en un bloque de la progresión de paso 12. |
| `fase3ramas` | Resto hasta la primera visita de un paso, cantidad de continuaciones y fechas físicas y afines por presupuesto. |
| `fase3prefijos` | Resto de 66 cifras, continuaciones, primeras fechas por presupuesto, forma de diferencia seis y aviso de tres cifras. |
| `fase3arbol` | Nodos y sufijos hasta la primera visita de un paso. Primer testigo en orden lexicográfico de paridades. |
| `fase3firmas` | Nodos y sufijos hasta la primera visita de cuatro pasos. Mismo orden de testigos que en fase3arbol. |
| `fase3elevaciones` | Representante mínimo de H cifras y primera elevación suficiente bajo cuatro reglas. |
| `fase3precision` | Por serie, fecha y cifras de dos y tres. Conteos disjuntos de descenso, descarte adicional, inclusión decidida y tres tipos de incertidumbre. Aquí `ambas` cuenta los restos que requieren información de las dos bases. |
| `fase3conteos` | Conteos enteros de total, fórmula, copa e intersección. Se generan ganancia y huecos. No se atribuyen restos ni precisiones a los agregados. |
| `fase3tablero` | Vista para ordenar por fracciones F y C, suma, cobertura y diferencia respecto a la independencia. Los cocientes de la vista son aproximaciones en punto flotante. El lector reconstruye las fracciones con enteros. |

`formula` y `copa` incluyen la intersección en la tabla de variaciones. `ganancia=copa−ambas`, `huecos=total−formula−copa+ambas`. Las columnas `bits_formula`, `bits_copa` y `bits_union` miden la menor profundidad binaria que decide el evento dentro de la población registrada. Se cuentan posiciones desde el bit menos significativo, incluidas las fijas. Si la respuesta es constante, la profundidad es cero. En la [quinta salida](QUINTA_SALIDA.md) se informan además cifras libres descontando el bit de paridad ya conocido.

El primer lote compara la quinta salida con una visita y con dos, [las tres cimas](TRES_CIMAS.md) y [dos reinicios](REINICIOS.md). En los dos primeros paneles se mide la admisión de una rama por la regla declarada. En tres cimas se exige éxito en ambos hijos. En reinicios se pregunta por la reutilización de un par al segundo paso. Comparar resultados requiere conservar sus denominadores y sus definiciones. Una misma clase puede aparecer a varios plazos y en series distintas.

## Consultas SQL sobre afirmaciones.db

Variaciones con suma superior a uno que todavía dejan huecos, ordenadas por la suma.

```sql
SELECT serie, fecha, indice, plazo, total, formula, copa, ambas, ganancia, huecos, suma
FROM fase3tablero
WHERE formula > total - copa AND huecos > 0
ORDER BY suma DESC, serie, indice, plazo;
```

Restos que se pierden entre dos vueltas consecutivas con el mismo plazo.

```sql
SELECT a.indice, b.indice, a.plazo, a.resto
FROM fase3clases AS a JOIN fase3clases AS b
  ON a.serie=b.serie AND a.fecha=b.fecha AND a.plazo=b.plazo
 AND a.resto=b.resto AND b.indice=a.indice+1
WHERE a.serie='tres_cimas' AND a.plazo=9
  AND a.formula+a.copa>0 AND b.formula+b.copa=0
ORDER BY a.indice, length(a.resto), a.resto;
```

El segundo lote permite buscar qué hijos nuevos aparecen al añadir C₁ a la misma profundidad. La columna heredada se calcula cruzando con el corte anterior de la serie completa. Esta consulta convierte restos a enteros porque las dos series sólo usan hasta 18 bits. Para restos de más de 63 bits conviene calcular el padre en Python.

```sql
SELECT a.plazo, a.resto, (p.formula+p.copa>0) AS heredada
FROM fase3clases a
JOIN fase3clases b USING(fecha,indice,plazo,resto)
JOIN fase3clases p ON p.serie=b.serie AND p.fecha=b.fecha AND p.indice=b.indice
 AND p.plazo=b.plazo-1
 AND p.resto=CAST((CAST(b.resto AS INTEGER) % (1 << p.plazo)) AS TEXT)
WHERE a.serie='raton_dos' AND b.serie='raton_dos_uno'
 AND a.formula+a.copa=0 AND b.copa=1
ORDER BY a.plazo,length(a.resto),a.resto;
```

El 13 de diciembre da ocho filas, tres a plazo 17 y cinco a plazo 18. Sólo 244735 a plazo 18 tiene `heredada=0`.

Para enlazar un registro con su enunciado se usa `fase3tablero.clave` en `claves_actuales.clave` y después `claves_actuales.afirmacion_id=afirmaciones.id`. Una serie puede estar apoyada en un teorema y contener sólo mediciones finitas.

## Conservar las observaciones

El [generador](../../guardarafirmaciones.py) crea estas tablas en la misma escritura atómica que las afirmaciones. Usa [el registro](../coherencia20260913/registro.json) y [el módulo de lectura](variaciones.py). Las tablas estrictas requieren SQLite 3.37 o posterior. El archivo generado se sustituye al regenerar. La fuente duradera de cada lote es el JSONL versionado.

Para agregar una medición, conservar las filas previas y añadir el lote a `series.json`. Declarar una serie distinta si cambia el dominio, la ley o una regla. Cada línea ordinaria de clases incluye `serie, fecha, indice, plazo, bits, total` y cuatro listas disjuntas de restos enteros llamados `ninguna, formula, copa, ambas`. En el JSONL las dos listas centrales contienen éxitos exclusivos. La carga valida la partición, calcula totales y precisiones y enlaza las claves. Los cálculos del [primer lote](capturar_20261213.py) se pueden repetir sin reejecutar censos antiguos.

```bash
python3 -B guardarafirmaciones.py
python3 -B depuracion/zorro20261213/verificar_variaciones.py
python3 -B depuracion/coherencia20260913/verificar_registro.py
```

La entrada `bandas` de [series.json](series.json) señala [el lote compacto](bandas_20261214.jsonl). Cada línea guarda la fecha, H, primer sitio, cantidad, SHA-256 y el flujo de tres bytes por x en orden H, H+1, H+4, comprimido con zlib y codificado en base64. El [lector de bandas](abcd.py) deriva las particiones y rechaza datos truncados o alterados. [Muestras](muestras_20261214.jsonl), [borde](borde_20261214.jsonl) y [visitas](visitas_20261214.jsonl) usan el formato ordinario.

Para añadir conteos sin restos, declarar el lote en `conteos` y proporcionar `serie, fecha, indice, plazo, total, formula, copa, ambas`. Aquí ambos totales marginales incluyen la intersección. Cada entero debe caber en 63 bits sin signo.

Para añadir un corte de precisión, registrar su JSONL en la lista `precision` de `series.json`. El [cálculo por capas](control_precision.py) obtiene los conteos exactos incluso cuando no se almacenan todos los restos individuales del módulo mixto.

Al cambiar la base hay que [regenerar el mapa y su auditoría](../mapa20261011/LEEME.md#fuente-y-regeneración). El verificador de variaciones coteja los lotes, cruces y precisiones con SQLite mediante `--solo-base`. La ejecución completa regenera también los nueve lotes iniciales de clases, los tres de precisión y los tres de conteos. Las [instrucciones de reproducción](TABLA_FASE3.md#reproducción-y-alcance) separan los censos del día. No toca la captura de conversaciones.

En [las primeras ternas](COPA_17.md), `abc_copa17` conserva W módulo 131072 en `indice`, el padre en `resto` y los pasos tras salir en `plazo`. La fórmula es F y la copa exige simultáneamente ambos lados. Son 27 200 votos.

En [el borde de los bloques](BLOQUES_SIN_TOPE.md#la-frontera-s0), `abc_bloques` guarda en `indice` los cinco bloques impuestos con s=0 y en `plazo` los pasos leídos desde 16. La población son los mismos 6800 padres a lo largo de los cuatro cortes. Se guardan 27 200 votos.

En [PP tras una racha inicial](PRIMERA_RUPTURA.md#conteo-exacto-en-los-padres), `abc_ruptura` conserva en índice el número de impares desde 16 y en plazo los pasos desde ese corte. Se comparan s+1 y s+2 en s=1,2,3,7. Los [54 400 votos](clases_ruptura_20261215.jsonl) identifican cada padre por su resto.

En [los diez cruces por distancia](DESPLAZADOS.md#resultado-en-los-diez-cruces), `cruce_desplazados` reúne en `fase3conteos` la cobertura previa y las reuniones desde el corte 16. La unidad es 1/(6800·2^(20+L)) para un plazo de reunión L en el índice. El campo plazo codifica el radio máximo. Se conservan los [51 566 testigos](desplazados_20261215.jsonl).

En [el cruce de radios mínimos](COPA_RADIOS.md), `cruce_radios` registra en `fase3conteos` la unión anterior y la ganancia disjunta al usar un visitante por padre, con los pasos desde el corte 16 en el índice. El denominador común es 6800·2⁴¹.

En [el plazo de enlace previo](ENLACE_PREVIO.md), `plazos_adelanto` registra en `fase3conteos` los 6800 padres al variar el corte H de 16 a 50. El plazo 8 identifica la primera regla por sus ocho niveles disponibles. La segunda admite cualquier visitante directo. El conteo indica en cuántos padres hay alguna progresión, sin estimar la densidad de esas progresiones.

En `fase3conteos`, [cruce_en_pie](FRACCION_EN_PIE.md) compara las visitas hasta H−1 y hasta H. [cruce_un_paso](VEINTIOCHO_UN_PASO.md) contrasta la visita de un paso en alguna fecha hasta H con cualquier F hasta H. Se filtra por todas las pendientes del mismo origen hasta H antes de medir las dos reglas.

En `fase3conteos`, [reloj_minimo](RELOJ_MINIMO.md) usa como índice el tope del reloj del menor hasta la fecha 25. En [prefijos_pip](PREFIJOS_PIP.md) el índice agrupa cinco salidas por cada uno de los tipos F, C e I. Las escalas y las poblaciones de las dos series son distintas.

En [tercera_pip](CUATRO_ENTRADAS_PIP.md) se mide la primera visita en cada palabra con algún acierto dentro de cuatro pasos tras PI. En `fase3conteos` se suma fórmula menos ambas. Los totales por palabra se superponen.

[niveles_pip](CRUCE_NIVELES_PIP.md) usa fórmula para la izquierda y copa para la derecha. Sumar fórmula y copa menos ambas y dividir por 6800·2⁴¹ da el aumento de la cobertura en los padres.

[minimos_extremos](MINIMOS_EXTREMOS.md) guarda las 55 parejas candidatas y seis cruces por resto y fecha. [treinta_calendarios](TREINTA_CALENDARIOS.md) agrupa las masas por resto con un plazo variable. La suma de copa menos ambas es el aumento en unidades de 1/(6800·2⁴¹).

[enlaces_posteriores](ENLACES_POSTERIORES.md) guarda seis conteos al paso H entre 25 y 30. La columna formula cuenta enlaces hasta 25 y copa hasta H, siempre entre las clases en pie al corte H. La estratificación está en [pesos_posteriores](pesos_posteriores_20261215.jsonl).
