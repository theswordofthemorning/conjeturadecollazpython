# Comparar las variaciones en SQLite

[Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Recorrido](RECORRIDO.md) · [Base del laboratorio](../../afirmaciones.db) · [Definiciones](series.json) · [Primer lote](observaciones_20261213.jsonl) · [Cortes de Ratón](cortes_20261213.jsonl) · [Intercambios](intercambios_20261213.jsonl) · [Orden](orden_20261213.jsonl) · [Precisión](precision_20261213.jsonl)

**[Abrir la tabla dentro del mapa](../mapa20261011/MapaDependenciasComplex.html#base)**. En «Base de datos» se abre `fase3variaciones`. Elige `tres_cimas`, selecciona el campo `plazo` y escribe 9. En el índice 22 se cubren los ocho casos. En el 23 queda un hueco aunque F+C=5/4. En `fase3clases` se puede buscar el resto 324.

Las 26 series incluyen 1622 variaciones con 55967 observaciones de clases, 437 cortes de precisión y 952 conteos agregados. Cada fila fija la serie, fecha del lote en Santiago, índice y plazo. Se usa el atajo T con clases de igual peso dentro de cada población.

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
WHERE formula + copa > total AND huecos > 0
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

Para agregar una medición, conservar las filas previas y añadir el lote a `series.json`. Declarar una serie distinta si cambia el dominio, la ley o una regla. Cada línea incluye `serie, fecha, indice, plazo, bits, total` y cuatro listas disjuntas de restos enteros llamados `ninguna, formula, copa, ambas`. En el JSONL las dos listas centrales contienen éxitos exclusivos. La carga valida la partición, calcula totales y precisiones y enlaza las claves. Los cálculos del [primer lote](capturar_20261213.py) se pueden repetir sin reejecutar censos antiguos.

```bash
python3 -B guardarafirmaciones.py
python3 -B depuracion/zorro20261213/verificar_variaciones.py
python3 -B depuracion/coherencia20260913/verificar_registro.py
```

Para añadir conteos sin restos, declarar el lote en `conteos` y proporcionar `serie, fecha, indice, plazo, total, formula, copa, ambas`. Aquí ambos totales marginales incluyen la intersección. Cada entero debe caber en 63 bits sin signo.

Para añadir un corte de precisión, registrar su JSONL en la lista `precision` de `series.json`. El [cálculo por capas](control_precision.py) obtiene los conteos exactos incluso cuando no se almacenan todos los restos individuales del módulo mixto.

Al cambiar la base hay que [regenerar el mapa y su auditoría](../mapa20261011/LEEME.md#fuente-y-regeneración). El verificador de variaciones regenera los nueve lotes de clases, los tres de precisión y los tres de conteos en una carpeta temporal, coteja cada resto y calcula de otra forma la precisión de las decisiones. No toca la captura de conversaciones.
