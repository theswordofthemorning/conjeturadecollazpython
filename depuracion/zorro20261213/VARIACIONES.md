# Comparar las variaciones en SQLite

[Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Recorrido](RECORRIDO.md) · [Base del laboratorio](../../afirmaciones.db) · [Definiciones](series.json) · [Primer lote](observaciones_20261213.jsonl) · [Cortes de Ratón](cortes_20261213.jsonl) · [Intercambios](intercambios_20261213.jsonl) · [Orden](orden_20261213.jsonl) · [Precisión](precision_20261213.jsonl)

**[Abrir la tabla dentro del mapa](../mapa20261011/MapaDependenciasComplex.html#base)**. En «Base de datos» se abre `fase3variaciones`. Elige `tres_cimas`, selecciona el campo `plazo` y escribe 9. En el índice 22 se cubren los ocho casos. En el 23 queda un hueco aunque F+C=5/4. En `fase3clases` se puede buscar el resto 324.

Las 329 series incluyen 9191 variaciones con 4179344 observaciones en `fase3clases`, 40471135 votos por longitud, 22319229 máscaras de banda, 5398 prefijos de 66 cifras, 39258 prefijos de longitud variable, 59859 nodos de paridades hasta un paso, 21403 hasta cuatro, 6222 clases con sus levantamientos, 437 cortes de precisión y 2920 conteos agregados. Cada fila fija la serie, fecha del lote en Santiago, índice y plazo. Se usa el atajo T con clases de igual peso dentro de cada población.

Los [cambios de altura](cruce_cambio_altura_20261217.jsonl) y [puentes](cruce_puentes_altura_20261217.jsonl) usan `fase3conteos`. La [ficha de control](CONTROL_CAMBIO_ALTURA.md) define E, V, R, M, F y K. En las series puente_restante, puente_tardio y puente_lado se condiciona al descenso en M con fallos separados de F y R. En las demás de esos dos lotes se mantiene la población original de cada franja.

[Primer código menor](cruce_primer_codigo_20261217.jsonl) usa los 22676 mínimos iniciales en codigo_doble y sólo los 11507 pendientes de la ampliación conjunta en codigo_triple, codigo_largo y codigo_antes. Los plazos son los de la [ficha](PRIMER_CODIGO.md).

Las cinco series de [orientación](cruce_orientacion_20261217.jsonl) se condicionan a los 10125 descensos con M. Se usa el selector P, D, R, V salvo en sentido_prioridad, donde R va primero. Se compara el [coste de los dos recorridos](ORIENTACION_ALTURA.md) con el mínimo en lados nuevos.

El [cruce del grafo](cruce_grafo_20261216.jsonl) conserva en fase3conteos dos poblaciones del [mismo cálculo](GRAFO_ANTERIORES.md). En grafo_anteriores se cruzan conexión y doble corte de las componentes sobre la franja completa. En contactos_grafo se cruzan la falta de contacto de x y la de y sobre los pendientes. En ambas series el índice es h y el plazo es H por extremo.

En el [cruce por fechas](cruce_fechas_grafo_20261216.jsonl) se fijan los 107 524 pendientes con contacto previo sólo en x para h=20 y H=24. Para cada plazo hasta 34 las series fecha_contacto_y y fecha_opuesto_y cruzan la [decisión del grafo](FECHAS_GRAFO.md) con la presencia de contacto de y y con la exigencia adicional de corte del lado opuesto, respectivamente.

El [cruce de las inducciones](cruce_aisladas_20261216.jsonl) guarda en induccion_aisladas los dos éxitos y su intersección en las franjas h=12,16,20 a plazos 12,16,24 respectivamente. La columna formula usa la reunión de las parejas anteriores y copa usa la [llegada de ambos extremos](INDUCCION_AISLADAS.md). El cambio de hipótesis importa al interpretar el balance.

En el [cruce de visitas desde x](cruce_izquierda_20261216.jsonl), filtro_izquierda conserva fija la franja h=20. La columna formula cuenta los que evitan todos los extremos menores hasta H, para H de 0 a 20. La columna copa cuenta los 880 pendientes de [la regla simultánea](CRIBA_IZQUIERDA.md#las-siete-clases) a 24 sin apoyo en x. Las dos columnas describen condiciones de falta de enlace.

En el [cruce de los visitantes](cruce_visitante_tres_20261216.jsonl), visitante_tres parte de los 4789 índices que evitan la visita directa de x hasta 20 en h=20. Se varía la fecha J del visitante de 0 a 24. Las columnas formula y copa cuentan las [ausencias de contacto](VISITANTE_TRES.md#control-por-índice) con primer reloj fijo en 20 y 24 respectivamente. La segunda condición implica la primera.

En el [cruce de fechas de la racha](cruce_racha_interior_20261216.jsonl), racha_interior conserva los 107 524 pendientes con apoyo sólo en x y sin reunión en h=20 a plazo 24. La columna plazo indica la fecha i del sitio de y. La columna formula exige que el sitio sea 2 módulo 3. La columna copa añade las [restricciones de la racha](CORTE_DERECHA.md#fechas-que-conservan-una-primera-reunión). Las sumas sobre i cuentan fechas de consulta, con posibles repeticiones de k.

En el [cruce de salida de la racha](cruce_salida_racha_20261216.jsonl), salida_racha retoma en formula la columna copa de racha_interior. Para el mismo k y la misma fecha la nueva copa impone en s+2 los [plazos y el resto de k en el borde](SALIDA_RACHA.md#las-tres-familias). La población permanece fija. Se eliminan 13 191 pares (k,fecha) antes de evaluar las metas.

En el [cruce del tercer paso](cruce_tercero_20261216.jsonl), tercer_paso mantiene la misma población de 107 524 índices a plazo 24. La columna formula parte de las fechas restantes tras decidir s+2 y copa añade la condición de las [tres ramas](UMBRAL_TERCERO.md#las-92-filas) en s+3. Se descartan 50 555 fechas antes de consultar las clases.

En el [cruce de huellas](cruce_huellas_20261216.jsonl), huellas_anteriores compara la cobertura anterior con la de [huellas](INDUCCION_HUELLAS.md) sobre todos los índices de cada franja. En destinos_huellas cada voto corresponde a un lado sin apoyo de una pareja pendiente. La columna formula cuenta primeras visitas que eligen un extremo y. La columna copa cuenta destinos que también son lados sin apoyo de parejas pendientes de la misma franja. Los plazos son 12, 16, 24 y 24 para h=12, 16, 20 y 21.

El [cruce de los enlaces](cruce_enlaces_20261216.jsonl) usa los pendientes de la regla de huellas. En borde_huellas se cruzan las parejas con visita en [H+4 o H+5](BORDE_HUELLAS.md) y aquellas que quedan cubiertas al añadir esas visitas. En peso_interior, por lado sin apoyo, se cruza el [peso admisible](PESO_INTERIOR.md) con la llegada a un inicio de la misma franja. Se conserva el destino de menor índice en caso de empate.

El [cruce de diecisiete duraciones](cruce_nueve_20261216.jsonl) considera ambos lados de cada índice de h=20 a 26 con H=⌊6h/5⌋. En duraciones_enlace se exige al menos un enlace en la [lista de fechas](NUEVE_ENLACES.md). En dos_duraciones_enlace se exigen dos seguidos. La columna formula exige primeras visitas, la columna copa permite todas las visitas. Ambas mantienen la franja y el mínimo H+4 por tramo.

Los [planes de ocho](cruce_ocho_20261216.jsonl) cuentan listas ordenadas admisibles por peso y tiempo. Se cruza la presencia de 35 y de 46 y, por separado, el uso de 46 al principio y al final. El [recuento de prefijos reales](OCHO_ENLACES.md#recuento-de-prefijos) tiene otra unidad.

El [cuarto paso tras la racha](cruce_cuarto_20261216.jsonl) compara índices con entrada y con primera fecha en s+4. El segundo cruce condiciona a una entrada y compara 12 módulo 16 con la primera fecha. En ambas franjas se usa j≤24.

El [cruce de sincronía](cruce_sincronia_doble_20261216.jsonl) usa tres poblaciones. Compara las dos clases de reunión entre los dobles, los pendientes antes y después de añadir cinco fechas en toda la franja y las dos primeras prolongaciones entre los lados pendientes finales. H=24 y H=25 en h=21 vuelven a medir los mismos índices.

El [cruce de las fechas 14 y 15](cruce_quince_doble_20261216.jsonl) cuenta primero residuos en las tres clases de x e igualdades en la fecha indicada. La última fila cuenta índices menores que 12 253 269 cuyas huellas tocan la izquierda o la derecha de ese testigo con H=27. Los [341 certificados de apoyo](testigos_quince_20261216.txt) usan el plazo propio de cada candidato.

El [cruce de los levantamientos](cruce_levantamiento_20261216.jsonl) cuenta una vez cada valor de la unión de las dos huellas. Las columnas indican pertenencia a la izquierda y a la derecha. Las filas de K=12 253 269 en H=39 y H=40 están anidadas. La tercera corresponde a K+275·2⁴¹ con su H=58. La [ausencia de apoyo](LEVANTAMIENTO_QUINCE.md#dos-comprobaciones-finitas) se comprueba aparte.

El [cruce de peso](cruce_peso_20261216.jsonl) reúne tres poblaciones. `dos_ramas_peso` cuenta clases binarias según las señales hasta d+1 en las dos paridades posibles. La intersección da la garantía uniforme. Los [380 niveles completos](ramas_peso_20261216.txt) incluyen enteros mayores que los de la base. `plazo_clase_peso` compara los plazos h y H en índices reales de la progresión. `huellas_clase_peso` compara la salida por visita o corte con el apoyo por huellas en la misma pareja al mismo plazo.

En [mínimos de prefijo](cruce_ventanas_20261216.jsonl), `minimos_ventanas` cuenta cada m retenido una vez por frontera de la [tabla de seis bases](VENTANAS_HUELLA.md#dos-controles-de-las-fronteras). El índice es la base y el plazo es el del desplazado. Se cruza la pertenencia directa de m al objetivo con alcanzarlo mediante la huella de plazo cero. Los orígenes anteriores se buscan después de este recuento.

En [bandas del origen](cruce_retorno_20261216.jsonl), `banda_retorno` toma como índice el multiplicador u de B+2¹²⁸u y como plazo el máximo común A del [contraste de visitantes](PLAZOS_RETORNO.md#contraste-externo). Se cuenta cada tupla (mínimo, fecha, peso, lado, índice anterior) en la banda amplia. Se compara el ajuste de la banda por el peso con la llegada efectiva al mínimo declarado.

En [orígenes de coste a lo sumo 8m](cruce_origenes_20261216.jsonl), `ocho_origenes` usa el máximo M=3280 como índice. Cada m positivo coprimo con 3 hasta M vota una vez por plazo J de 0 a 10. Se compara la llegada [por T](ORIGENES_RESIDUOS.md) con la [huella del visitante](ORIGENES_HUELLA.md) desde cualquiera de los dos lados del índice l con xₗ≤8m.

En [exponentes de 88](cruce_exponente_ocho_20261216.jsonl), `exponente_ocho` usa el mínimo e como índice. Para cada plazo J vota una vez cada estado activo (j,r,b,k) de la [proyección](FAMILIA_OCHO.md#exponentes-mínimos-hasta-31). Se compara k=e−1 con la condición de razón menor que 72 y k+min(3,ν₃(r−20))=e−1, tomando ν₃(0)=∞.

En las [dos ampliaciones](cruce_terminales_20261216.jsonl), cada pendiente a H de la franja h vota una vez por plazo J de H+1 a H+5. En `relojes_terminales` se comparan las dos ampliaciones unilaterales. En `conjunto_terminales` se compara la unión de esas coberturas con la [ampliación de ambos relojes](FECHAS_TERMINALES.md).

En los [caminos](cruce_red_20261216.jsonl), cada voto de intermedios_red es una pareja pendiente directa a plazo J. Se compara permitir dos enlaces con permitir cualquier longitud. En ampliaciones_red se parte de los pendientes de H y se cruzan la red de H y la cobertura directa de H+5. Las otras cuatro series cuentan lados sin descenso directo. [longitudes_red y aislados_red](DISTANCIAS_HUELLA.md) comparan distancia dos con descenso, y aislamiento con ausencia de descenso. [novedades_red y ventanas_red](VENTANA_RED.md) cruzan altura con novedad, y ausencia de visita en una novedad autorizada con supervivencia en la red.

En el [cruce de sumideros](cruce_sumideros_20261216.jsonl), grupos_sumideros da un voto por componente y salida_sumideros por lado pendiente directo. Fecha, valor y uno cuentan cada [falso positivo de la ventana](CONTROL_SUMIDEROS.md#qué-explica-los-falsos-positivos). Aislados_sumideros cuenta cada lado pendiente de la red. En la [inducción por códigos](INDUCCION_IMPARES.md#comparación-por-lado), induccion_impares cruza cada lado de la mitad superior y aislados_impares sólo los códigos elegidos pendientes.

En el [cruce del reloj propio](cruce_reloj_fuente_20261216.jsonl), exterior_fuente y rama_fuente cuentan códigos elegidos pendientes. Salto e interior restringen a los derechos de [índice tres módulo ocho](BIYECCION_RETORNO.md#la-clase-derecha-tres-módulo-ocho). Borde, origen y orden cuentan un [apoyo mínimo](APOYO_OMITIDO.md#conteo-por-código) por código con pérdida.

En el [cruce del regreso total](cruce_regreso_total_20261216.jsonl), conserva_regreso y las dos series de etiquetas cuentan los códigos pendientes de H, incluso en etiquetas_largas donde se registra H+5. Fibra y segundo restringen a los casos con apoyo perdido. Plazo y rama exterior cuentan los [regresos fuera del rango](PLAZOS_EXTERIORES.md#cambios-al-ampliar-el-plazo) de la clase derecha tres módulo ocho.

En el [cruce de los apoyos](cruce_derechas_20261216.jsonl) se selecciona de nuevo la población a cada plazo. Se cuentan componentes pendientes en componente_apoyos y sólo las que tienen pérdida en minimo_interno y fragmentos_apoyo. Apoyo_antecedente y cadena_apoyo cuentan cada apoyo perdido. Arco_interno cuenta enlaces según las [seis definiciones](CONTROL_DERECHAS.md#caminos-observados).

Las [ocho series de giros](cruce_giro_y_20261216.jsonl) cubren de h=13 a 21 con ambos plazos. Admisión, exponente y mínimo cuentan giros. Compartido, visita, lados y corte cuentan cada enlace añadido. Componente cuenta las componentes pendientes con algún giro. Véanse las [condiciones por serie](CONTROL_GIRO_Y.md#unidades-de-las-series).

Las [ocho series de fibras](cruce_fibra_total_20261216.jsonl) cuentan códigos, apoyos inferiores, destinos de primer regreso, componentes y giros con enlace. Se distingue cada plazo en las [unidades de las series](CONTROL_FIBRA_TOTAL.md#unidades-de-las-series).

Las [diez series de persistencia](cruce_persistencia_20261216.jsonl) añaden 226 filas de fase3conteos. La [definición de los cruces](CONTROL_ALTURAS.md#series) indica cuándo el plazo corresponde a la altura consultada. El índice conserva siempre la franja de origen.

Las [diez series de transición](cruce_transicion_20261216.jsonl) añaden 85 filas de fase3conteos. El [control de distancias](CONTROL_TRANSICION.md#reproducción) conserva la altura y el plazo iniciales.

Las [seis series de prolongaciones](cruce_prolongaciones_20261216.jsonl) añaden 54 filas de fase3conteos. Se cuentan [lados individuales](CONTROL_PROLONGACIONES.md#cómo-verificar) sobre los mismos mínimos.

Las [tres series de sincronía](cruce_sincronia_20261216.jsonl) añaden 27 filas. La primera cuenta las componentes fuera de uno y las otras dos conservan la población de [mínimos de la franja](CONTROL_SINCRONIA.md).

Las [seis series de extremos](cruce_extremos_20261216.jsonl) añaden 54 filas sobre [todos los lados y los mínimos](CONTROL_EXTREMOS.md), incluyendo [tres grupos de mínimos](ESTRATOS_VISITAS.md) según el apoyo de sus compañeros.

Las [seis series de ventana exacta](cruce_ventana_exacta_20261216.jsonl) añaden 54 filas sobre [contactos suficientes en cinco fechas](ENTRADAS_BASE.md), con una serie restringida a los mínimos cuyo extremo colectivo adelanta el propio.

Las [seis series de barrera](cruce_barrera_20261216.jsonl) añaden 54 filas de [bloqueo por lado y por componente](CONTROL_BARRERA.md). Una serie usa todos los lados exteriores, tres usan la franja de mínimos y las dos últimas se restringen a los mínimos con cuatro visitas pendientes o más.

Los [tres cruces de literatura](cruce_literatura_20261216.jsonl) contienen 27 filas del [control por lado](CONTROL_LITERATURA.md). Para cada h de 13 a 21, literatura_pares compara fallo a distancia 648 y mínimo nuevo izquierdo. literatura_techo cruza exceso posterior a H y ausencia de conexión a la base. literatura_masa restringe la población a los que quedan fuera y cruza mínimo nuevo con conexión a la base al ampliar en cinco fechas.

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

[paso_ternario](PASO_TERNARIO.md) compara F₂ y Fₖ en cada horizonte h. El denominador común cuenta extensiones módulo 81·2ʰ. En [dos_destinos](DOS_DESTINOS.md), índice 30 y plazo u, se toman 6800·2¹⁴·3¹⁴ clases para cruzar las reducciones de paso nueve con las visitas a n y 3n+2 hasta el exponente efectivo u.

En [plazo_quinto](PLAZO_QUINTO.md) la fórmula selecciona el margen de pesos y la copa cuenta los casos pendientes a dos relojes. En [tres_sitios](TRES_SITIOS.md) el plazo representa una etapa del cruce, con 0 para n o 3n+2, 1 para el centro de 16 y 2 para ambos lados. Son series de conteos.

[terminos_salidas](TERMINOS_SALIDAS.md) añade 48 conteos por magnitud de referencia y plazo. La columna de fórmula corresponde al primer nivel inferior. La de copa incorpora cualquier distancia inferior con equilibrio de pesos.

[saltos_simultaneos](SALTOS_SIMULTANEOS.md) añade 17 conteos a distancia libre y plazo h. [espera_rama](ESPERA_RAMA.md) añade cinco contrastes de la regla de coste con la reunión directa a igual plazo máximo.
