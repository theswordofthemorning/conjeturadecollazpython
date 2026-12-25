# Laboratorio de la conjetura de Collatz

Este repositorio reúne pruebas escritas, formalizaciones parciales en Lean 4 y recuentos reproducibles en Python. **La conjetura de Collatz sigue abierta.** Cada ficha indica qué mapa utiliza y dónde se aplican sus conclusiones.

- [Estado de la investigación](ESTADO_INVESTIGACION.md) y [guía por tarea](RutaTeoremas.md).
- [Fase 5 · Highway to Hell](fase5.md#las-tres-preguntas) y [árbol de aportaciones e investigaciones](MapaDeAportacionesEInvestigaciones.html).
- [Fase 4](FASE_4_NIVELES_DE_ABSTRACCION.md), [balance y fuentes](depuracion/fase4_20261218/ESTADO.md) y [tandas en Complex](depuracion/mapa20261011/MapaDependenciasComplex.html#fase4).
- [Método de fase 3](FASE_3_EL_ZORRO_DE_3_COLLATZ.md), [balance de cada mejora](depuracion/zorro20261213/TANDAS.md#balance-de-cada-mejora) y [tablas A/B/C/D](depuracion/zorro20261213/TABLA_FASE3.md).
- [Mapa de afirmaciones](depuracion/mapa20261011/LEEME.md). Después de descargar el repositorio, abre [el archivo HTML](depuracion/mapa20261011/MapaDependenciasComplex.html) en un navegador. Incluye una copia de consulta que funciona sin conexión.

## Qué conecta la fórmula en la copa del árbol

**15 de diciembre de 2026.** Para cada mejora de la fórmula seguimos el mismo origen, identificamos las familias que se conectan y escribimos qué falta para cerrar el argumento. En [Ratón y Leonas](depuracion/zorro20261213/CIERRE_FECHAS.md) bastaría que cada origen pendiente tuviera alguna fecha de encuentro afín con un positivo menor. La fecha puede depender del origen. Ningún plazo fijo sirve para todo un padre.

En el [paso 30](depuracion/zorro20261213/ENLACES_POSTERIORES.md) se reduce el 68,96622 % de las subclases de los 6800 padres. La unión con [tres sitios del paso 16](depuracion/zorro20261213/TRES_SITIOS.md) da 72,62625 % y garantiza el 17,72 % entre quienes siguen en pie desde 30. En [la rama de impares](depuracion/zorro20261213/RACHAS_SIN_TOPE.md) ningún plazo fijo del origen basta. Para la copa completa bastaría [O(N^0,84) fallos](depuracion/zorro20261213/ESCALAS.md) en una progresión, con el teorema de Krasikov y Lagarias. En la [clase estable](depuracion/zorro20261213/TRES_DESDE_ONCE.md) cada número puede elegir con qué sitio posterior reunirse.

**16 de diciembre de 2026.** [La tabla de nivel 20](depuracion/zorro20261213/TABLAS_CONOS.md) y una [inducción por el número de visitantes](depuracion/zorro20261213/CONOS_UNIFORMES.md) permiten [admitir X^(0,91+o(1)) excepciones](depuracion/zorro20261213/UMBRAL_CONOS.md). Demostrar esa cota sigue abierto. [Un cuarto de tiempo adicional](depuracion/zorro20261213/CONTINUACION_REAL.md) deja demasiadas, incluso permitiendo todos los saltos. [Bajar los dos sitios](depuracion/zorro20261213/FALLO_MENOR.md) permite una inducción en la misma progresión. [La intersección de los dos fallos](depuracion/zorro20261213/PREFIJO_IMPAR.md) mide lo que queda a plazo limitado. En [1944u+551](depuracion/zorro20261213/CONSULTA_ANTERIOR.md) y [1944u+767](depuracion/zorro20261213/CONSULTAS_CORTAS.md) basta que baje el segundo sitio para el paso de inducción.

[Dos reuniones menores](depuracion/zorro20261213/TRIANGULO.md) pueden enlazar los sitios incluso si ambos siguen altos. En h=20 se cubren 309 072 índices de 1 048 576 al combinar las reglas. La [barrera de las entradas menores](depuracion/zorro20261213/ENTRADA_MENOR.md) explica por qué persiste el exponente de los pendientes a tiempo h. Al contar el [coste de acceso](depuracion/zorro20261213/COSTE_ACCESO.md) con h pasos directos y hasta ⌊h/61⌋ inversos, el exponente todavía supera 0,91.

El [grafo de reuniones anteriores](depuracion/zorro20261213/GRAFO_ANTERIORES.md) permite certificar 940 062 pasos de inducción de 1 048 576 con h=20 y 24 pasos por extremo. En 107 524 de los 108 514 pendientes falta contacto previo sólo en el segundo sitio. El [primero de los pendientes](depuracion/zorro20261213/PLAZO_TREINTA_CUATRO.md) tiene plazo óptimo 34. El [cruce de las fechas](depuracion/zorro20261213/FECHAS_GRAFO.md) localiza cinco casos en que el contacto del segundo lado se adelanta a la decisión. Sus [plazos mínimos](depuracion/zorro20261213/CINCO_CONTACTOS.md) alcanzan 39. Con la [inducción simultánea](depuracion/zorro20261213/INDUCCION_AISLADAS.md), que exige la llegada de ambos extremos anteriores a 1, quedan 108 404 pendientes a plazo 24. La [criba de x](depuracion/zorro20261213/CRIBA_IZQUIERDA.md) da siete clases necesarias. Al permitir [visitantes](depuracion/zorro20261213/VISITANTE_TRES.md) y usar ⌊6h/5⌋ pasos con h≥20 quedan [tres progresiones y una pareja excepcional](depuracion/zorro20261213/TRES_CLASES_IZQUIERDA.md) para la falta de contacto izquierdo. Los dos extremos excepcionales llegan a 1.

A 24 pasos para h=20, las coincidencias dentro de la [racha impar inicial de y](depuracion/zorro20261213/RACHA_INTERIOR.md) proceden del sitio inicial. Para k≥43 el [corte por peso](depuracion/zorro20261213/CORTE_DERECHA.md) es exacto hasta 31 pasos. En [s+2](depuracion/zorro20261213/SALIDA_RACHA.md), los desfases mínimos por el otro predecesor son 11 y 17. La [consulta por dos metas](depuracion/zorro20261213/CONSULTA_SALIDA.md) decide esa entrada hasta 24 pasos del visitante.

En [s+3](depuracion/zorro20261213/UMBRAL_TERCERO.md), las [86 clases de primera llegada](depuracion/zorro20261213/PRIMERA_TERCERO.md) a plazo 24 suman 4679 residuos por período de 459 165 024. Se conocen [entradas tras la barrera](depuracion/zorro20261213/PLAZO_OCHO.md) y el [mínimo de una entrada directa](depuracion/zorro20261213/MINIMO_ENTRADA.md) al variar el índice entre los múltiplos de 3ʳ.

En h=20 con prefijos de 24 pasos, las [huellas de los valores](depuracion/zorro20261213/HUELLAS_PREFIJO.md) reducen los pendientes de 108 404 a 52 627. La [inducción por visitas](depuracion/zorro20261213/INDUCCION_HUELLAS.md) permite que un lado pendiente alcance otro de índice menor. Falta garantizar esas visitas en todas las franjas.

Las [dos primeras fechas de visita](depuracion/zorro20261213/BORDE_HUELLAS.md) dejan 49 795 pendientes en esa franja. Con al menos 28 pasos por tramo, el [máximo de enlaces interiores](depuracion/zorro20261213/PESO_INTERIOR.md) dentro de 400 pasos es diez desde h=20. El ejemplo que lo alcanza ya tiene apoyo.

En h≥20, con mínimo ⌊6h/5⌋+4 por tramo y suma hasta 400, el [máximo global es siete enlaces interiores](depuracion/zorro20261213/OCHO_ENLACES.md). Tras [excluir nueve](depuracion/zorro20261213/NUEVE_ENLACES.md), se descartan ocho mediante una reducción en Lean y dos recuentos en h=20…35. El ejemplo de siete admite visitas posteriores y lados con apoyo.

En [s+4](depuracion/zorro20261213/ENTRADA_CUARTO.md), cuatro pasos tras la racha impar de y, la primera entrada posible requiere cinco pasos del visitante. Con j≤24, una entrada en una pareja pendiente por huellas al plazo adaptativo garantiza el apoyo de y. Para k≥2²⁰, [la sincronía de los dos lados sin apoyo](depuracion/zorro20261213/SINCRONIA_DOBLE.md) extiende la conclusión hasta j≤min(H,400). Con H=25 en la franja 21 hay 97 859 parejas pendientes por huellas y 93 767 al incluir las visitas hasta H+5.

Desde k=2²⁰, al plazo H=⌊6⌊log₂ k⌋/5⌋, dos lados sin apoyo por huellas que se reúnen directamente hasta min(H,400) necesitan [al menos 15 pasos](depuracion/zorro20261213/QUINCE_DOBLE.md). El primer índice que logra esa fecha es k=12 253 269. La cota está en Lean y la verificación de las huellas es externa. Para ese K, los desplazamientos positivos K+2ᵈv quedan todos cubiertos al plazo adaptativo [exactamente cuando d≥42](depuracion/zorro20261213/LEVANTAMIENTO_QUINCE.md).

En la progresión 30 805 módulo 32 768, [dos continuaciones](depuracion/zorro20261213/PESO_UNIFORME.md) deciden la garantía uniforme de visita a un extremo menor o corte para 20≤d≤399. Las [huellas del residuo 50](depuracion/zorro20261213/CINCUENTA_PESO.md) cubren una familia infinita que ese criterio deja pendiente. En la progresión completa entre las franjas 20 y 26, las huellas dejan seis parejas de 4064 al plazo adaptativo.

En las seis bases pendientes, en orden creciente, los [exponentes mínimos por huellas](depuracion/zorro20261213/VENTANAS_HUELLA.md) para cubrir todos los desplazamientos positivos por un múltiplo de 2ᵈ son 42, 48, 60, 63, 54 y 47. Lean certifica las garantías superiores. Dos controles externos excluyen los exponentes menores.

[Dos ventanas para el visitante](depuracion/zorro20261213/RETORNO_VENTANAS.md) dan una decisión polinómica del apoyo por índice al plazo adaptativo. Para B=604 731 407 530 069, el [mínimo es 129 bits](depuracion/zorro20261213/PLAZOS_RETORNO.md). Dos testigos con un bit menos obtienen cobertura tras ampliar el plazo en 4 y 21 pasos.

Para alcanzar un m prescrito coprimo con 3 desde un índice l con 9l+2≤8m, el plazo óptimo universal es de [nueve pasos de T](depuracion/zorro20261213/ORIGENES_RESIDUOS.md) o [siete con bajadas](depuracion/zorro20261213/ORIGENES_HUELLA.md). El segundo criterio sólo sirve para continuar desde m por bajadas y una salida opcional. La [familia de 88](depuracion/zorro20261213/FAMILIA_OCHO.md) exige el factor 8 en infinitos objetivos para cada plazo fijo.

Los [terminales](depuracion/zorro20261213/TERMINALES_HUELLA.md) conservan los cruces de huellas. En entradas uniformes, la densidad de pasos que añaden terminales es 3/28. Al [ampliar ambos relojes de las huellas](depuracion/zorro20261213/FECHAS_TERMINALES.md) en cinco pasos quedan 36 992 pendientes en h=20 y 69 104 en h=21.

Con [caminos por índices mayores](depuracion/zorro20261213/RED_HUELLAS.md) menores que 2ʰ⁺¹, a plazo propio quedan [41 719 y 77 960 parejas pendientes](depuracion/zorro20261213/DISTANCIAS_HUELLA.md) en h=20 y 21. Con cinco pasos más quedan 29 273 y 54 642. La [primera salida de una componente](depuracion/zorro20261213/VENTANA_RED.md) fuerza una ventana alta para los lados que sobreviven y después alcanzan el corte.

[Una flecha por terminal](depuracion/zorro20261213/GRAFO_TERMINALES.md) conserva las componentes y determina qué fuente exige la [primera salida](depuracion/zorro20261213/SALIDA_TERMINAL.md). Hay [268 458 consultas contrastadas](depuracion/zorro20261213/CONTROL_SUMIDEROS.md). Un [índice por terminal](depuracion/zorro20261213/AISLAMIENTO_RED.md) permite [inducir sobre códigos elegidos](depuracion/zorro20261213/INDUCCION_IMPARES.md). En h=20 y 21 quedan 33 336 y 62 522 lados elegidos pendientes a plazo propio.

La [fecha propia](depuracion/zorro20261213/RELOJ_FUENTE.md) de cada terminal s>1 es ν₂(s+1)−2. [Desde h=13](depuracion/zorro20261213/PLAZO_FUENTE.md) el plazo de seis quintos activa todas las fuentes representadas. El [primer regreso a dos módulo nueve](depuracion/zorro20261213/BIYECCION_RETORNO.md) desde índices distintos de 2 módulo 4 es biyectivo. Su inversa permite acotar los [apoyos perdidos](depuracion/zorro20261213/APOYO_OMITIDO.md).

La [identidad de etiquetas](depuracion/zorro20261213/ETIQUETAS_REGRESO.md) permite reiniciar en el regreso desde h=13. Con [todos los índices de origen](depuracion/zorro20261213/REGRESO_TOTAL.md), cada xⱼ tiene 3+2ν₃(4j+1) antecedentes. Comparten una [hoja de fecha cero](depuracion/zorro20261213/ORDEN_REGRESO.md). Se comparan los [regresos exteriores a dos plazos](depuracion/zorro20261213/PLAZOS_EXTERIORES.md).

Los [antecedentes derechos](depuracion/zorro20261213/ANTECEDENTES_Y.md) de un apoyo perdido son a lo sumo uno a plazo suficiente. El [regreso entre apoyos](depuracion/zorro20261213/INTERNOS_Y.md) tiene doce tipos aritméticos. El [tamaño](depuracion/zorro20261213/CADENAS_Y.md) permite cadenas arbitrariamente largas. Los [dos motores de la red](depuracion/zorro20261213/CONTROL_DERECHAS.md) sólo encontraron hasta dos enlaces en las alturas y plazos comparados.

La [red comprimida](depuracion/zorro20261213/RED_GIRO_Y.md) mantiene todas las conexiones. A seis quintos desde h=13 se pueden [recortar apoyos intermedios alternos](depuracion/zorro20261213/PLAZO_PAR_Y.md). El [criterio local](depuracion/zorro20261213/CORTE_LOCAL_Y.md) explica los [cortes observados](depuracion/zorro20261213/CONTROL_GIRO_Y.md).

Desde [h=13 a seis quintos](depuracion/zorro20261213/PLAZO_TOTAL.md), la [red interior](depuracion/zorro20261213/RED_INTERIOR.md) necesita un prefijo completo por destino exterior. El [paso entre alturas](depuracion/zorro20261213/SALIDA_INTERIOR.md) explicita qué falta para el descenso. El [control](depuracion/zorro20261213/CONTROL_FIBRA_TOTAL.md) distingue la medición de la prueba.

Al [seguir los mismos mínimos](depuracion/zorro20261213/CONTROL_PERSISTENCIA.md), 40 445 de 41 429 descensos a cinco fechas más enlazan con 1. Los lados de h=21 tienen [primera conexión conjunta a g=40](depuracion/zorro20261213/CONTROL_ALTURAS.md). Los [dos prefijos](depuracion/zorro20261213/ENCUENTRO_MARCAS.md) caracterizan el descenso, la [masa de una componente](depuracion/zorro20261213/MASA_PERSISTENTE.md) da una condición suficiente aún abierta y el [módulo 27](depuracion/zorro20261213/VISITA_VEINTISIETE.md) controla las visitas positivas.

[Una flecha nueva](depuracion/zorro20261213/CONTROL_TRANSICION.md) basta en 37 326 de 41 011 bajadas de franja al sumar cinco fechas. La cota de masa alcanza [cada mitad nueva](depuracion/zorro20261213/MITAD_NUEVA.md) y [progresiones fijas](depuracion/zorro20261213/PROGRESIONES_CONOS.md). A plazo cero hay [entradas de grado uno](depuracion/zorro20261213/ENTRADA_NUEVA.md). El [coste del encuentro](depuracion/zorro20261213/COSTE_ENCUENTRO.md) permite distinguirlas de las fusiones entre componentes antiguas.

[Las prolongaciones de una componente](depuracion/zorro20261213/ORDEN_HUELLAS.md) tienen una [secuencia común sin saltos](depuracion/zorro20261213/RITMO_HUELLAS.md). Por [traslado](depuracion/zorro20261213/TRASLADO_BAJADAS.md), [cualquier lado](depuracion/zorro20261213/PROLONGACION_TOTAL.md) acaba alcanzando la marca pendiente. [Un lado basta](depuracion/zorro20261213/CONTROL_PROLONGACIONES.md) en 41 265 descensos a cinco fechas más. A plazo corto puede hacer falta un [tercero sin elegido](depuracion/zorro20261213/TERCERO_EXTERIOR.md).

[Comparar pares](depuracion/zorro20261213/PARES_RELATIVOS.md) permite detectar la repetición en [todas las trazas](depuracion/zorro20261213/ALTERNATIVA_TERMINAL.md). Esto equivale al [cierre](depuracion/zorro20261213/RANGO_RELATIVO.md) para algún plazo. Si hay salida, los lados coinciden en [un valor común](depuracion/zorro20261213/SINCRONIA_HUELLAS.md). [Dos lados fijos](depuracion/zorro20261213/DOS_REPRESENTANTES.md) bastan para todos los plazos y [a veces hacen falta ambos](depuracion/zorro20261213/CONTROL_SINCRONIA.md).

[Los terminales](depuracion/zorro20261213/DICCIONARIO_FUENTE.md) corresponden a visitas físicas a 20 módulo 27. [La primera visita](depuracion/zorro20261213/PRIORIDAD_R.md) se calcula por descenso y un [segundo selector](depuracion/zorro20261213/SELECTOR_FINAL.md) da el extremo final. [La lectura en el corte](depuracion/zorro20261213/LECTURA_CORTE.md) se contrasta en [419 655 lados](depuracion/zorro20261213/CONTROL_EXTREMOS.md) y se compara con [el descenso de los mismos mínimos](depuracion/zorro20261213/ESTRATOS_VISITAS.md).

[La ventana por fechas](depuracion/zorro20261213/PREFIJO_EXACTO.md) determina las hojas aun si se repiten visitas. Con ella se reconstruyeron [18 particiones completas](depuracion/zorro20261213/CONTROL_VENTANA.md) y se separaron las [entradas a la componente de uno](depuracion/zorro20261213/ENTRADAS_BASE.md) de la lectura de la propia hoja uno.

[Cuatro visitas pendientes](depuracion/zorro20261213/DEMORA_VISITAS.md) impiden que el lado salga en seis fechas. Si todos sus compañeros cumplen el mismo límite, el descenso exige [una entrada desde fuera](depuracion/zorro20261213/ENTRADA_FORZADA.md). Los [máximos de hojas iniciales](depuracion/zorro20261213/HOJAS_MINIMO.md) sin elegido menor son dos y tres según el lado.

El [contraste con la literatura](depuracion/zorro20261213/CONTRASTE_FASE_TRES.md) separa cuántos mínimos nuevos aparecen de la [masa de cada mínimo fijo](depuracion/zorro20261213/MASA_LIMITE.md). En nueve alturas, [27 570 de 33 780](depuracion/zorro20261213/CONTROL_LITERATURA.md) izquierdos nuevos fuera de la base están unidos a mínimos anteriores. La reducción asintótica depende de resultados externos.

El [balance por animal](depuracion/zorro20261213/RECORRIDO.md#balance-del-16-de-diciembre) distingue estas cuentas, las equivalencias demostradas y los enlaces que siguen abiertos.

## Publicación y sucesiones del 15 de diciembre de 2026

El [preprint de Gatas y Ratón](https://doi.org/10.5281/zenodo.25220569) reúne el teorema de altura, los [plazos óptimos](depuracion/zorro20261213/PLAZOS_FUSION.md) y el [tamaño de la primera visitante](depuracion/zorro20261213/ROTACION_VISITA.md). El [suplemento](https://zenodo.org/records/25220569/files/said-duran-2026-four-steps-supplement.zip?download=1) contiene las fuentes, 49 archivos Lean 4.32.2 y los controles en Python. La aproximación a los supremos por rotación es una prueba escrita con verificaciones finitas.

Las [dos candidatas a la OEIS](depuracion/oeis20261215/README.md) registran la primera visita de un menor con j≤i y los orígenes con visita anterior al descenso. Se cotejaron hasta n=100000, sin exigir fusión con el vecino ni tope fijo para j. Pendientes de revisión y sin envío a la OEIS.

## Resultados del 14 de diciembre de 2026

En la [selección de Tritonas](depuracion/zorro20261213/TABLA_FASE3.md#selección-de-tritonas), el censo de H=26 sigue a los mismos 5592405 orígenes al ampliar el plazo. La cobertura conjunta pasa de 79,19 % a 80,54 % al añadir un paso y a 84,04 % al añadir cuatro. Quedan 1163993, 1088280 y 892779 preguntas respectivamente. Son recuentos finitos.

En [Gatas y Ratón](depuracion/zorro20261213/CONTINUACIONES.md), bajo las hipótesis de suelo, techo y fusión equilibrada de la ficha, un fallo del certificado de transferencia en la primera visita de un paso exige L≥276307 y una aproximación entre logaritmos de exponente 1907/593. La prueba de esta condición cubre las 29609 longitudes que quedaban abiertas en la escala 2372. Falta excluir la aproximación. La ficha distingue la prueba escrita, los dos cálculos independientes y los pasos verificados en Lean.

## Consultar la base

Para consultar las **3342 afirmaciones y las 365 tandas de fase 4** basta abrir el [mapa Complex](depuracion/mapa20261011/MapaDependenciasComplex.html#fase4) en un navegador local. Los datos van incluidos en el HTML.

El [cruce de Avocetas y los padres](codexB/CodexBFase5/combinado/README.md)
del 24 de diciembre de 2026 añade 381819 observaciones a
`ataque_combinado` en [afirmaciones.db](afirmaciones.db).
La vista `ataque_catalogo` reúne 3342 afirmaciones aunque la tabla
original de la copia del 18 de diciembre conserve sus 2893 filas.
Para incorporar el cruce a una copia anterior sin reemplazarla se usa

~~~sh
python3 -I -B codexB/CodexBFase5/combinado/registro.py --raiz "$PWD" --base afirmaciones.db
~~~

La regeneración completa usa el [registro](depuracion/coherencia20260913/registro.json),
los [lotes de fase 3](depuracion/zorro20261213/series.json), la
[planilla de fase 4](depuracion/fase4_20261218/tandas.json) y el
[registro del cruce](codexB/CodexBFase5/combinado/registro.json).
Una referencia histórica requiere el archivo `../zootheorem/verify/verify_strata.py`
del [repositorio compañero](https://github.com/theswordofthemorning/zootheorem).
Desde la raíz del laboratorio se ejecuta

```sh
python3 -B guardarafirmaciones.py
```

El generador reemplaza la base local tras validarla. Para conservar la copia anterior, se puede usar `--salida` con otra ruta. Algunas comprobaciones de fase 4 enlazan a fuentes locales de `codexB/` que se mantienen aparte. La reconstrucción de SQLite utiliza los resultados conservados en este repositorio.

Para consultar los enlaces de los pasos 26 a 30 en la misma población, ejecuta

```sh
python3 -B depuracion/zorro20261213/consultar.py --conteos --serie enlaces_posteriores --indice 30
```

Para consultar el cruce de cuatro sitios por palabra y hasta 52 pasos de observación, ejecuta

```sh
python3 -B depuracion/zorro20261213/consultar.py --abcd --serie abc_sitios_continuacion --indice 4 --plazo 52
```

La salida compara 476131 longitudes. La columna `quedan_inicial` vale 29609 y `quedan_final` vale 0. La [guía de las series](depuracion/zorro20261213/VARIACIONES.md) explica cómo recuperar los votos individuales.
