# Dos mapas de la investigación de Collatz

Comparación del 17 de diciembre de 2026 · [Vista de Said Duran en el mapa de Mali](https://claude.ai/artifact/Uio4eLqoZo8hUwGmCiqgU3#author-said-duran) · [Mapa del laboratorio](../mapa20261011/MapaDependenciasComplex.html) · [Aplicación matemática](PUENTE_PRINCIPIA.md)

**La conexión más útil está fuera de la selección Lean de la vista de autor.** Una nota de campaña compara u y 9u+1 en la clase 1 módulo 3. La [fila de vecinos](VECINAS_LAZO.md) de nuestro laboratorio llega a la misma pareja en la clase 7 módulo 9. Se distinguen las preguntas de acotación, llegada a 1 y reunión con relojes libres. [La verificación local](PUENTE_PRINCIPIA.md) da un criterio para cualquier etiqueta invariante por T.

## Alcance de la lectura

La página de Claude pidió verificación en el navegador. Se abrió sin conexión el HTML del mapa de Mali junto con su archivo público de datos descargado por el equipo. La captura es del 17 de diciembre de 2026 a las 09:35 UTC. La ficha del autor y todos los nodos guardados en `CollatzConexions/Principia_20261217/mapa_said_duran.json` coinciden campo por campo con la copia completa. Se consultaron además los textos públicos de las notas y los archivos Lean pertinentes. No se supone que la vista en línea continúe igual.

| Elemento | Principia, captura de las 09:35 | Laboratorio tras el cruce |
|---|---|---|
| Unidad | 2628 nodos de varios tipos | 496 piezas con 2691 afirmaciones |
| Cobertura | 1679 notas elegidas entre 25 849, 472 archivos Lean, 162 partes, 108 entradas de glosario y 207 nodos externos | Nueve ramas, con fuentes, límites y registro de afirmaciones |
| Relaciones | 5912, incluidas citas, menciones, entregas y pertenencia | 1140, incluidas 961 de uso, 52 antecedentes, 28 contrastes y tres condicionales |
| Organización | Comunidad en el grafo, campo matemático, colaborador y tiempo | Familia, relaciones declaradas y tablas de evidencia |

En el recuento externo, la cabecera agrupa bajo una misma etiqueta 172 referencias y 35 autores. Las comunidades se forman sobre conexiones sin dirección ponderadas por tipo. El campo matemático se asigna por vocabulario. El tiempo de una referencia externa puede ser la primera mención dibujada y algunas notas de campaña carecen de fecha. La actividad mide movimiento del proyecto. No certifica un teorema ni establece prioridad. En el laboratorio la flecha de uso parte de la pieza empleada. En la lista externa una cita parte de la nota que cita. Invertir el sentido al importar una cita sin registrar su tipo daría una dependencia ficticia.

## La vista de Said Duran

Los 42 nodos reúnen al autor, cinco trabajos, 25 notas, diez notas posteriores y un archivo Lean. Las 59 relaciones internas se desglosan en 28 citas entre notas, 19 menciones del autor, seis enlaces a trabajos, cinco relaciones de autoría y una referencia a una declaración Lean.

Las 25 se reparten entre seis notas con enlace directo a obra y diecinueve con enlace al autor. Es una clasificación del grafo. El texto puede contener un uso más fuerte. Por ejemplo, la [nota de la fila 314](https://principia-math.com/api/collatz/note?id=n-5b7ddfefd3&body=1) figura por mención, pero identifica `MartasGao.martas` y `TejonasGao.transporte` y fija la [revisión del repositorio de Gao](https://github.com/theswordofthemorning/gao-palomar/blob/ff098740e4afc40ea1509d623134d17564ed9b31/GaoCoalescence/Tejonas.lean#L537-L609). En el otro sentido, una cita directa puede servir para descartar una analogía. Ninguna de estas dos cuentas mide por sí sola adopciones de pruebas.

El archivo destacado es [CrestMulPow.lean](https://principia-math.com/api/collatz/file?raw=1&path=Collatz/Community/Ledger/CrestMulPow.lean), por una referencia a declaración en la [nota de desplazamientos](https://principia-math.com/api/collatz/note?id=n-271a1c7ef1&body=1). El enlace conserva la procedencia bibliográfica. No muestra una importación de nuestro Lean. Al recorrer además las relaciones de tipo `lean` de las 25 notas aparecen tres archivos fuera de los 42 nodos.

## Tres rutas que vale la pena abrir

**1. Perras, Gatas y Chanchitos → Vecinos → comparación par.** La [nota de campaña en la página 18](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=other--p18#the-even-comparison-and-what-the-arithmetic-estimates-can-pr) nombra tres archivos. [GapTwoEvenObligation](https://principia-math.com/api/collatz/file?raw=1&path=Collatz/Ledger/GapTwoEvenObligation.lean) contiene los cuatro pasos de la pareja 16u,16u+1. [GapTwoDeepEven](https://principia-math.com/api/collatz/file?raw=1&path=Collatz/Ledger/GapTwoDeepEven.lean) trata una familia mediante comparaciones menores. [GapTwoDyadicAdaptive](https://principia-math.com/api/collatz/file?raw=1&path=Collatz/Ledger/GapTwoDyadicAdaptive.lean) distingue resultados para propiedades invariantes y para convergencia. Hay que leer las hipótesis concretas de cada declaración, pues el resumen de una nota puede corresponder a una revisión previa. La primera ruta ya produjo [un módulo local independiente](PuentePrincipia.lean).

**2. Martas y Tejonas → fila 314 → auxiliares.** Desde la nota de densidad anterior se llega a la [regla del desfase](https://principia-math.com/api/collatz/note?id=n-9aa25f8099&body=1) y a las [particiones de cuatro trayectorias](https://principia-math.com/api/collatz/note?id=n-fd2ca7adb0&body=1). Allí se compara B con **9B−1** y la fusión directa usa un reloj común. Aquí se compara u con **9u+1** y se permiten fechas independientes. El análisis de pendientes sí se puede contrastar con [B235](FASES_DERECHA.md). La ley afín de las particiones se presenta allí como conjetura. Nuestro [rectángulo](RECTANGULO_SIETE.md) sólo necesita encuentros exactos y la paridad de las separaciones. Para las ocho rutas K,L, interesa medir o acotar la intersección de los fallos sobre el mismo origen, conservando el plazo y la ley de cada cálculo.

**3. Teorema C → métodos y límites.** La [lectura de antecedentes](https://principia-math.com/api/collatz/note?id=n-2185720e01&body=1) reconoce la coincidencia de mecanismos y advierte sobre la cronología de los certificados. La [matriz de métodos frente a obstáculos](https://principia-math.com/api/collatz/note?id=n-0fe421d002&body=1) sugiere una forma de decidir qué experimentos no repetir. Es una guía del grupo, con juicios razonados y cálculos identificados por separado.

## Cómo usarlo en la siguiente tanda

| Método del laboratorio | Qué controla | Qué no cubre |
|---|---|---|
| [B233](SALIDA_CRUCE.md) | Falta de reunión directa en K, en muchas rutas del mismo t, hasta H−d−1 | Consultas L al mismo horizonte o reuniones posteriores |
| [B235](FASES_DERECHA.md) | Tres cierres exactos de L en el prefijo fijado y exclusión de otras reuniones hasta a+31 con v grande | Todas las fechas al dejar libre el sufijo |
| [B234](RECTANGULO_SIETE.md) | Qué valoraciones se pueden omitir con D fijo | Recurrencia cuantitativa sobre los índices conservados |
| [A235](PUENTE_PRINCIPIA.md) | Muchas discrepancias de una propiedad invariante no constante | Dos preimágenes que lleguen a valores individuales prescritos |

Al adaptar la vista de Mali priorizaría elegir una pregunta y mostrar las rutas que llegan a ella con dos filtros independientes, método y tipo de evidencia. Para cada enlace externo conservaría el sentido, la declaración o pasaje, la fecha de la copia y si sólo hubo lectura o también comprobación local. La primera vista útil sería seguir **Perras → Vecinos → comparación par** y desplegar los tres `GapTwo` sin ocultar la diferencia entre mencionar, aplicar e importar. Las comunidades automáticas quedarían como ayuda para descubrir referencias. El mapa principal conserva su semántica actual.

[Control reproducible](control_puente_principia.py) y [huella de la captura](evidencia_puente_principia.txt). Con la copia original de las 09:35 UTC, desde esta carpeta,

    python3 -B control_puente_principia.py --maximo 100000 --mapa /ruta/a/data.json

El archivo externo completo no se incorpora al repositorio. El control de los pares y la compilación local se pueden realizar sin él.
