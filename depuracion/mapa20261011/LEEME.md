# El arca del laboratorio — actualización del 20-12-2026

[Abrir el mapa completo](MapaDependenciasComplex.html) · [Ver las tablas](MapaDependenciasComplex.html#base) · [Reconstrucción histórica](RECONSTRUCCION.md) · [Auditoría](auditoria_mapa.json) · [Navegación](navegacion.json)

Con doble clic se abre **sin conexión**. La búsqueda reconoce los alias. Cada pieza muestra su resultado, sus límites, las fuentes y las relaciones con otras piezas.

## Base de datos

El HTML incluye los datos de consulta. Para trabajar directamente con las tablas actuales de SQLite, [regenera la base desde las fuentes](../../README.md#consultar-la-base). La copia de Git LFS corresponde al 18 de diciembre.

La pestaña **Base de datos** contiene una copia de lectura de las 32 tablas de la base regenerada y de las vistas `fase3tablero`, [`fase3abcd`](../zorro20261213/TABLA_FASE3.md), `fase4balance` y `fase4consultas`. Se abre en [fase3variaciones](../zorro20261213/VARIACIONES.md). Elige una serie para ver sus reglas, busca por columna o pulsa el encabezado para ordenar. «F + C > 1» y «Con huecos» se pueden combinar. En móvil desliza las pestañas y la tabla horizontalmente.

Los datos se descomprimen por pestaña en el navegador con `DecompressionStream`. Los enteros grandes se conservan en decimal. Por ejemplo, en [la escala de prefijos](../zorro20261213/ESCALA_PREFIJO.md), al elegir `abc_escala_cinco` y buscar 195 en plazo, la fila de índice 256 tiene 7841782021137826515 clases y 2369920 huecos. Cada regeneración del HTML actualiza la copia y su huella. Los cambios posteriores en SQLite se verán al regenerar el mapa.

## Cobertura

79 entradas, 698 piezas en nueve ramas, 1677 relaciones, 3342 afirmaciones y 87 correcciones. El inventario contiene 76 nombres de animales, Focas como alias de Queltehues, la subteoría Lurrus y la fase del Zorro.

- [Balance del 17 de diciembre](../zorro20261213/RECORRIDO.md#balance-del-17-de-diciembre). Los reinicios, el control entre alturas, la orientación, la lista, el peso de una vuelta, los primeros plazos, los retrasos, la fuente entrante, las cadenas unitarias, el coste mínimo, las excursiones finitas, el recuento de ciclos, el techo mínimo, la conexión finita, las cotas de longitud, la suma de períodos, la caída diádica, los picos de potencia, las excursiones por marcas, la ley de los mínimos, la visibilidad, los regresos rápidos, los precios, el emparejamiento, la densidad de circuitos, el ritmo de récords, las omisiones de visitas, las longitudes de cadenas, las búsquedas inversas, la concentración en circuitos, las leyes de tamaños, las estimaciones ternarias y la mediana del precio relativo aportaron 323 afirmaciones demostradas y 84 medidas. Las [rotaciones](../zorro20261213/GIROS_MITAD.md), los [vecinos con dos relojes](../zorro20261213/VECINAS_LAZO.md), la [frontera](../zorro20261213/TECHO_LAZO.md), los [encuentros de coste alto](../zorro20261213/DOBLE_LAZO.md), la [multiplicidad en una clase](../zorro20261213/SEMILLAS_LAZO.md), la [cola de la frontera](../zorro20261213/COLA_LAZOS.md), el [menor visitante de 9t+7](../zorro20261213/VISITA_SIETE.md), el [primer índice alternativo](../zorro20261213/RELEVO_SIETE.md), las [rutas entre cadenas](../zorro20261213/CRUCE_SIETE.md), su [obstrucción simultánea](../zorro20261213/SALIDA_CRUCE.md), los [rectángulos](../zorro20261213/RECTANGULO_SIETE.md), las [tres fases de la derecha](../zorro20261213/FASES_DERECHA.md), la [comparación par](../zorro20261213/PUENTE_PRINCIPIA.md), los [tres grupos de trayectorias](../zorro20261213/TRES_RAMAS.md), el [umbral de las visitas](../zorro20261213/UMBRAL_VISITANTE.md), el [sufijo real](../zorro20261213/SUFIJO_VISITANTE.md), el [reloj sesgado](../zorro20261213/RELOJ_SESGADO.md), los [plazos por origen](../zorro20261213/PLAZO_SESGADO.md), el [desfase de los intermediarios](../zorro20261213/PUENTE_DESFASE.md) y el [coste en impares](../zorro20261213/PESO_PUENTE.md) añaden 72 demostradas y veintidós medidas.

- [Balance del 16 de diciembre](../zorro20261213/RECORRIDO.md#balance-del-16-de-diciembre). 133 fichas, 546 afirmaciones demostradas, incluidas implicaciones condicionales, y 191 medidas. El [contraste con la literatura](../zorro20261213/CONTRASTE_FASE_TRES.md) separa la cantidad de mínimos nuevos de la masa que adquieren los anteriores.
- [Balance del 15 de diciembre](../zorro20261213/RECORRIDO.md#balance-del-15-de-diciembre). Se añadieron 68 fichas del Zorro, una de Gatas y Ratón y 67 de Ratón y Leonas con aportes de Cigarras. Las 175 afirmaciones nuevas se reparten entre 128 demostradas y 47 medidas. Se conservan los nombres del inventario.
- [Qué cierran las fechas](../zorro20261213/CIERRE_FECHAS.md) enlaza el criterio de los 6800 restos, la visita afín y la imposibilidad de un plazo fijo. En **Base de datos** elige `fase3conteos`, serie `enlaces_posteriores`, índice 30 para ver la ganancia de 5 099 512 clases y las 34 575 106 que quedan sin enlace al corte. La [garantía conjunta](../zorro20261213/COCIENTE_VIVAS.md) y la [condición individual](../zorro20261213/UNA_CLASE.md) tienen alcances distintos.
- **Rama actual** abre la [fase 4](../../FASE_4_NIVELES_DE_ABSTRACCION.md). Se pueden consultar las [tandas](MapaDependenciasComplex.html#fase4), los [métodos](MapaDependenciasComplex.html#metodos) y el [balance](MapaDependenciasComplex.html#balance).
- [El Zorro de 3 Collatz](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md). El [recorrido](../zorro20261213/RECORRIDO.md) ordena las fichas hasta [la altura óptima](../zorro20261213/FRANJAS.md), [la visita en cuatro pasos](../zorro20261213/VISITA_CUATRO.md), [el techo exacto de esa visita](../zorro20261213/MARGEN_VISITA.md), [las visitas de un paso](../zorro20261213/UN_PASO.md), [los plazos óptimos](../zorro20261213/PLAZOS_FUSION.md), [las primeras visitas físicas](../zorro20261213/PRIMERAS_VISITAS.md), [el umbral de la visitante](../zorro20261213/LEVANTAMIENTOS.md) y [las dos firmas del quinto paso](../zorro20261213/ADELANTO_QUINTO.md). En [Tritonas](../zorro20261213/TRES_MARCAS.md) se comparan los pesos de tres marcas, el [descenso directo](../zorro20261213/DESCENSO_MARCAS.md) y la [inducción simultánea](../zorro20261213/DOS_DESCENSOS.md). Los [empates](../zorro20261213/EMPATES.md) dan una selección decidible de densidad cero. Se conocen [tres progresiones de potencias de dos](../zorro20261213/PROGRESION.md) con mejora. El [cruce inverso](../zorro20261213/CRUCE_INVERSO.md) limita su cobertura al crecer el plazo. Zorras conserva su ficha histórica.
- [Ratón](../raton20261212/RATON.md) reúne 131 afirmaciones, [Camaleonas](../raton20261212/CAMALEONAS.md) 220, [Tritonas](../raton20261212/TRITONAS.md) 48 y [Murciélagas](../raton20261212/MURCIELAGAS.md) 55. Las 234 trasladadas desde Vicuñas conservan identificadores y claves. La ficha de cobertura de Vicuñas mantiene las diez propias.
- [Vicuñas](../revision20261210/CONTINUIDAD_DE_VICUNAS.md) enlaza seis fichas temáticas. La [auditoría externa](../revision20261209/AUDITORIA_EXTERNAS.md) distingue antecedentes y corolarios condicionales.

El árbol indica pertenencia a la investigación. Las otras conexiones distinguen
uso de un resultado, antecedente histórico, hipótesis o puente pendiente y
contraste. Se conservan las 96 dependencias anteriores, una dentro de la
familia Conejas. No se interpretan como si cada resultado de un animal
dependiera de todos los resultados del otro.

El recorrido Nashida → Pandas → Wirsching → CST → Ocelotas se documenta
como orden de exploración. Casa continúa esa ruta; las ramas de Jinetas y
Perdices se entrelazan y tienen antecedentes propios.

## Fuente y regeneración

La fuente editorial es
[mapa_investigacion.json](../coherencia20260913/mapa_investigacion.json),
enlazada por el registro vigente. Al reconstruir, una afirmación histórica requiere que exista
`../zootheorem/verify/verify_strata.py` en el repositorio compañero. Para abrir
el HTML basta el propio archivo. Desde la raíz del laboratorio se ejecuta lo siguiente.

```text
python3 -B guardarafirmaciones.py
python3 -B depuracion/mapa20261011/generar_mapa.py
python3 -B depuracion/mapa20261011/verificar_mapa.py --salida depuracion/mapa20261011/auditoria_mapa.json
python3 -B depuracion/mapa20261011/verificar_navegacion.py --salida depuracion/mapa20261011/navegacion.json
```

La última comprobación requiere Playwright y Chromium instalados. Para visualizar el mapa basta un navegador moderno.

Las tablas `mapa_*` de SQLite incluyen piezas, ramas, inventario, afirmaciones
asignadas, correspondencia con nodos anteriores y relaciones documentadas.
`nodos` y `dependencias` conservan el catálogo anterior como subconjunto.
**Para consultar el arca completa, usar `mapa_piezas` y `mapa_inventario`.**
Todo se escribe mediante el mismo reemplazo atómico que el resto del catálogo.

Las claves nuevas se enlazan por nombre estable. Los ID históricos 1–208
quedan anclados a la fuente congelada que verifica el generador. Si se añade
una afirmación sin ubicación, la regeneración falla antes de reemplazar SQLite.

Al reunir los cortes `874f373` y `56ab550`, las 1 917 afirmaciones comunes y las 301 altas del 16 conservan sus números. Las 407 altas del 17 pasan de 1 918–2 324 a 2 219–2 625. Para cruzar ambos cortes se usa `claves_actuales.clave`. Las [tandas](../zorro20261213/TANDAS.md#correspondencia-de-las-tandas-del-17-de-diciembre) tienen su propia numeración.

La [plantilla](plantilla_flujo.html) y las bibliotecas de `vendor/` se integran en el HTML. La auditoría compara las columnas y todas las filas de cada pestaña con SQLite, incluidas las repeticiones. Las versiones anteriores del mapa quedan en Git.
