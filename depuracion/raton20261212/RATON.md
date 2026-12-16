# Ratón con Collatz

[Idea de Omar y cuaderno de la fase 2](../../FASE_2_RATON_CON_COLLATZ.md) · [Mapa completo](../mapa20261011/MapaDependenciasComplex.html)

**Preprint de la fase 2** · [Merging with smaller numbers in the Collatz problem](https://doi.org/10.5281/zenodo.25173189) · [PDF](https://zenodo.org/records/25173189/files/said-duran-2026-merging-smaller-collatz.pdf?download=1) · [Suplemento](https://zenodo.org/records/25173189/files/said-duran-2026-merging-smaller-supplement.zip?download=1). Publicado el 13-12-2026. Incluye el certificado de 6815 restos y la cota de cadenas de Camaleonas. La extensión a 6800 pertenece a la fase 3.

En los enteros positivos, escribimos x∼y si los dos recorridos pasan por un mismo número, con tiempos independientes desde cero. El mapa clásico divide por dos al par y envía el impar x a 3x+1. El atajo T une esa última operación con la división que la sigue. Ambos dan la misma relación de encuentro, pues si se omite un sitio común basta avanzar hasta un impar común. Los relojes sí cambian.

**La pregunta del Ratón** es si para cada n>1 podemos exhibir un m positivo menor que n con n∼m. Por inducción fuerte esto bastaría para Collatz. En sentido inverso, si todos llegan a 1, basta m=1. La [igualdad identitaria](IgualdadIdentitaria.lean) permite empezar desde una base mayor ya resuelta. El antecedente interno es la [cobertura de Vicuñas](../revision20261210/COBERTURA_DE_VISITAS.md).

El [certificado de clases](Contraofensiva.lean) da un menor para los n≥2 fuera de 6815 restos módulo 589824. El **98,84 %** redondeado describe la fracción de clases cubiertas. No clasifica las órbitas según cuánto imitan a los fantasmas. Tampoco requiere que n visite directamente al menor. El [mapa de las 96 familias](MAPA_FAMILIAS.md) trata otra partición.

[El Zorro de 3 Collatz](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) compara la regla de descenso y las visitas en la [quinta salida](../zorro20261213/QUINTA_SALIDA.md). La [extensión con Leonas](../zorro20261213/QUINCE_MENOS.md) deja **6800** restos abiertos con el mismo módulo. Las tres familias retiradas son distintas de las imitaciones de −1, −5 y −17 a 16 pasos.

## Qué queda por enlazar en fase 3

En los 6800 restos pendientes, [una fecha de visita afín por cada origen](../zorro20261213/CIERRE_FECHAS.md) equivale a Collatz. Ningún plazo fijo sirve para un resto entero. En el [corte 30](../zorro20261213/ENLACES_POSTERIORES.md) los descensos y las visitas de menores reducen 76 836 094 de las 111 411 200 subclases. Las 34 575 106 restantes pueden tener otros enlaces.

[Una sola progresión](../zorro20261213/UNA_CLASE.md) da otra condición suficiente. Elegir una de las clases 7 u 11 módulo 12, 3 o 15 módulo 36. Bastaría probar 2q−1∼4q−1 para cada q positivo de la clase elegida. Los caminos de descenso están certificados bajo esa hipótesis. Queda demostrar la reunión.

Los [índices de consulta](../zorro20261213/CONSULTAS_NUEVE.md) quedan acotados y bastarían [bandas completas](../zorro20261213/BANDA_ONCE.md) en la clase 11 módulo 12. Al [abrir más cifras](../zorro20261213/PASO_TERNARIO.md) se gana un 4,45378 % de las extensiones pendientes del paso 30. Las reuniones con [dos destinos](../zorro20261213/DOS_DESTINOS.md) tienen un techo incluso dejando libre el reloj.

## Tres caminos a partir de la misma pregunta

| Frente | Qué se pide | Qué falta |
|---|---|---|
| [Camaleonas](CAMALEONAS.md) | Acotar el origen necesario para copiar una sucesión de paridades. | Descartar un valor fijo en los [cortes](PERFILES_CAMALEONAS.md) a escalas arbitrariamente grandes, o probar el [cruce del umbral de tramos](TAMANO_CAMALEONAS.md) en todo origen. |
| [Tritonas](TRITONAS.md) | Reunir cada n con 3n. | Probar los encuentros para todos los índices de la progresión reducida. |
| [Murciélagas](MURCIELAGAS.md) | Reunir cada bloque principal de Mersenne con uno anterior. | Admitir tiempos distintos sin perder el descenso del índice. |

[La fórmula y la copa del árbol](COPA_TRITONAS.md) sigue la pregunta de Omar desde julio hasta las 404 filas de Tritonas. En once de ellas se identifica qué parte del encuentro se deduce de Conejas y qué parte sigue abierta.

[Camaleonas y la unión de dos tramos](abc/UNIONES_CAMALEONAS.md) usa la prueba local de abc en Lean para medir dos imitaciones con un único cambio de referencia. Admite también un hueco arbitrario y dos períodos elegidos por separado. Para las quince fases hay una cota finita en Lean agrupando los tramos por parejas.

[Camaleonas y las repeticiones](cadenas/REPETICIONES_CAMALEONAS.md) permite elegir un período distinto en cada pieza. En una órbita inyectiva, reutilizar una fracción positiva del peso 1/(B+t) con O(ln n) piezas obligaría a superar log₃ 2 de impares por un margen fijo en prefijos arbitrariamente largos. La cota cuadrática de partida está en Lean sin hipótesis externas. La [cota finita para la frecuencia ponderada](cadenas/ENTRADAS_CAMALEONAS.md) también está en Lean. El paso a los límites queda por escrito.

Camaleonas controla dónde se agrupan los cambios entre los tres fantasmas. Si una cantidad fija de intervalos toca cada ventana de 34 entradas incompatible con las quince fases, el límite inferior de la fracción cubierta sube de [1/33](cadenas/INTERVALOS_CAMALEONAS.md) a [log₃ 2](cadenas/HUECOS_CAMALEONAS.md) cuando la longitud dividida por los bits iniciales tiende a infinito. Para una cantidad de intervalos que crece como máximo logarítmicamente hay una versión ponderada. Se usa Schlickewei por escrito, con formalización parcial.

En [Camaleonas y la separación de dos órbitas](cadenas/SUBESPACIOS_CAMALEONAS.md) las diferencias de paridad entre positivos de hasta B bits que siguen distintos en N superan asintóticamente cualquier múltiplo de ln(N/B) al crecer N/B. En los giros de ciclos positivos no triviales de período mínimo n se obtiene lo mismo con ln n, sin limitar el orden. Se usan Schlickewei y, para ciclos, Rhin. La formalización es parcial. El argumento alcanza [palabras periódicas de longitud variable](cadenas/SUBESPACIOS_CAMALEONAS.md#patrones-de-período-variable).

Con las premisas de Bařina y Rhin, Camaleonas exige [102 diferencias por giro propio](ciclos/AJUSTE_CAMALEONAS.md) en la palabra de paridades de período mínimo de cualquier ciclo positivo no trivial. Para [períodos grandes](ciclos/RAIZ_CAMALEONAS.md) se gana un término de raíz. Las [cadenas de los tres fantasmas](cadenas/CADENAS_CAMALEONAS.md) admiten ahora una cota explícita para cualquier número de tramos. Con Evertse el [mínimo de tramos](cadenas/GRUPOS_CAMALEONAS.md) crece más deprisa que ln j desde cada origen fijo. Con Evertse y Rhin, los [giros con O(ln n) diferencias](cadenas/ORDEN_EXACTO_CAMALEONAS.md) tienen orden acotado. La [comparación de tres tramos](cadenas/DOBLES_CAMALEONAS.md) cubre la media vuelta y exige al menos 2 ln n/ln(7/5)−O(ln ln n) diferencias para todo giro propio. El caso divergente sigue exigiendo controlar los cortes de perfiles.

En el mapa, «Ratón» abre la familia y «Rama actual» lleva al Zorro. [Visitas y picos](../zorro20261213/FINAL_VECINAS.md) contrasta los dos relojes hasta H=107. Las claves históricas que empiezan por `raton_` conservan su identidad en el [registro](../coherencia20260913/registro.json).

Si un solo origen no llega a 1 serían necesarias [muchas separaciones a la vez](../zorro20261213/MULTIPLICIDAD_BANDA.md) en la clase 11. La prueba cuenta cada consulta fallida una sola vez.

El [criterio por escalas](../zorro20261213/ESCALAS.md) transfiere los fallos hasta N en esa progresión al recuento de todos los enteros fuera de una sola identidad.

Con [tres sitios a 16](../zorro20261213/TRES_SITIOS.md) y la base a 30 se alcanza un 72,62625 % de reducción. El argumento de [rachas con visitantes de tiempo libre](../zorro20261213/RACHAS_SIN_TOPE.md) se aplica a los 6800 padres por separado.

En [salidas largas](../zorro20261213/SALIDAS_LARGAS.md), Cigarras da la cota superior para la fracción que queda sin certificar. La cota inferior del mismo orden usa [los niveles de la derecha](../zorro20261213/NIVELES_SIN_TOPE.md) y la elección de [un peso máximo por término](../zorro20261213/TERMINOS_SALIDAS.md).

En [una rama](../zorro20261213/ESPERA_RAMA.md) se puede sumar el coste de saltos indirectos. La [clase estable](../zorro20261213/TRES_DESDE_ONCE.md) permite un criterio de cierre con una distancia elegida en cada origen.

La [inducción por cantidad de visitantes](../zorro20261213/CONOS_UNIFORMES.md) con la [tabla de nivel 20](../zorro20261213/TABLAS_CONOS.md) permite [exponente 0,91](../zorro20261213/UMBRAL_CONOS.md) en vez de 0,84. La [continuación real](../zorro20261213/CONTINUACION_REAL.md) da el obstáculo hasta 5h/4. La [inducción en 9k+2](../zorro20261213/FALLO_MENOR.md) admite dos descensos aunque no haya reunión directa en ese plazo.
