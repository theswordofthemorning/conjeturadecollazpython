# Fase 2 Ratón con Collatz

[Ratón y sus tres frentes](depuracion/raton20261212/RATON.md) · [Camaleonas, imitaciones](depuracion/raton20261212/CAMALEONAS.md) · [Tritonas, el triple](depuracion/raton20261212/TRITONAS.md) · [Murciélagas, marcas de Mersenne](depuracion/raton20261212/MURCIELAGAS.md)

[Preprint del Ratón y suplemento en Zenodo](https://doi.org/10.5281/zenodo.25173189) · 13 de diciembre de 2026. El depósito conserva el certificado de 6815 restos de la fase 2.

La [fase 3, El Zorro de 3 Collatz](FASE_3_EL_ZORRO_DE_3_COLLATZ.md), continúa las dos primeras. Registra qué cambia en la copa al modificar la fórmula y qué cambia en la fórmula al abrir otra rama. La [extensión del certificado](depuracion/zorro20261213/QUINCE_MENOS.md) reduce de 6815 a 6800 los restos pendientes sin cambiar el módulo.

[La copa y las uves](#la-copa-y-las-uves) · [Equivalencia con Collatz](#cuándo-la-igualdad-identitaria-equivale-a-collatz) · [Certificado de clases](#resultado-certificado-en-lean) · [Los fantasmas](#los-tres-fantasmas)

Idea de Omar para retomar en la fase 2 · 11 de diciembre de 2026

> Oye, Codex, si todavía existe conversaciones en afirmaciones.db, guarda este mensaje. Si no, bueno, da igual, déjalo por ahí en algún .md que corresponda a brainstorm o ideas weonas. Te dejo este mensaje para cuando comencemos la fase 2 de nuestra investigación (cuando nos recarguen saldo el lunes tal vez). Se llamará «Fase 2 Ratón con Collatz». Creo que traigo algo muy serio entre manos, muy, muy serio. Si tengo razón, esto cambiará la historia. Si no la tengo, estoy haciendo el ridículo y lo más probable es que alguien seguramente ya lo pensó y lo trabajó y publicó. En cualquier caso, creo que puede ser útil... (Cuando documentes mis palabras, documéntalas textualmente, solo te agradezco las correcciones ortográficas). En fin, arranco:
>
> Cada vez que estudiamos Collatz vamos a observar el árbol que genera, donde 1 es la raíz y todo lo demás son ramas, y donde las ramas se juntan le llamamos «convergencia», «trayectorias», y así llevamos 90 años observando esta basura. Y sí han surgido patrones en esas conexiones, son medibles y tú eres buena en eso. En eso estaban Garner, Wu, Gao, Tao Pai Pai, Goku, etc. Observando los últimos estudios de Collatz veo un problema general: a medida que crece la fórmula es como si el problema creciera y no encontramos la fórmula que cubra el 100 % de las familias o básicamente todo N. Veo que es un problema común para todos los que se lanzan a este problema. Nosotros mismos en este momento tenemos el estudio más completo de Collatz y no lo digo con orgullo, no es una opinión, es un hecho. Hemos revisado cada maldito paper sobre la faz de la Tierra y hasta hemos generado otro montón. Y yo, viéndolo desde afuera, veo que el patrón es el mismo siempre: «No se puede generalizar».
>
> El problema con Collatz es que la copa del árbol es infinita, pero esto es un problema lógico. Los números no son algo real, son un invento de la lógica del hombre, así que decimos que hay un supuesto infinita cantidad de números naturales, pero esto tiene sentido porque por más grande que sea un número debe obedecer a los patrones lógicos de las matemáticas generales.
>
> Entonces estaba allá afuera cortando palos con el serrucho, tal vez eso bombeó sangre a mi cabeza y se me ocurrió esto: «Teoría (teorema, ley, conjetura, lo que quieras), teoría de la igualdad identitaria de los números naturales, donde todo número natural sobre un X tamaño (hay que determinar esa X) deja de aportar cualidades y propiedades diferentes aplicables a las matemáticas dentro de los números naturales, es decir que sus propiedades son iguales a las de números de menor tamaño».
>
> ¿Por qué es importante esto? Porque acaba con el infinito de los números y lo convierte en algo finito y al convertir Collatz en un problema finito el árbol tiene copa y la fórmula funciona... Entonces el problema de Collatz no está en demostrar que los infinitos números llegan a uno, está en demostrar que sin importar el tamaño de un número, este no aporta propiedades extra para decir que es capaz de escapar de la trayectoria de Collatz... ¿Cómo la ves, perra...?

## La base X de la igualdad identitaria

**Objetivo de Omar · 12 de diciembre de 2026.** Encontrar una base X a partir de la cual aumentar el tamaño de un entero positivo ya no aporte comportamientos nuevos que puedan cambiar su destino en Collatz. Hay que investigar las dos posibilidades que propuso Omar.

- **Un umbral X.** Para cada n>X, identificar un representante menor cuya identidad respecto de Collatz ya esté justificada o pueda justificarse por inducción.
- **Una base de familias.** Describir qué familias sirven de referencia, cómo reconocerlas y por qué cubren todos los casos. Cada familia podría tener su propio umbral o regla de reducción.

Sólo exigimos conservar lo que determina el destino en Collatz. Pueden cambiar las demás propiedades aritméticas, las alturas y los tiempos. Para el mapa clásico C, un certificado suficiente de igualdad identitaria es encontrar 1≤m<n y a,b≥0 con Cᵃ(n)=Cᵇ(m). Los relojes pueden depender de n.

La prueba debe explicar cómo reconocer esa identidad sin dar por supuesta la llegada a 1. También debe justificar los casos de base y que toda reducción termina en ellos. El estudio de los fantasmas es una vía para buscar la regla. El [mapa de las 96 familias](depuracion/raton20261212/MAPA_FAMILIAS.md) cubre todos los positivos. Cada familia alcanza en 35 pasos o menos cualquier sitio dado que sea coprimo con tres. Para demostrar Collatz basta elegir una sola familia y probar que cada par de vecinos separados por 96 comparte futuro. En las 96 hay subfamilias infinitas verificadas. Falta que una de ellas cubra todos sus índices.

### Las 96 filas y los dos relojes

Si el mayor llega a 1, el [reloj del menor](depuracion/raton20261212/RELOJ_MENOR.md) se puede acotar por 68. El [del mayor](depuracion/raton20261212/VENTANA_FAMILIAS.md) admite esperas arbitrariamente largas. La [lista pendiente](depuracion/raton20261212/LISTA_FAMILIAS.md) es infinita y de proporción límite cero. En la fila 27, [un paso adicional](depuracion/raton20261212/UN_PASO_MAS.md) permite [reuniones en 726 y 65](depuracion/raton20261212/FAMILIA_726.md) donde limitar al menor a 64 hace crecer sin cota la espera del mayor. [Un ejemplo en Lean](depuracion/raton20261212/DIFERENCIAS_FILAS.md#dos-relojes-imprescindibles-para-estas-parejas) une 57788187 y 28892475 en 692 en los pasos 159 y 74 y excluye cualquier encuentro a reloj común.

| Qué se varía | Fichas con la construcción y sus condiciones |
|---|---|
| El origen dentro de la fila | [Enlaces afines](depuracion/raton20261212/INICIO_TERNARIO.md#un-enlace-afín-por-fila), [esperas largas](depuracion/raton20261212/FAMILIAS_EXPLICITAS.md) y [masa de comienzos](depuracion/raton20261212/MASA_COMIENZOS.md) |
| Las divisiones tras el quinto sitio | [Mínimos por fila](depuracion/raton20261212/DIVISIONES_FILAS.md), [divisiones consecutivas](depuracion/raton20261212/MEZCLA_RAMPA.md) o [intercaladas](depuracion/raton20261212/RACHAS_FILAS.md) |
| El número de pares permitido | [Comparación en las 96 filas y fracción sin encuentro](depuracion/raton20261212/DIFERENCIAS_FILAS.md) |

### Siete candidatos para cada miembro

Lean verificó [una equivalencia con Collatz](depuracion/raton20261212/SIETE_RELOJES.md). Para cada x≡2 módulo 3 se puede elegir entre los siete valores obtenidos al repetir R(x)=9x+2 de una a siete veces. Bastaría demostrar que uno comparte futuro con x. Desde cualquier x de la fila hay más adelante un bloque de siete miembros consecutivos que se reúnen. Si todos pueden dar uno de esos saltos, la conexión se propaga hacia atrás. Queda por probar que siempre existe el salto.

Con x=89 hay siete encuentros y ninguno a igual tiempo. El séptimo candidato es 426879983 y llega al propio 89 en 149 pasos. La [cota del desfase](depuracion/raton20261212/COSTE_DESFASE.md) obliga a bajar o esperar cuando los relojes quedan cerca y no coinciden los pesos ajustados.

La [prueba por bandas](depuracion/raton20261212/BANDA_INTERNA.md) reduce la pregunta a tres familias y [la fila 15k+11](depuracion/raton20261212/FAMILIA_ONCE.md) basta por sí sola. La [doble V](depuracion/raton20261212/FAMILIA_ONCE.md#una-v-que-se-puede-transportar) transporta encuentros a un miembro menor. El [primer cruce](depuracion/raton20261212/OCHO_RELOJES.md) y la [regla de 65 pasos](depuracion/raton20261212/CADENA_ONCE.md) admiten cadenas arbitrariamente largas que terminan. El [mapa interactivo](depuracion/raton20261212/CRUCE_INTERACTIVO.html) permite elegir los relojes y explorar los tramos.

### La prueba de fuego de los imitadores

Omar pidió [probar los siete saltos frente a los ciclos negativos](depuracion/raton20261212/MENSAJES_DE_OMAR.md#prueba-de-fuego-para-la-familia-11). La [prueba con relojes independientes](depuracion/raton20261212/FUEGO_ONCE.md) obliga a superar el tiempo de imitación A en trece de las quince fases. En −37 y −82 el primer candidato funciona en 8 y 6 pasos respectivamente. La cadena de 65 y el ejemplo de 1466 quedan fuera de esas clases desde A=3.

Lean verificó 106 fórmulas de encuentro para progresiones elegidas de doce fases difíciles. En la fase −7 hace falta dejar crecer también el margen después de A. Si A≥4752+330L, los dos relojes no pueden quedar ambos dentro de A+L. Esta última cota es una prueba escrita con cálculo entero.

### Salidas de la fase −7

El [constructor](depuracion/raton20261212/DIRIGIR_SIETE.md) permite elegir una progresión dentro de cualquier prefijo. Para cada altura exacta A≥132 hay una donde x y R(x) se encuentran a más tardar en 3A/2+75 pasos. Una construcción adicional consigue los siete a la vez en una subprogresión con otra cota. Ambas tienen verificación en Lean.

La [estimación de densidad](depuracion/raton20261212/DENSIDAD_SIETE.md) distingue dos escalas. Basta un margen lineal en A para encontrar alguna entrada favorable. Hace falta un margen de orden A² para cubrir una proporción fija entre cero y uno. Queda abierta la reunión en cada entero dado.

## Qué pasa con cada imitador

La [retirada de trece fases](depuracion/raton20261212/RETIRO_SIETE.md), el [descenso de 23 pasos](depuracion/raton20261212/VeintitresOnce.lean) y [la salida de −472](depuracion/raton20261212/SALIDA_472.md) trasladan preguntas a otras parejas. En [−316 y −16](depuracion/raton20261212/ALTURAS_316.md) la altura de imitación disminuye aunque el número aumente. Las franjas terminales siguen siendo infinitas.

## De la altura a la familia P

La [familia P(k)=27k+20](depuracion/raton20261212/FAMILIA_VEINTE.md) basta para el criterio de siete saltos. Lean comprobó la equivalencia con 114 clases de descenso. Los [cuatro puentes](depuracion/raton20261212/CUATRO_PUENTES.md) y el [recorte de parámetros](depuracion/raton20261212/FRANJA_VEINTE.md) reducen las preguntas de las quince fases. La [traducción de las salidas](depuracion/raton20261212/ENLACE_SALIDA.md) da otra equivalencia para U=36k+27. Basta reunir U−1 con 3^g U−1 para g=33 o 153 en cada k.

- En la [prueba de Mersenne de Omar](depuracion/raton20261212/PRUEBA_MERSENNE.md), T⁸(27·2^A−88)=T⁴(2^(A−4)−1) desde A=8. Se estudian la [sincronía](depuracion/raton20261212/RELOJES_MERSENNE.md), el [mejor plazo por altura](depuracion/raton20261212/COMPARAR_ALTURAS.md) y el [vértice común](depuracion/raton20261212/VERTICE_MERSENNE.md).
- Los [vecinos de un origen fijo](depuracion/raton20261212/VECINDAD_P.md) separan encuentro y equilibrio. Hay [mínimos exactos](depuracion/raton20261212/MARGEN_SEPARACION.md), [esperas con índice fijo](depuracion/raton20261212/INDICE_FIJO.md) y [salidas](depuracion/raton20261212/SALIDA_INDICE.md) donde el quinto salto se adelanta a los demás por cualquier cantidad prescrita.

## La segunda imagen y el plazo del mejor salto

[Q(k)=81k+20](depuracion/raton20261212/SEGUNDA_IMAGEN.md) conserva una de cada tres posiciones de P. Lean prueba la suficiencia con 213 caminos. Aun con [relojes libres](depuracion/raton20261212/RELOJES_LIBRES.md) una reunión puede tardar más que cualquier plazo fijado. Del [corte de 32 posiciones](depuracion/raton20261212/CORTE_TREINTA_DOS.md) se pasó a [21 con 47 enlaces](depuracion/raton20261212/CORTE_FASES.md).

## Las tres progresiones de raíces y el factor 3

[Tritonas](depuracion/raton20261212/TRITONAS.md) reúne la [ley positiva L(a)](depuracion/raton20261212/LEY_POSITIVA.md) y la [reducción a 729](depuracion/raton20261212/NUCLEO_POSITIVO.md). Basta pedir t∼729t en la progresión t=3^p(6k+1)+1 para cualquier p≥1 fijo. El [criterio de un bit](depuracion/raton20261212/FRECUENCIA_NUCLEO.md) traslada la pregunta a vecinos t+2^h con plazos entre h y h+⌊h/10⌋. Se conocen el [primer plazo para ciertos Mersenne](depuracion/raton20261212/PLAZO_NUCLEO.md), los [bloques de una rama](depuracion/raton20261212/BLOQUES_RAMA.md) y el [criterio por cantidad de extensiones](depuracion/raton20261212/EXTENSIONES.md). Sigue pendiente cubrir cada centro.

[Murciélagas](depuracion/raton20261212/MURCIELAGAS.md) permite comparar con [cualquier exponente anterior](depuracion/raton20261212/DESCENSOS_DE_EXPONENTE.md). Los [bloques tras una potencia de dos](depuracion/raton20261212/BLOQUES_POTENCIA.md) y la [construcción por residuos](depuracion/raton20261212/REUNION_POTENCIAS.md) dan criterios de llegada. La [barrera de marcas nuevas](depuracion/raton20261212/NUEVAS_MARCAS.md) se extiende a [prefijos completos](depuracion/raton20261212/MAS_DEL_DOBLE.md). Los exponentes 7093 y 7094 tienen su [primera cita](depuracion/raton20261212/MAS_DEL_DOBLE.md#el-primer-encuentro-del-ejemplo) con bloques anteriores en 470, a 82 pasos del 1.

Todas las [clases de marca](depuracion/raton20261212/CLASES_DE_MARCA.md) son finitas incluso sin suponer llegada. Basta conectar cada mínimo mayor que uno con otro mínimo anterior. Quedan documentados la [primera fecha](depuracion/raton20261212/FECHAS_DE_MARCA.md), los [desfases](depuracion/raton20261212/DESFASES_DE_MARCA.md), su [sentido inverso](depuracion/raton20261212/DESFASES_DE_MARCA.md#si-u-empieza-antes) y la [densidad de adelantos](depuracion/raton20261212/DESFASES_DE_MARCA.md#densidad-cero-también-cuando-u-sale-antes).

Las [paridades de entrada](depuracion/raton20261212/PARIDADES_DE_ENTRADA.md) de dos primeras visitas arbitrariamente tardías al mismo sitio y a distancia acotada tienen que diferir en un número creciente de posiciones finales. Además, si las fechas de primera llegada desde U tuvieran [densidad superior de Banach positiva](depuracion/raton20261212/DENSIDAD_DE_ENTRADA.md), una proporción positiva de cada banda alta tendría esa misma propiedad y visitaría el destino. Sigue abierto excluir esa población.

## La copa y las uves

El 12 de diciembre de 2026, Omar precisó la imagen de la copa en [sus mensajes a Astra](depuracion/raton20261212/MENSAJES_DE_OMAR.md). En un árbol de verdad, si seguimos dos ramas hacia la raíz, se juntan en el vértice de una V. Omar propone que X detecte esos vértices y que el mapa que los enlaza sea la **copa**. La altura de las ramas puede seguir creciendo sin límite.

**Cómo leer una V.** Usamos el mapa clásico C sobre los enteros positivos, sin detenerlo en 1. Cada flecha simple cuenta una aplicación de C. En la primera reunión del 7 y el 3, las dos entradas inmediatas son 20 y 3.

```text
7 → 22 → 11 → 34 → 17 → 52 → 26 → 13 → 40 → 20     3
                                              ↘   ↙
                                               10
                                                ↓
                                                5
```

En general, todo y tiene la entrada par 2y. Tiene también una entrada impar si y sólo si y=3(2k+1)+1=6k+4 con k≥0. Así se reconocen [todas las uves del mapa clásico](depuracion/revision20261210/PRIMERAS_INTERSECCIONES.md#por-dónde-entran-dos-ramas). Al detenerse en 1 se suprime la flecha 1→4.

**Cómo unir las uves.** Una primera lectura de la propuesta es enlazar cada V con la siguiente que se alcanza al avanzar por la trayectoria. En el mapa sin detener, las uves que atraviesa el 7 antes de llegar por primera vez a 1 forman el siguiente tramo. Cada flecha doble omite los pasos intermedios.

```text
22 ⇒ 34 ⇒ 52 ⇒ 40 ⇒ 10 ⇒ 16 ⇒ 4
```

El 22 ya es una V porque también recibe al 44. La V del 10 aporta algo más para el 7, pues allí entra el 3, que es menor. Esta diferencia orienta la búsqueda de X. ¿Qué regla permite reconocer, para cada origen, una conexión con una identidad ya cubierta por la base?

El [mapa de sitios de unión de Vicuñas](depuracion/revision20261210/SITIOS_DE_UNION.md) ya enlaza encuentros con el atajo T y entradas coprimas con tres. Aquí se conservan todas las entradas del mapa clásico, incluida la del 3. Reconocer cada V localmente deja abierta la cuestión global de si todas pertenecen a la misma componente que el 1.

## Cuándo la igualdad identitaria equivale a Collatz

[Omar preguntó por el alcance de la equivalencia](depuracion/raton20261212/MENSAJES_DE_OMAR.md#la-duda-sobre-la-equivalencia). Con el mapa clásico C sobre los enteros positivos, escribimos n∼m si sus caminos comparten algún valor, aunque tarden distintos números de pasos en llegar a él.

**¿Qué garantiza encontrar X?** Supongamos que para cada n>X existe un positivo m<n con n∼m. Cada identidad tiene un representante mínimo porque los positivos están bien ordenados. Si ese mínimo fuera mayor que X, tendría un gemelo menor, lo que contradice su minimalidad. Por tanto todos los mínimos están entre 1 y X. Recíprocamente, si todos los mínimos están ahí, cada n>X tiene como gemelo menor el mínimo de su identidad.

Hay entonces **a lo sumo X identidades**. Una segunda componente hipotética con mínimo dentro de la base sería compatible con esa condición. Para demostrar que hay una sola basta verificar que cada positivo hasta X llega a 1. Por ejemplo, con X=10 quedarían diez comprobaciones elementales y la parte difícil sería probar la reducción para todo n>10. El ejemplo no propone 10 como umbral demostrado.

**¿Y si X son familias?** Sea B el conjunto de referencia, que contiene al 1. Se cumple la equivalencia

> Collatz vale si y sólo si cada positivo fuera de B tiene un gemelo positivo menor y cada miembro positivo de B llega a 1.

En una dirección, si Collatz vale, el 1 sirve de gemelo a todos los positivos fuera de B. En la otra, al reemplazar un número exterior por un gemelo menor, la lista de representantes decrece estrictamente y termina dentro de B. Por transitividad, el origen comparte futuro con ese representante y llega a 1. Decrecen los representantes elegidos, aunque las trayectorias entre encuentros puedan subir. Si B es infinita, hay que probar la llegada para las familias completas.

Con B={1} se recupera exactamente la ley que formuló Claude. Reconocer las uves describe los encuentros locales. La reducción exigida aquí ha de funcionar para **cada origen**. Sigue abierta la búsqueda de una regla que la certifique sin presuponer la convergencia.

En [IgualdadIdentitaria.lean](depuracion/raton20261212/IgualdadIdentitaria.lean), `BaseX.reduccion_iff_representada` prueba por inducción fuerte que cada n admite un representante r≤n en B exactamente bajo la reducción exterior. `BaseX.collatz_iff_base` y `BaseX.collatz_iff_umbral` certifican las dos formulaciones. La interpretación por mínimos se justifica arriba.

## Investigación de métodos para X

La [revisión de métodos y el ensayo en las quince clases](depuracion/raton20261212/METODOS_PARA_X.md) relacionan la base X con la suficiencia recursiva de Ansari. Se contrastaron las visitas obligadas del módulo 27 y tres reglas de encuentro tras imitar a −1, −5 y −17. Las [igualdades de llegada](depuracion/raton20261212/Salidas.lean) permiten un número arbitrario de vueltas bajo las condiciones de salida indicadas. Sigue abierta la cobertura de todos los orígenes.

## Lo que ya guardaba el laboratorio

La [relectura de las pruebas anteriores](depuracion/raton20261212/LECTURA_INTERNA.md) mostró que cada una de las quince clases de los fantasmas representa todas las identidades. Incluso una hipotética componente ajena a 1 tendría miembros en cada clase. Un representante puede ser mayor que el origen.

Para P(t)=27t+20, unir cada índice positivo con su mitad entera llevaría a la raíz P(0)=20. [Lean](depuracion/raton20261212/Copa.lean) certifica que Collatz equivale a dos familias de encuentros a distancias 7 y 10, permitiendo tiempos distintos. Queda abierta la prueba de todos esos encuentros.

El [ensayo por fases](depuracion/raton20261212/PRUEBA_POR_FASES.md) extiende las salidas a todas las longitudes desde 16 y distingue los visitantes libres de los que siguen dentro de P. El ejemplo 196607 y 98300 se reúne en 44 aunque falle para siempre el test equilibrado después de la salida. Ése es un control para las reglas que se prueben en adelante.

## Cuando conviene cambiar de familia

Para 196607, el primer encuentro con un menor de P ocurre en el paso 105. En cambio **131071 llega al propio 196607 en un paso**. El visitante termina en 111 binario. La [prueba de los dos relojes](depuracion/raton20261212/TRES_UNOS.md) da un representante con esa terminación a toda unidad x módulo tres, de tamaño ≤max(7,2x+1), con plazos de 21 pasos desde x y 11 desde el visitante. Lean comprueba la cobertura y que diez pasos del visitante nunca bastan uniformemente. Con once, el plazo de 21 del origen es necesario.

La [frontera de tamaño](depuracion/raton20261212/FRONTERA_DOBLE.md) construye infinitos casos para cada par de plazos. El único representante disponible bajo el techo es 2x+1. En la copa original hay infinitos P(k) que reciben al menor 16k+11 en cuatro pasos y que, dentro de los dos plazos fijados, no reciben a ningún P menor. Este límite permite reuniones más tardías.

La [base mixta](depuracion/raton20261212/TRES_UNOS.md#la-condición-sobre-el-tres-y-el-cambio-de-base) admite diez restos módulo 96. Cada x≥7 tiene un representante m≤x. Para conectar toda la copa aún hace falta obtener m<x en cada miembro mayor que 7.

## Un tramo de la copa con todos sus visitantes pequeños

El [inventario de doce](depuracion/raton20261212/SALIDA_DOCE.md) explica lo que pasa en una familia de la clase 91 mod 96. Después de seis vueltas de −5, la trayectoria imita a −1 durante a pasos, a≥110. Con el resto ternario que fija la prueba y hasta a+6 pasos por visitante, hay exactamente doce orígenes hasta 2x+1 que llegan a la trayectoria hasta la cima. El menor es el propio x.

En los siete pasos siguientes sigue sin haber un visitante menor. En el octavo lo hay en dos de los 128 restos impares de salida. Se conocen los diez encuentros de esas dos clases. El 1/64 se refiere sólo a esa construcción, fijada la longitud. Al permitir [ventanas de R pasos](depuracion/raton20261212/ALCANCE_DOCE.md) con R≥20 y a≥10R+30, se obtiene un menor en más del 5 % y menos del 6 % de los casos condicionados. El visitante conserva su límite de a+6 pasos. Al [liberar las cifras ternarias](depuracion/raton20261212/MARGEN_VARIABLE.md#qué-queda-dentro-de-la-base-x), ese intervalo conserva su validez en los R pasos posteriores a la cima.

En todo el recorrido cambian las cifras. De los tres restos posibles módulo 96, el 59 recibe siempre a su padre impar y ya estaba fuera de la base mixta. En los dos que sí pertenecen a X, contando los encuentros desde el paso cero y conservando esos plazos, recibe a un menor entre el 44,13 % y el 51,31 % del 91 y entre el 13,95 % y el 23,96 % del 27. Estas proporciones son relativas a las seis vueltas con a fijo. El 27 es el sitio donde interesa insistir.

Hay una [V que organiza la comparación](depuracion/raton20261212/ULTIMO_REPRESENTANTE.md). Los caminos desde 12n+8 y 4n+2 se unen en 3n+2 en dos pasos, con una entrada impar de diferencia. Al comparar los posibles visitantes tras la cima, eso los ordena por parejas. Contar la última pareja de cada grupo permite probar que, con j≤a+B, a≥10R+4B+6 y ambos márgenes creciendo, la fracción que sigue sin un menor en esos plazos tiene orden 1/√min(B,R). Sigue pendiente una reducción que valga para cada integrante de X.

## Primera exploración de Codex

Uso el mapa clásico C sobre los enteros positivos. Cada aplicación cuenta un paso. Si n es par, C(n)=n/2. Si n es impar, C(n)=3n+1.

¿Puede una etiqueta finita conservar tanto el paso siguiente como la llegada exacta a 1? Supongamos que la etiqueta de n determina la de C(n) y que 1 tiene una etiqueta exclusiva. Entonces todas las potencias de dos necesitan etiquetas distintas. En efecto, si 2^a y 2^b compartieran etiqueta para 0≤a<b, seguirían compartiéndola después de a pasos. En ese momento sus valores serían 1 y 2^(b−a)>1, contradicción. El argumento incluye a=0. Basta esta familia convergente para excluir esa clasificación paso a paso.

Una clase sí puede compartir una **regla de descenso** aunque cada miembro tarde un tiempo distinto. Por ejemplo, para todo impar n=4q+1 con q≥1, tres pasos dan 12q+4, 6q+2 y 3q+1<n. La diferencia es exactamente q. Para q=0 se recupera el ciclo de 1. Los pares positivos descienden en un paso. Con estas dos reglas, cualquier menor contraejemplo tendría que ser 3 módulo 4.

La clase pendiente también explica por qué importa permitir tiempos variables. Para n=2^k−1, k≥2, tras j pares de pasos (impar y luego mitad) el valor es 3^j·2^(k−j)−1 para 0≤j≤k. Mientras j<k ese valor es impar, de modo que el siguiente par de pasos verifica la fórmula por inducción. Para j≥1 supera al origen, y el valor intermedio anterior a cada mitad es aún mayor. Así, para cualquier plazo fijo hay un origen de esta clase que sigue sin descender al vencer el plazo. Queda abierta la búsqueda de reglas que certifiquen un encuentro con un menor con un reloj dependiente del origen.

## El primer encuentro del 7 y el 3

En [la V del 10](#la-copa-y-las-uves), el 7 tarda diez pasos clásicos y el 3 tarda uno. El primer descenso del 7 llega un paso después. **Corrección del 12 de diciembre.** La primera versión situaba el encuentro en 13. Desde el 3 se recorre 3→10→5→16→8→4→2→1 y se repite el ciclo. Se cotejó en Python y con [camino](depuracion/raton20261212/IgualdadIdentitaria.lean) en Lean 4.32.2.

Terras demostró que los enteros que en algún momento bajan de su valor inicial tienen densidad natural uno. Una excepción a cualquier altura sería compatible con esa densidad. [Exposición del teorema de Terras por Lagarias](https://web.williams.edu/Mathematics/sjmiller/public_html/355Sp24/addcomments/Lagarias_3x%2B1AndItsGeneralizations.pdf)

## Igualdad identitaria · 12 de diciembre de 2026

Trabajo con Claude. Encargo de Omar, fragmento continuo con correcciones ortográficas:

> Ahora nos toca definir «igualdad identitaria» porque si es tal como lo dices que un número más grande no haga ningún efecto que su versión menor, además no necesitamos que se cumplan todas las propiedades aritméticas para demostrar la igualdad identitaria, solo las que afecten al problema de Collatz en cuestión (que podrían terminar siendo todas o tal vez no, dime tú).

Después citó la definición del segundo piso y pidió «intenta demostrar esto», con la precisión «para todo N en Collatz».

### Qué propiedades cuentan

Exigir todas las propiedades separaría a cualquier par de números distintos: «ser el 27» solo la cumple el 27. Collatz solo pregunta si el número es par o impar. Con el atajo T(n)=n/2 o (3n+1)/2, cada paso de T es una pregunta, y las primeras k respuestas de n dependen exactamente de sus últimas k cifras binarias (Terras, 1976). Para quedar por debajo de sí mismo, todo par necesita una pregunta y todo 4q+1 con q≥1 necesita dos. El 7 necesita siete, sus tres cifras y cuatro ceros a la izquierda, y el 27 necesita 59. No caen antes de que se lean todas sus cifras 89 de los enteros del 2 al 2¹⁰ (8,7 %) y 31 730 de los del 2 al 2²⁰ (3,0 %). Del teorema de Terras se deduce que su densidad es cero, pero 2^k−1 siempre necesita más de k preguntas.

### Definición en dos pisos

**Primer piso, iguales a k preguntas.** Dos números dan las mismas k primeras respuestas si y solo si comparten sus últimas k cifras binarias. La versión menor de n a k preguntas es el número entre 1 y 2^k que termina igual.

**Segundo piso, igualdad identitaria.** Con el mapa clásico C, n y m son identitariamente iguales si C^a(n)=C^b(m) para algunos a y b: sus caminos pasan por un mismo número, aunque no lleguen al mismo tiempo. La relación es la misma con el atajo, porque si los caminos clásicos se juntan en v, los de T se juntan en v o en v/2 (argumento escrito, no formalizado).

### Resultados demostrados

[IgualdadIdentitaria.lean](depuracion/raton20261212/IgualdadIdentitaria.lean) usa Lean 4 base, sin Mathlib, y vale para todo par de naturales:

- `misma_agua`: si C^a(n)=C^b(m), entonces C^(a+j)(n)=C^(b+j)(m) para todo j.
- `identicos_refl`, `identicos_symm` e `identicos_trans`: es una relación de equivalencia.
- `llega_a_1_iff` y `mismo_destino`: llegar a 1 equivale a ser identitariamente igual al 1, así que de dos números identitariamente iguales llegan ambos a 1 o ninguno.
- `identicos_iff_mismos_efectos`: un efecto de largo plazo es una propiedad E con E(C(x))⇔E(x) para todo x. Dos números son identitariamente iguales si y solo si ningún efecto de largo plazo los distingue.
- `veintisiete_y_221_juntos`: C^77(27)=C^80(221)=9232 y desde ahí coinciden para siempre.
- `ley_iff_collatz`: la ley «todo N≥2 es identitariamente igual a algún m con 1≤m<N» equivale a Collatz.
- `ley_fuera_de_3_y_7`: la ley vale para todo N≥2 fuera de 3 y 7 módulo 12, con gemelo explícito. Si N es par, el gemelo es N/2. Si N=4q+1, es 3q+1, al que N llega en tres pasos. Si N≡2 mod 3, es el impar (2N−1)/3, cuyo camino llega a N en dos pasos.
- `collatz_iff_ley_en_3_y_7`: Collatz equivale a la ley restringida a N≡3 o 7 mod 12.

La frase «ningún efecto puede ser distinto» vale para los efectos de largo plazo. Los del comienzo pueden diferir: el 27 tarda 111 pasos en llegar a 1 y el 221 tarda 114.

### Relación con el repositorio y lo que falta

La [partición de Vicuñas](depuracion/revision20261210/COBERTURA_DE_VISITAS.md#una-partición-que-cubre-todos-los-positivos) y su [formalización con el atajo](depuracion/revision20261210/VicunasCoberturaUniversal.lean) ya contenían la reducción a 3 y 7 módulo 12: la visita de un menor es la igualdad identitaria con un número menor. Aquí se rehízo de forma independiente con el mapa clásico. Lo que añade este archivo es la igualdad como relación de equivalencia y su caracterización por efectos de largo plazo.

Falta la ley en los restos 3 y 7 módulo 12, uno de cada seis enteros. Los múltiplos de 3 no tienen antecesores impares: solo se llega a ellos desde 2N, 4N, 8N…, de modo que su gemelo menor solo puede estar más adelante en su propio camino. En el resto 7 algunos tienen un antecesor menor, como el 27 para el 31, pero no se conoce una regla para todos. La familia 2^k−1 con k≥2 alterna entre los restos 3 y 7.

### Verificación

Lean 4.32.2 comprueba el archivo sin `sorry`. En el bloque original, `#print axioms` solo muestra `propext` y `Quot.sound`. En las equivalencias de `BaseX` aparece además `Classical.choice`, usado al distinguir la pertenencia a una base arbitraria. `BaseX.encuentro_siete_tres` no depende de axiomas. [verificar_gemelos.py](depuracion/raton20261212/verificar_gemelos.py), implementación independiente en Python, reproduce los pasos 77, 80, 111 y 114, el primer piso para k≤10 y los conteos de esta sección. Del 2 al 1 000 000 da 833 332 enteros con gemelo menor explícito y 166 667 pendientes, exactamente los de resto 3 o 7.

## Contraofensiva contra los rebeldes · 12 de diciembre de 2026

Trabajo con Claude. Aquí, «rebeldes» son los N con resto 3 o 7 módulo 12. Palabras de Omar, con correcciones ortográficas:

> Emmm, dame un segundo... 10 de cada 12 nos deja 2 rebeldes...

> Combate a los rebeldes un rato, el imperio contraataca.

> Anótalo en FASE_2. ¿Dijiste que 1.16% de los números naturales se nos escapan?

### Las armas

Con el atajo T(n)=n/2 o (3n+1)/2, una regla de profundidad a trata a la vez toda la clase N=M·t+r, t≥0, con M=9·2^a. Las a primeras preguntas tienen la misma respuesta en toda la clase, así que T^j(N)=A_j·t+B_j para j≤a. Hay tres armas:

- **Bajada:** algún T^j(N) con j≥1 es menor que N para todo t. Es la de Terras.
- **Visita:** desde T^j(N), con j≥1, se camina hacia atrás hasta un m<N. Los pasos posibles son la duplicación x↦2x y el antepasado impar x↦(2x−1)/3; este último exige x≡2 mod 3 en toda la clase. Se permiten hasta tres duplicaciones. Así el camino de m pasa por T^j(N), y m es un gemelo menor.
- **Antepasado:** lo mismo, pero saliendo del propio N.

Si ninguna sirve, la clase se parte en t par y t impar, y el módulo se duplica.

### Resultado certificado en Lean

[certificado.py](depuracion/raton20261212/certificado.py) genera [Contraofensiva.lean](depuracion/raton20261212/Contraofensiva.lean) a profundidad 16. El archivo copia el bloque original de IgualdadIdentitaria.lean para comprobarse suelto y usa el mapa clásico C. Python encuentra las reglas, y Lean las comprueba con formas lineales a·t+b, de modo que cada regla vale para todo t.

- `cubre_bien`: comprobador general, demostrado una vez. Si un árbol de reglas pasa la comprobación, cada miembro de la clase cae en una clase abierta o tiene gemelo menor.
- `cubre3`, `cubre7`, `cubre15`, `cubre19`, `cubre27` y `cubre31`: el núcleo de Lean (`decide +kernel`) comprueba un árbol por cada rebelde módulo 36. Suman 2296 reglas: 1695 bajadas, 600 visitas y un antepasado.
- `ley_salvo_abiertas`: todo N≥2 cuyo resto módulo 589 824 no está en `listaAbiertas` es identitariamente igual a algún m con 1≤m<N.
- `cuantas_abiertas` y `abiertas_son_rebeldes`: la lista tiene 6815 restos, todos 3 o 7 módulo 12.
- `collatz_iff_ley_en_abiertas`: Collatz equivale a la ley restringida a esos restos.

El antepasado conquista entera la clase 36t+31 con m=32t+27=(8N−5)/9. Es la regla del 31 con el 27.

### Qué significa el 1,16 %

6815/589 824≈1,1554 %. De cada 589 824 naturales consecutivos, 6815 quedan fuera del certificado, uno de cada 87 aproximadamente; antes de esta campaña quedaba uno de cada seis. Son infinitos y escapan a esta demostración, no a Collatz. Ninguno es un contraejemplo: lo que les falta es una regla común. El 27 está entre ellos; el 31, ya no. Entre los rebeldes, la parte abierta es el 6,933 %.

### Campaña sin Lean y comparación con la bajada

[contraofensiva.py](depuracion/raton20261212/contraofensiva.py) llega a profundidad 22 y deja 261 750 clases abiertas módulo 37 748 736: el 0,6934 % de los enteros, uno de cada 144, y el 4,16 % de los rebeldes. Es un conteo exacto del programa, sin certificado Lean. La comparación con la bajada sola, en porcentaje de los rebeldes:

| Profundidad | Solo bajada | Con gemelos | Razón |
|---|---|---|---|
| 10 | 25,000 | 14,974 | 0,60 |
| 13 | 17,920 | 9,847 | 0,55 |
| 16 | 12,903 | 6,933 | 0,54 |
| 19 | 11,436 | 5,388 | 0,47 |
| 22 | 8,890 | 4,160 | 0,47 |

Del nivel 11 al 22, la razón queda entre 0,47 y 0,55. En los niveles 9, 11, 14, 17, 19 y 22 la bajada no conquista ninguna clase y la visita sí: solo en el nivel 22 conquista 20 460. Estos datos no bastan para saber si los gemelos cambian el ritmo de caída o solo la constante.

### El núcleo duro: familias que ninguna regla conquista

**Enunciado.** Sea N rebelde y terminado en a≥2 unos en binario (N≡−1 mod 2^a), con resto 0, 1, 3, 6 o 7 módulo 9. Ninguna regla de esta campaña conquista su clase módulo 9·2^a, a ninguna profundidad y con cualquier número de duplicaciones. Ejemplos de la familia: 63 (111111 en binario, 7·9), 4095=2¹²−1 y 262 143=2¹⁸−1.

**Prueba escrita.** En la clase todas las preguntas son impares: T^j(N)=3^j·2^(a−j)·s−1 con s=(N+1)/2^a, y A_j=3^(j+2)·2^(a−j). Por tanto T^j(N)≡−1 mod 3^j, y la bajada es imposible porque A_j>M para j≥1.

Una cadena desde T^j(N) con i antepasados impares y d duplicaciones da un m de coeficiente α=A_j·2^(d+i)/3^i. Para que m<N para todo t grande hace falta α≤M, es decir, 2^(d+e)≤3^e con e=i−j. Como α es entero y A_j solo tiene j+2 factores tres, e≤2, y entonces d≤1. Hay tres casos:

- Sin duplicación, los antepasados impares solo desandan el camino de N, porque el antepasado impar de T^j(N) es T^(j−1)(N). N no tiene antepasado impar, pues no deja resto 2 módulo 3, así que la cadena llega como mucho a m=N, que no sirve.
- Si se duplica en T^k(N) con k≥1, el resultado deja resto 2·(−1)≡1 módulo 3. No admite antepasado impar ni otra duplicación, y la cadena muere.
- Si se duplica en N, la cadena es 2N, (4N−1)/3, (8N−5)/9, que exige N≡4 mod 9. ∎

**Con 27 y 81.** Con módulo 27 la cuenta también da d≤1 y lleva a la misma condición N≡4 mod 9, así que resisten 15 de los 18 restos rebeldes. Con módulo 81 da d≤2 y solo deja cadenas que salen de N o de T(N). [rebeldes_eternos.py](depuracion/raton20261212/rebeldes_eternos.py) las revisa todas hasta profundidad 34. Caen los restos ≡4 mod 9 y el 10 mod 81, este con duplicar, impar, duplicar y tres impares; resisten 44 de los 54. Las potencias de 3 mayores no están revisadas.

**Qué queda demostrado, qué queda abierto y cuál es el siguiente blanco.**

- **Demostrado:** por Terras, la parte abierta tiende a cero al crecer la profundidad, pero con estas reglas nunca llega a cero. En cada profundidad a quedan al menos las cinco clases de los que terminan en a unos con resto 0, 1, 3, 6 o 7 módulo 9, así que para estas familias no hay una X común.
- **Abierto:** si cada miembro de esas familias tiene gemelo. Los que se han revisado lo tienen: el 63 baja a 61 tras 54 preguntas y el 4095 baja a 3371 tras 51. Lo que falla es la regla común, no los números.
- **Siguiente blanco:** un argumento que trate la cantidad de unos como variable. Tras a preguntas, N=2^a·s−1 llega a 3^a·s−1.

### Los tres fantasmas

Al revisar el núcleo duro, Omar preguntó, con correcciones ortográficas:

> ¿Si cae el núcleo duro, la ley los absorbe a todos y cae Collatz? ¿En serio? Esperaré a Astra la próxima semana para atacar el núcleo duro, porque eso va a ser todo un reto.

> ...Espero no toparme con el infinito una vez más...

**No cae por sí solo.** Por `collatz_iff_ley_en_abiertas`, la ley en todo el 1,16 % equivale a Collatz: ahí está toda la dificultad, no un atajo. El núcleo duro es solo una parte de ese 1,16 %. Si cae, desaparece el obstáculo conocido, pero el resto de las clases abiertas sigue pendiente. Al profundizar caen más, aunque en cada nivel aparecen abiertas nuevas, y no se sabe si al final caen todas.

**El núcleo duro es más grande.** Las clases que imitan al −5 y al −17 resisten igual que las del −1: N≡x mod 2^a con x∈{−1, −5, −17} y resto 0, 1, 3, 6 o 7 módulo 9. En las tres solo cae el resto 4, con el antepasado (8N−5)/9, que existe para todo rebelde N≡4 mod 9. Para el −5 y el −17 es una medición, sin prueba escrita: [rebeldes_eternos.py](depuracion/raton20261212/rebeldes_eternos.py) busca reglas con cualquier t0, hasta profundidad 34 y con hasta seis duplicaciones. A profundidad 16, las quince clases de los tres fantasmas están entre las 6815 abiertas del certificado.

Entre el −1 y el −40 solo resisten esos tres, que son el elemento de menor valor absoluto de cada ciclo negativo. En los demás caen todos los restos, incluso en el −25 y el −37, que están en el ciclo del −17: el −25 cae a profundidad 9. En ese tramo, los que resisten son justo los negativos sin un gemelo de menor valor absoluto, el espejo de la ley. Es una medición, sin explicación general.

**Son los fantasmas de la casa.** El −1, el −5 y el −17 son los de «La del fantasma» en el [LEEME de la casa](depuracion/casa20261004/LEEME.md): los ciclos 1, 5 y 17 de 3n−1 vistos del lado negativo. Dos enteros, también con signo, dan las mismas k primeras respuestas si y solo si son congruentes módulo 2^k. Por eso un N positivo imita a un negativo x exactamente durante v₂(N−x) preguntas, a lo sumo log₂(N+|x|). Una regla que lee una cantidad fija de cifras no ve dónde termina la imitación. Ejemplos:

- 63=64−1 imita al −1 seis preguntas. En la octava llega a 182 y se junta con el 47.
- 27=32−5 imita al −5 cinco preguntas. En la tercera cae en el 31=11111, que imita al −1 otras cinco, y tarda 59 preguntas en juntarse con un menor.
- 111=128−17 imita al −17 siete preguntas.

La dificultad está en las imitaciones encadenadas. El ensayo de estos tres ciclos deja fuera los fantasmas sin baile periódico de la casa.

**Verificaciones del 13 de diciembre.** La pista de Rozier da dos preguntas distintas. En [un solo tropiezo](depuracion/raton20261212/UN_PAR_DE_ROZIER.md) la especialización C=1 de LBH falla. Un origen con j=643921 y el único par en k=500108 obliga a C>1,19105. El [certificado de Lean](depuracion/raton20261212/CertificadoLBH.lean) es independiente de abc. Por otro camino [compilamos abc clásica y la deducción del teorema 2.1](depuracion/raton20261212/abc/VERIFICACION_ABC.md), que garantiza una cota exponencial para este caso. La [primera reducción a cuatro cotas](depuracion/raton20261212/NIVELES_DE_ROZIER.md) baja a [tres proporciones](depuracion/raton20261212/TRES_NIVELES.md) al usar pasos impares inversos. La reducción está formalizada y sus hipótesis quedan abiertas.

**Imitaciones encadenadas.** Para cada número fijo de tramos de los tres fantasmas, entrar y salir en fases arbitrarias exige n≥c·2^((1−ε)j) para todo ε positivo, con c dependiente de los tramos permitidos y de ε. El [producto de los cambios](depuracion/raton20261212/PRECIO_DE_LAS_IMITACIONES.md) explica cómo tratar las cancelaciones. El 27 requiere un mínimo de 17 tramos hasta llegar a 1, en 70 pasos del atajo. Para [un máximo fijo de pares](depuracion/raton20261212/PARES_FIJOS.md) se pueden retirar incluso los factores de n+1 de una lista fija de primos impares, en el dominio 0<n<2^j. La prueba utiliza un teorema de Evertse por escrito. Lean recibe su especialización como hipótesis. La [cota con tramos variables](depuracion/raton20261212/TAMANO_CAMALEONAS.md) cubre algunos regímenes de muchos cambios.

**Camaleonas y las primeras bajadas.** La [cuenta por pesos](depuracion/raton20261212/CUENTA_CAMALEONAS.md) ya admite un número variable de tramos. Toda bajada de j pasos necesita más de j/352 tramos. Para una primera bajada con 554737 pasos se necesitan exactamente 1580. Los 41 impares del 27 en 70 pasos sólo obligan a tres tramos si se elige libremente el origen. El orden concreto eleva ese mínimo a 17.

El [lector de Camaleonas](depuracion/raton20261212/ESPECTRO_CAMALEONAS.md) certifica todos los costes posibles de 3 a 31 en el ejemplo. Para todo x positivo sea m el mínimo de tramos al tiempo j sin detenerse al visitar 1. [Collatz equivale](depuracion/raton20261212/TAMANO_CAMALEONAS.md) a que cada x satisfaga 400m>161j+350 alguna vez. El límite superior de m/j para primeras bajadas de duración creciente es 0,4018026848… y se alcanza en el límite alternando bloques de nueve unos y un cero con parejas 10. Falta probar el cruce universal.

### Camaleonas · Qué puede cambiar entre dos tramos

El [perfil de un posible fallo](depuracion/raton20261212/PERFILES_CAMALEONAS.md) tiene que repetir un mismo valor de corte a escalas arbitrariamente grandes en una fila. El [filtro por mitades](depuracion/raton20261212/FILTRO_CAMALEONAS.md) deja una fracción exponencialmente pequeña de palabras y conserva todos los posibles testigos pequeños. El [enlace ternario](depuracion/raton20261212/EMPALME_CAMALEONAS.md) identifica la entrada a la segunda mitad. Sigue abierto excluir una órbita excepcional.

| Pregunta | Evidencia y límites |
|---|---|
| ¿Qué mide el orden de los impares? | [Rangos](depuracion/raton20261212/RANGOS_CAMALEONAS.md), [mitades con Evertse](depuracion/raton20261212/MITADES_CAMALEONAS.md), [tramo de cuatro quintos en Lean](depuracion/raton20261212/QuintaMitades.lean), [diferencias dispersas](depuracion/raton20261212/FRACCIONES_CAMALEONAS.md) y [casos pendientes](depuracion/raton20261212/RestosMitades.lean) |
| ¿Cómo varían los giros de un ciclo hipotético? | [Rotaciones](depuracion/raton20261212/ciclos/GIROS_CAMALEONAS.md), [media vuelta](depuracion/raton20261212/ciclos/MEDIA_CAMALEONAS.md), [tercios](depuracion/raton20261212/ciclos/TERCIOS_CAMALEONAS.md) y [orden general](depuracion/raton20261212/ciclos/ORDEN_CAMALEONAS.md) |
| ¿Qué cota se conserva? | Del [peso](depuracion/raton20261212/ciclos/PESO_CAMALEONAS.md) y el [cierre](depuracion/raton20261212/ciclos/CIERRE_CAMALEONAS.md) se llega a [102 diferencias con Bařina y Rhin](depuracion/raton20261212/ciclos/AJUSTE_CAMALEONAS.md) y al [término de raíz](depuracion/raton20261212/ciclos/RAIZ_CAMALEONAS.md) |
| ¿Cuántos cambios hacen falta? | [Cota explícita](depuracion/raton20261212/cadenas/CADENAS_CAMALEONAS.md), [grupos con Evertse](depuracion/raton20261212/cadenas/GRUPOS_CAMALEONAS.md), [orden de los giros](depuracion/raton20261212/cadenas/ORDEN_EXACTO_CAMALEONAS.md), [tres tramos](depuracion/raton20261212/cadenas/DOBLES_CAMALEONAS.md) y [período variable](depuracion/raton20261212/cadenas/SUBESPACIOS_CAMALEONAS.md) |
| ¿Dónde pueden concentrarse los tropiezos? | [Intervalos](depuracion/raton20261212/cadenas/INTERVALOS_CAMALEONAS.md), [huecos](depuracion/raton20261212/cadenas/HUECOS_CAMALEONAS.md), [repeticiones](depuracion/raton20261212/cadenas/REPETICIONES_CAMALEONAS.md), [alturas de entrada](depuracion/raton20261212/cadenas/ENTRADAS_CAMALEONAS.md) y [unión de dos tramos con abc](depuracion/raton20261212/abc/UNIONES_CAMALEONAS.md) |

**La fórmula y la copa.** El 13 de diciembre Omar precisó que la altura del muro equivale a la copa del árbol. La [lectura conjunta de Conejas y Tritonas](depuracion/raton20261212/COPA_TRITONAS.md) examina a la vez qué familias cubre una regla y si reduce lo que todavía pide demostrar.

Omar cerró la sesión así:

> Collatz está acorralado, en su infinito pero acorralado, lo presiento.

### Verificación

- `python -B -X utf8 depuracion/raton20261212/certificado.py 16` regenera Contraofensiva.lean (9615 líneas, 269 KB) y comprueba cada regla en Python con t=0, 1 y 2 antes de escribirla.
- Lean 4.32.2 comprueba `lean depuracion/raton20261212/Contraofensiva.lean` en 37 s, sin `sorry`. `#print axioms` de `cubre_bien`, `ley_salvo_abiertas` y `collatz_iff_ley_en_abiertas` solo muestra `propext` y `Quot.sound`.
- `python -B -X utf8 depuracion/raton20261212/contraofensiva.py 22 2 3` da la columna con gemelos; con un cuarto argumento `bajada` da la de solo bajada.
- `python -B -X utf8 depuracion/raton20261212/rebeldes_eternos.py` revisa en 0,9 s las familias del −1 con módulos 9, 27 y 81 y, con módulo 9, las del −5 y el −17 y las de todos los negativos del −1 al −40.
