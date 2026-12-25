# Avocetas · Registro de resultados de Codex B

[Entrada y alcance](CodexBAvocetas.md) · [Recibo](evidencia/CodexBCrucesFase5.txt) ·
[Generador](control/CodexBAvocetasIndice.py).

R629–2160. Hay 1532 módulos Lean y 5720 consultas
`#print axioms`. Cada fila reproduce la cabecera de una prueba. Las
hipótesis completas y los enunciados se encuentran en el módulo enlazado.
Las notas explican el razonamiento de cada grupo.

## Paridad y emparejamientos

[Ver la explicación](CodexBAvocetasParidad.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R629](cruces/CodexBAvocetasDiferencias.lean) | Una lista de saltos mide la paridad de las excepciones en todos los vértices. El orden de los saltos es libre. | 11 |
| [R630](cruces/CodexBAvocetasProlongacion.lean) | Al cubrir la suma de las dos longitudes, una palabra con dos leyes de diferencias admite una prolongación común única. | 6 |
| [R631](cruces/CodexBAvocetasRitmo.lean) | Dos copias a escalas coprimas convierten cualquier lista fija de diferencias binarias en un periodo acotado. | 8 |
| [R632](cruces/CodexBAvocetasEliminacion.lean) | Al comparar dos escalas se elimina una fila y se conserva una diferencia de las restantes. | 12 |
| [R633](cruces/CodexBAvocetasTriangulo.lean) | Las diferencias entre todas las escalas de la tabla dejan una sola fila. | 4 |
| [R634](cruces/CodexBAvocetasEscalas.lean) | Las potencias mixtas permiten tantas escalas cercanas como filas y dejan sitio para las dos listas de diferencias. | 6 |
| [R635](cruces/CodexBAvocetasVentana.lean) | Una relación binaria en todas las columnas mixtas obliga a la última fila a tener un periodo fijo en ventanas arbitrariamente grandes. | 4 |
| [R636](cruces/CodexBAvocetasColumnas.lean) | Cada pregunta por una clase viaja intacta entre bases. Las sumas binarias también se pueden mover en bloque. | 6 |
| [R637](cruces/CodexBAvocetasLibertad.lean) | Una sola paridad constante en todas las continuaciones obliga a la última pregunta a ser constante en todos los positivos. | 6 |
| [R638](cruces/CodexBAvocetasFranjas.lean) | Basta preguntar una paridad en cada tramo de longitud fija, incluso al restringir los índices a una progresión. | 5 |
| [R639](cruces/CodexBAvocetasPreguntas.lean) | La respuesta de una clase es un bit invariante. Se pueden aislar y sumar las filas elegidas. | 10 |
| [R640](cruces/CodexBAvocetasParidad.lean) | Toda selección finita no vacía de prefijos tendría tramos arbitrariamente largos de cada paridad si hubiera dos clases. | 8 |
| [R641](cruces/CodexBAvocetasParejas.lean) | Se pueden cambiar las parejas después de ver cada sufijo. El emparejamiento completo con reuniones reales bastaría. | 6 |
| [R642](cruces/CodexBAvocetasExcepciones.lean) | Dos parejas pueden tener excepciones. Basta que coincidan sus dos indicadores en una columna por tramo. | 6 |

## Copias por duplicación

[Ver la explicación](CodexBAvocetasCiclos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R643](cruces/CodexBAvocetasCopias.lean) | Al duplicar todas las ramas sólo se puede adelantar una reunión si el extremo de una visita una copia de la otra. | 9 |
| [R644](cruces/CodexBAvocetasCorte.lean) | Se calcula desde qué copia toda excepción para un margen fijo vuelve a repetirse. | 7 |
| [R645](cruces/CodexBAvocetasCertificado.lean) | Dos comprobaciones finitas certifican el primer plazo de un emparejamiento y de todas sus copias. | 5 |
| [R646](cruces/CodexBAvocetasQuince.lean) | Los 45 plazos de la tabla de cuatro prefijos en la fila de las V se repiten al añadir seis bits. | 5 |
| [R647](cruces/CodexBAvocetasTresCambios.lean) | En estas quince columnas copiadas el plazo óptimo exige las tres opciones. Cada una tiene un testigo forzoso. | 8 |

## Reloj necesario y cobertura

[Ver la explicación](CodexBAvocetasParidad.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R648](cruces/CodexBAvocetasDosFases.lean) | Tras la llegada del sufijo a uno, todas las columnas futuras pasan por dos familias explícitas. El reloj del sufijo se separa de su posición. | 6 |
| [R649](cruces/CodexBAvocetasDemora.lean) | Para visitar la órbita de un sufijo resuelto hace falta pagar también el crecimiento durante sus vueltas. | 6 |
| [R650](cruces/CodexBAvocetasPendiente.lean) | Todo reloj que alcance la órbita del sufijo resuelto paga una pendiente adicional. La comparación usa potencias enteras. | 4 |
| [R651](cruces/CodexBAvocetasTramo.lean) | En cualquier progresión hay tantos sufijos fijos consecutivos como se quiera con una misma llegada, un mismo peso y las mismas salidas para todos los prefijos. | 5 |
| [R652](cruces/CodexBAvocetasDecision.lean) | La prueba de un tablero completo a plazo fijado es un algoritmo finito. Se admiten huecos de longitud acotada. | 4 |
| [R653](cruces/CodexBAvocetasCobertura.lean) | La sucesión de decisiones finitas que bastaría y el mínimo crecimiento que cualquier solución por esta vía debe permitir. | 5 |

## Tabla de una órbita periódica

[Ver la explicación](CodexBAvocetasCiclos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R654](cruces/CodexBAvocetasContraccion.lean) | En cualquier órbita positiva acotada, cada bloque de longitud calculable reduce al menos a la mitad la pendiente de la rama. | 7 |
| [R655](cruces/CodexBAvocetasUltimos.lean) | Si una rama alcanza el extremo de otra, basta conservar una ventana final de tamaño fijo. Los dos relojes pueden ser distintos. | 5 |
| [R656](cruces/CodexBAvocetasVentanaCiclica.lean) | Después de recortar se separan el estado finito, el residuo ternario y un único parámetro lineal. | 4 |
| [R657](cruces/CodexBAvocetasDosCoeficientes.lean) | Una comparación de enteros grandes dentro de la ventana equivale exactamente a comparar las dos coordenadas de una firma finita. | 4 |
| [R658](cruces/CodexBAvocetasUmbral.lean) | El corte de la representación es efectivo y lineal en el margen e una vez fijados M y P. | 4 |
| [R659](cruces/CodexBAvocetasRelojCircular.lean) | La fase del ciclo y el residuo se repiten tras un número explícito de vueltas. Para márgenes 0 y 1 basta una vuelta. | 5 |
| [R660](cruces/CodexBAvocetasMascaras.lean) | Para todo sufijo que haya entrado en cualquier ciclo positivo, la máscara completa de éxitos y excepciones se repite desde un corte calculable. | 4 |
| [R661](cruces/CodexBAvocetasRepresentante.lean) | Cada profundidad tiene un representante menor que el corte más un período, simultáneamente para todos los prefijos seleccionados. | 4 |

## Detección de las visitas y adelantos

[Ver la explicación](CodexBAvocetasCiclos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R662](cruces/CodexBAvocetasDetector.lean) | En los relojes cuarto y tercero, la igualdad de dos ramas sólo es posible con origen uno. Se acota el aporte de los términos constantes. | 5 |
| [R663](cruces/CodexBAvocetasOchoRestos.lean) | Los ocho restos resuelven la comparación para todo paso positivo. El bit de peso selecciona la pareja. | 4 |
| [R664](cruces/CodexBAvocetasDosParejas.lean) | Con prefijos 2,3 o 6,9 se reconoce toda visita a uno en la profundidad d, sin suponer que exista alguna. | 6 |
| [R665](cruces/CodexBAvocetasCuatroEstados.lean) | Para cada origen la señal tarda un tiempo desconocido en arrancar o permanece apagada. Después de arrancar, el período es exactamente cuatro. | 7 |
| [R666](cruces/CodexBAvocetasAntesDeLaVuelta.lean) | Cada valor anterior a la visita del sufijo a uno aporta un factor de al menos cuatro tercios a la distancia entre prefijos. | 3 |
| [R667](cruces/CodexBAvocetasLaParejaQueFalla.lean) | Para paso tres módulo ocho no hay encuentro local en cuatro pasos. Los dos extremos quedan por debajo de las visitas anteriores salvo en el borde tres. | 4 |
| [R668](cruces/CodexBAvocetasRelojesLibres.lean) | En una visita a uno y con al menos dos impares, dejar libres los relojes hasta d más cuatro no añade ninguna pareja. | 4 |
| [R669](cruces/CodexBAvocetasElBorde.lean) | El adelanto excepcional del reloj libre sólo puede ocurrir en la segunda visita de una potencia de dos. | 3 |
| [R670](cruces/CodexBAvocetasClasificacion.lean) | En toda visita a uno se clasifican las reuniones hasta d más cuatro. Subir las dos parejas un factor nueve elimina incluso el único borde. | 4 |
| [R671](cruces/CodexBAvocetasFilaDeUves.lean) | En la fila 8+18i, los prefijos 2,3 y 6,9 absorben el factor nueve. Cada visita a uno selecciona exactamente una pareja. | 7 |
| [R672](cruces/CodexBAvocetasTramosQueAlternan.lean) | Bloques fijos de longitud arbitraria alternan las parejas al unísono para siempre. También se puede elegir su fecha de arranque y su peso dentro del umbral anterior. | 3 |
| [R673](cruces/CodexBAvocetasCopiasEnLaFila.lean) | El sufijo 011100 repetido conserva en la fila de las V las señales exactas y todas las reuniones ya comprobadas, incluso los falsos positivos. | 6 |
| [R674](cruces/CodexBAvocetasFalsosPositivos.lean) | La reunión libre puede adelantarse a la visita a uno. Se copian todos los relojes y se certifica el primer plazo en el ejemplo corto. | 6 |

## La ventana final y el reflejo

[Ver la explicación](CodexBAvocetasBordes.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R675](cruces/CodexBAvocetasDosRazones.lean) | En una ventana de cuatro pasos, con el origen entre cero y el paso, sólo caben dos razones de pendientes. | 5 |
| [R676](cruces/CodexBAvocetasExtremoOpuesto.lean) | Una reunión en los relojes segundo y cuarto sólo puede venir de una unidad antes del extremo opuesto. | 3 |
| [R677](cruces/CodexBAvocetasVentanaDeCuatro.lean) | Para un paso que sea potencia de tres al menos nueve, la ventana de cuatro pasos sólo ve las dos unidades extremas y sólo con exponente par. | 6 |
| [R678](cruces/CodexBAvocetasReflejo.lean) | Al mirar desde el otro borde aparece el mapa con signo menos. Las dos distancias conservan la misma paridad durante d pasos. | 6 |
| [R679](cruces/CodexBAvocetasPesoReflejado.lean) | En los dos extremos coinciden los contadores de impares. Una vez que la distancia derecha llega a uno, suma un impar por paso. | 2 |
| [R680](cruces/CodexBAvocetasDosBordes.lean) | En toda la fila de las V, una cita dentro de los cuatro pasos finales se explica por la señal exacta o por una llegada desde la derecha. Son excluyentes. | 6 |
| [R681](cruces/CodexBAvocetasTodasLasExcepciones.lean) | Toda excepción de la ventana final se copia en una columna válida a cada segundo nivel. En los niveles intermedios no hay ninguna reunión en esa ventana. | 7 |

## Cuántas excepciones son nuevas

[Ver la explicación](CodexBAvocetasBordes.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R682](cruces/CodexBAvocetasReducirExcepciones.lean) | En coordenadas derechas se puede quitar una vuelta de dos niveles o quitar seis mitades. Se conserva exactamente el indicador. | 8 |
| [R683](cruces/CodexBAvocetasSiempreNuevas.lean) | Hay excepciones sin ninguna de las dos predecesoras a profundidades arbitrarias. Se da una familia explícita cada dieciocho niveles. | 6 |
| [R684](cruces/CodexBAvocetasLevantarElReflejo.lean) | El mapa de signo menos tiene su propia ley de levantamiento. La cuenta de impares se conserva al añadir bits por la izquierda. | 4 |
| [R685](cruces/CodexBAvocetasTreintaYCinco.lean) | Cincuenta y cuatro certificados llevan cualquier unidad a una posición derecha irreducible por seis mitades. En los treinta y cinco pasos se consumen dos impares. | 3 |
| [R686](cruces/CodexBAvocetasAjusteDeParidad.lean) | Se envía cada llegada del nivel h a una excepción nueva del nivel h más treinta y seis. El valor de partida se recupera sin ambigüedad. | 5 |
| [R687](cruces/CodexBAvocetasDosArboles.lean) | Se enumeran exactamente todos los antecedentes de un punto en tiempo dado, tanto para T como para el mapa reflejado. Los hijos no se solapan. | 6 |
| [R688](cruces/CodexBAvocetasMasa.lean) | Una desigualdad local entre pesos enteros se propaga a todo el árbol sin pérdidas por multiplicidad. | 4 |
| [R689](cruces/CodexBAvocetasPesosOchentaYUno.lean) | Dos certificados enteros se comprueban en 243 restos por signo. Los múltiplos de tres reciben peso cero. | 4 |
| [R690](cruces/CodexBAvocetasConteoDeUnidades.lean) | En los dos árboles, el número de antecedentes no divisibles por tres está acotado por dos exponenciales de bases 33/25 y 34/25. | 4 |
| [R691](cruces/CodexBAvocetasCuantasNacen.lean) | Cada nivel suficientemente alto añade exponencialmente muchas excepciones que no proceden de las dos reglas de copia. | 4 |
| [R692](cruces/CodexBAvocetasColumnasVisibles.lean) | Para toda la familia de escalas k, dos pruebas bastan por columna. Sus éxitos se inyectan en las dos listas de antecedentes. | 5 |
| [R693](cruces/CodexBAvocetasDosExponenciales.lean) | El número de nacimientos crece exponencialmente y la fracción del tablero visible en esa misma ventana tiende a cero con cota explícita. | 5 |
| [R694](cruces/CodexBAvocetasCuadrados.lean) | Desde la profundidad cincuenta y cuatro sobran más bloques de longitud dos a la parte entera de d entre dos que columnas visibles, incluso reservando el primer bloque. | 3 |
| [R695](cruces/CodexBAvocetasHuecoExponencial.lean) | En toda profundidad al menos 54 hay un bloque diádico positivo de longitud 2^⌊d/2⌋ sin un solo acierto, para todos los k a la vez. | 2 |

## Primer plazo de cada copia

[Ver la explicación](CodexBAvocetasCiclos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R696](cruces/CodexBAvocetasPlazoDeCualquierCopia.lean) | Basta mirar la trayectoria original hasta el primer plazo H para decidir el plazo de cualquier copia. Se incluyen visitas cíclicas y múltiplos directos. | 6 |
| [R697](cruces/CodexBAvocetasUnSaltoPorSentido.lean) | Todos los adelantos en un sentido terminan en una misma fecha. Basta almacenar el de menor reloj inicial. | 4 |
| [R698](cruces/CodexBAvocetasMeseta.lean) | Fuera de los ciclos, la primera fecha de una reunión crece con la copia sólo después de una posible meseta. | 3 |
| [R699](cruces/CodexBAvocetasCuatroDuplicaciones.lean) | La pareja 62 y 926 conserva el coste quince durante cuatro duplicaciones y luego paga exactamente r más once. | 5 |

## Todos los relojes de la pareja geométrica

[Ver la explicación](CodexBAvocetasBordes.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R700](cruces/CodexBAvocetasPesoDeUnaPalabra.lean) | La suma de los pesos 26 por impar y 15 por par es 41^n en una vuelta de 2^n posiciones, también en progresiones de paso impar. | 4 |
| [R701](cruces/CodexBAvocetasPalabrasCargadas.lean) | Una comparación de cuadrados acota por 2 por (31/16)^n el número de palabras que no pueden bajar mucho. | 3 |
| [R702](cruces/CodexBAvocetasDesfase.lean) | Si una rama temprana encuentra el extremo de otra, debe compensar la pendiente. El número de impares del tramo no puede ser pequeño. | 4 |
| [R703](cruces/CodexBAvocetasCuantasEscalas.lean) | Aunque se acepten todas las potencias de tres, en una reunión de desfase n basta considerar un exponente adicional a lo sumo n más uno. | 2 |
| [R704](cruces/CodexBAvocetasUnaEntradaPorResto.lean) | Fijado el desplazamiento, un resto binario admite a lo sumo una entrada de cada reunión. No se presupone ningún límite sobre su órbita. | 5 |
| [R705](cruces/CodexBAvocetasReducirLaFechaTemprana.lean) | Cada reloj anterior al comienzo de la ventana da una ecuación con una sola escala combinada, acotada en función de d. | 4 |
| [R706](cruces/CodexBAvocetasLibreEnEscalaFinita.lean) | La unión sobre todos los exponentes y ambos relojes se decide con d más siete exponentes. Se conserva la escala combinada para el conteo. | 4 |
| [R707](cruces/CodexBAvocetasCuantasColumnasPorEntrada.lean) | Para cada valor a la fecha j se cuentan todas las columnas posibles de V con una misma cota uniforme. | 3 |
| [R708](cruces/CodexBAvocetasPorDesfaseYEscala.lean) | Las columnas se agrupan por el resto de la rama en el reloj temprano. Al sumar se conserva el ahorro de 22 frente a 31 por paso anterior. | 3 |
| [R709](cruces/CodexBAvocetasTodasLasTempranas.lean) | Se suman las dos orientaciones, todas las escalas y todas las fechas anteriores a la ventana. La pérdida adicional es sólo lineal en d. | 5 |
| [R710](cruces/CodexBAvocetasRelojesCompletos.lean) | Todos los k y todos los relojes desde cero hasta d más cinco. La fracción de columnas que dan alguna reunión decrece al menos exponencialmente salvo un factor lineal. | 3 |
| [R711](cruces/CodexBAvocetasDesdeSetecientosCuatro.lean) | Dos umbrales enteros permiten exigir huecos de longitud exponencial aun con ambos relojes completos y todos los prefijos escalados. | 6 |
| [R712](cruces/CodexBAvocetasNingunaParejaEscalada.lean) | Un bloque entero elude todos los exponentes y ambos relojes hasta d más cinco. A partir de 704 hay una cota de longitud y desde 1504 se mejora. | 4 |
| [R713](cruces/CodexBAvocetasInstalarUnDestino.lean) | Todo destino elevado y admisible de la fecha j se coloca simultáneamente en tantas columnas V consecutivas como se desee, a profundidad j más g. | 2 |
| [R714](cruces/CodexBAvocetasLejosDeAmbosBordes.lean) | Dos desigualdades estrictas en la fecha temprana excluyen toda la familia de ventanas locales, con independencia del exponente elegido. | 3 |
| [R715](cruces/CodexBAvocetasUnaColisionQueSeLevanta.lean) | Una colisión temprana con dos incrementos compatibles proporciona otras del mismo desfase y peso previo arbitrariamente alto. | 4 |
| [R716](cruces/CodexBAvocetasTramosFueraDeLaVentana.lean) | Toda semilla compatible ocupa bloques arbitrariamente largos en cada profundidad suficiente, con la misma reunión y sin ninguna cita local. | 2 |
| [R717](cruces/CodexBAvocetasNueveYDiez.lean) | Las columnas observadas en d igual a 8 y 11 producen dos familias de bloques de citas libres con desfases nueve y diez, en sentidos contrarios. | 6 |

## Decisión por desfase y fases de aparición

[Ver la explicación](CodexBAvocetasDesfases.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R718](cruces/CodexBAvocetasRuedaDelPeso.lean) | Módulo cualquier entero positivo m hasta 3^n, las potencias de tres son periódicas desde el exponente n con período a lo sumo m. | 3 |
| [R719](cruces/CodexBAvocetasRestosDeUnaRecta.lean) | Al cambiar de potencia alta se conservan las desigualdades estrictas de cada extremo. La recta puede tener pendiente cero o negativa. | 4 |
| [R720](cruces/CodexBAvocetasConservarElInterior.lean) | El mismo corte funciona para las dos distancias, incluido cualquier margen extra que se haya pedido. | 2 |
| [R721](cruces/CodexBAvocetasLaRectaDelEncuentro.lean) | Para un residuo binario fijo la ecuación del encuentro es una recta entera. El módulo del cambio se reduce a la diferencia de pendientes. | 4 |
| [R722](cruces/CodexBAvocetasCambioDeExponente.lean) | Cambiar la escala por otra alta del mismo resto conserva la validez del encuentro y su palabra binaria. | 4 |
| [R723](cruces/CodexBAvocetasCicloDelDesfase.lean) | Un testigo de peso alto equivale a infinitos pesos, y a un testigo dentro de una banda finita calculada antes de la búsqueda. | 3 |
| [R724](cruces/CodexBAvocetasUnCandidato.lean) | Cada resto de entrada y cada estado de la escala determinan un único candidato. Se verifica directamente y se rechazan cocientes no enteros. | 3 |
| [R725](cruces/CodexBAvocetasSoloResiduos.lean) | Se avanza multiplicando un resto por tres. Una escala pequeña del mismo resto evita construir 3^w para cada peso. | 3 |
| [R726](cruces/CodexBAvocetasDecisionDeUnDesfase.lean) | Con dos prefijos y un desfase fijos, se prueban como máximo 6^n candidatos para decidir la existencia de pesos arbitrariamente altos. | 4 |
| [R727](cruces/CodexBAvocetasUnaColumnaDePesoAlto.lean) | Todo bloque de 2^w índices de la fila contiene un viajero con al menos w impares en cuanto se han dado w más uno pasos. | 4 |
| [R728](cruces/CodexBAvocetasDelBitAlTramo.lean) | La respuesta afirmativa del algoritmo se instala en todos los niveles suficientemente altos. El margen mide ambas distancias a la fecha j. | 3 |
| [R729](cruces/CodexBAvocetasUnBloqueDecide.lean) | Un bloque finito de tamaño prescrito obliga a repetir bloques tan largos como se quiera. Si la tabla falla, todas las apariciones tienen peso anterior acotado. | 6 |
| [R730](cruces/CodexBAvocetasUnImparEnDiecinueve.lean) | A los diecinueve pasos, cada unidad ternaria se alcanza desde una V de índice positivo con un solo impar. En cuatro pasos se añade otro impar desde una unidad. | 4 |
| [R731](cruces/CodexBAvocetasCuatroPorImpar.lean) | Una entrada de peso positivo se instala en todas las fechas a partir de 4w+15. La desigualdad del extremo derecho basta para que el índice quepa. | 4 |
| [R732](cruces/CodexBAvocetasSeisFechasSinImpares.lean) | El peso cero se lee en una sola de seis fases, incluso si apareció originalmente en el índice cero. | 4 |
| [R733](cruces/CodexBAvocetasLaParteBaja.lean) | La tabla para los pesos pequeños examina un candidato por resto. En peso cero también se contrasta la fase del reloj. | 3 |
| [R734](cruces/CodexBAvocetasLaFechaDeUnaExcepcion.lean) | Cualquier aparición, incluso en el índice cero, activa su casilla. La tabla da testigos positivos en todas las fechas suficientemente altas de esa fase. | 5 |
| [R735](cruces/CodexBAvocetasSeisCasillas.lean) | Seis respuestas deciden la existencia a cualquier altura. La máscara es exacta después de un corte explícito, más corto cuando fallan las rachas largas. | 6 |
| [R736](cruces/CodexBAvocetasCuatroVeredictos.lean) | Con desfase cinco se dan los cuatro casos. Se calculan las tablas dentro del núcleo de Lean. | 8 |
| [R737](cruces/CodexBAvocetasCatalogoDeDestinos.lean) | Si fallan los bloques grandes se puede listar exactamente el peso y el destino de toda excepción. Se calculan dos catálogos completos. | 4 |

## Conteo por peso y diferencias

[Ver la explicación](CodexBAvocetasConteo.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R738](cruces/CodexBAvocetasCuentaDeUnaFibra.lean) | Se cuenta cada índice una vez, incluido el cero. El primer paso fijo de V lleva a 4+9i y no consume impares. | 5 |
| [R739](cruces/CodexBAvocetasDosSumandos.lean) | Recurrencia exacta por la última paridad, con un sumando de peso menor y sin restas en el conteo. | 4 |
| [R740](cruces/CodexBAvocetasPeriodoDeUnDestino.lean) | Basta el resto del destino módulo nueve por tres a la potencia del peso. Una vuelta de los doses funciona a la vez para todos los pesos menores. | 3 |
| [R741](cruces/CodexBAvocetasSumasDeBinomiales.lean) | Una suma de binomiales con coeficientes naturales se integra mediante la regla de Pascal. El grado aumenta a lo sumo en uno. | 4 |
| [R742](cruces/CodexBAvocetasDeterminarElConteo.lean) | Los d+1 primeros valores de una suma de binomiales de grado a lo sumo d determinan todos los demás. Se puede sumar una familia finita. | 4 |
| [R743](cruces/CodexBAvocetasCadaPesoEsUnCuasipolinomio.lean) | Al dar una vuelta entera, la rama de sólo pares reproduce el conteo anterior. Las restantes ramas aportan una diferencia de grado menor. | 3 |
| [R744](cruces/CodexBAvocetasLasFibrasDelCatalogo.lean) | Con el bit apagado, los índices de una fecha positiva son la unión disjunta de las fibras de la lista. Se incluye el índice cero. | 4 |
| [R745](cruces/CodexBAvocetasConteoDeLasExcepciones.lean) | El máximo peso de la lista da un grado y un período. Bastan los primeros (W+1) períodos para conocer exactamente todas las fechas positivas. | 3 |
| [R746](cruces/CodexBAvocetasDosRamasPorOchoPasos.lean) | Para cualquier unidad, se puede doblar el número de orígenes al conceder ocho pasos y un impar. La estimación es uniforme en el destino. | 4 |
| [R747](cruces/CodexBAvocetasMuchasEnCadaFecha.lean) | Una respuesta positiva para las rachas obliga a una cota exponencial en todas las fechas altas. El desfase, el margen y los prefijos permanecen fijos. | 2 |
| [R748](cruces/CodexBAvocetasPocasEnCadaFecha.lean) | Cada par de la lista admite a lo sumo un origen por palabra binaria. Se obtiene una cota polinómica sin calcular los coeficientes. | 2 |
| [R749](cruces/CodexBAvocetasLaCifraQueDecide.lean) | Una sola fecha explícita separa los dos regímenes de conteo. También equivale a pedir crecimiento exponencial en todos los niveles grandes. | 5 |
| [R750](cruces/CodexBAvocetasUnaMasEnDieciocho.lean) | Para un destino unidad y un impar, cada vuelta de dieciocho fechas añade un origen, sin excepción en las primeras fechas. | 4 |
| [R751](cruces/CodexBAvocetasDiferenciasDeUnConteo.lean) | Diferencias finitas enteras. La recurrencia del último paso y la vuelta del destino se conservan a cada orden. | 5 |
| [R752](cruces/CodexBAvocetasDosAportesEnSeis.lean) | En seis fechas, dos posiciones del último impar dejan otra unidad ternaria para continuar. Esto calcula exactamente el crecimiento de la diferencia superior. | 5 |
| [R753](cruces/CodexBAvocetasLaDiferenciaSuperior.lean) | En cada peso positivo, la diferencia de orden máximo es uniforme en todas las fases y todos los destinos unidad. | 4 |
| [R754](cruces/CodexBAvocetasQuePesosDesaparecen.lean) | Las diferencias de orden mayor que el peso se anulan. Al orden del máximo peso sólo queda la última capa de la lista. | 3 |
| [R755](cruces/CodexBAvocetasGradoExactoDelCatalogo.lean) | Cada destino de peso máximo aporta la misma constante positiva. Los de peso menor no contribuyen a esa diferencia. | 3 |

## Recorte e inserción de pares

[Ver la explicación](CodexBAvocetasConteo.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R756](cruces/CodexBAvocetasInsertarPares.lean) | Antes de la fecha t hay u impares. Insertar seis por tres a la u pasos pares tiene un único efecto explícito en el índice de la V. | 5 |
| [R757](cruces/CodexBAvocetasReconstruirLaCola.lean) | Hasta el corte se conservan las paridades. Dentro de la inserción son todas pares. Desde el empalme se recupera el mismo valor en cada paso. | 4 |
| [R758](cruces/CodexBAvocetasRecortarElIndice.lean) | Si se ven los pares necesarios, la resta en el índice nunca sale del dominio. El origen recuperado vuelve a producir el índice grande. | 3 |
| [R759](cruces/CodexBAvocetasApareceUnTramoRecortable.lean) | Si no aparece una tanda completa de pares entre impares, la longitud total es menor que la suma de los períodos permitidos. | 4 |
| [R760](cruces/CodexBAvocetasLasOperacionesDelCatalogo.lean) | Una lista finita de cortes se lee de derecha a izquierda. Un corte fuera de rango deja los datos intactos. La operación conserva exactamente el destino y el peso. | 3 |
| [R761](cruces/CodexBAvocetasTodoVieneDeUnaSemilla.lean) | Todo recorrido admite una reducción a una semilla con la misma llegada y el mismo peso. La reconstrucción devuelve la fecha y el índice originales. | 2 |
| [R762](cruces/CodexBAvocetasTodasLasExcepcionesPorInsercion.lean) | Para la rama de peso acotado, las semillas tienen fechas positivas a lo sumo 3 por 3^(W+1) menos 3. Se obtienen todos los índices y sólo ellos. | 3 |
| [R763](cruces/CodexBAvocetasCuandoBastaUnaLista.lean) | Una familia finita de semillas bajo inserciones existe exactamente cuando el bit está apagado. Un testigo de peso arbitrariamente alto impide cualquier lista así. | 4 |

## Cuatro viajeros y cuatro relojes

[Ver la explicación](CodexBAvocetasCuatro.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R764](cruces/CodexBAvocetasUnaSolaPotenciaDeDos.lean) | Si ninguno de los dos enteros es múltiplo de cuatro, al cancelar las potencias de dos queda a lo sumo un factor dos en un solo lado. | 3 |
| [R765](cruces/CodexBAvocetasLasDosRazonesRestantes.lean) | Entre uno y tres, con a lo sumo un dos y potencias de tres, sólo caben tres medios y dos. | 5 |
| [R766](cruces/CodexBAvocetasCuatroEnProgresion.lean) | Cuatro términos en progresión. Un prefijo múltiplo de cuatro deja fuera a los otros tres cuando el paso es impar. | 5 |
| [R767](cruces/CodexBAvocetasLaProgresionImposible.lean) | Si una pendiente de reunión usa al menos tres doses, ninguna otra pareja puede compartir la misma progresión límite, incluso con los dos relojes iguales. | 3 |
| [R768](cruces/CodexBAvocetasLaConstanteDeUnaPalabra.lean) | En una palabra binaria de n pasos el resto aditivo alcanza su máximo cuando todos son impares. Se usa la cota ajustada en los dos relojes. | 4 |
| [R769](cruces/CodexBAvocetasNormalizarLaPrimeraPareja.lean) | La primera reunión da una progresión de paso impar al separar el múltiplo de la escala del resto pequeño. Se admiten ambos signos de la pendiente. | 3 |
| [R770](cruces/CodexBAvocetasDosErroresAcotados.lean) | Al multiplicar por el paso de la progresión se separa el múltiplo de C. Aun después de igualar denominadores, el error no supera dos por dieciocho a la n. | 3 |
| [R771](cruces/CodexBAvocetasLaSegundaPareja.lean) | Una segunda igualdad con fechas independientes fuerza igualdad de las pendientes cuando la distancia entre las entradas supera cuatro por dieciocho a la n. | 2 |
| [R772](cruces/CodexBAvocetasCotaParaDosParejas.lean) | Para cuatro puntos consecutivos y dos parejas, una igualdad entre las fechas n y cero fuerza un paso de la progresión a lo sumo 4 por 18^n si n es al menos tres. | 3 |
| [R773](cruces/CodexBAvocetasRectasDeCuatroRelojes.lean) | Se escribe x=r+16X y C=c+16(X+Z) con r<c≤r+16. Las dos incógnitas X y Z son naturales. Cada encuentro de los cuatro últimos pasos da una recta. | 3 |
| [R774](cruces/CodexBAvocetasComprobarElPaso.lean) | Se filtran las rectas que no cortan el cuadrante. Para dos posibles reuniones se calcula la separación necesaria o se conserva el caso degenerado. | 2 |
| [R775](cruces/CodexBAvocetasTablaDeLasDosReuniones.lean) | El último tiempo se puede fijar en cuatro. Se examinan las dos orientaciones, con un máximo de diez ecuaciones por pareja y por casilla. | 3 |
| [R776](cruces/CodexBAvocetasUnSoloEmparejamientoLocal.lean) | En los cuatro pasos finales y con separación múltiplo de nueve sólo se emparejan 1, 10, 19 y 28. | 3 |
| [R777](cruces/CodexBAvocetasElRelojMasTemprano.lean) | Se prolonga cada cita hasta un extremo y se retira un paso común, salvo cuando ya se usa la fecha cero. | 3 |
| [R778](cruces/CodexBAvocetasElPesoDeLasDosParejas.lean) | En una ventana de K más cuatro pasos, dos citas disjuntas imponen peso a lo sumo 2K más 9. Las cuatro fechas son libres dentro de la ventana. | 5 |
| [R779](cruces/CodexBAvocetasVentanaSobreLaFila.lean) | A profundidad d=j+K, se permiten por separado los cuatro relojes entre j+1 y d+5. Las columnas válidas equivalen a las dos desigualdades sobre el destino. | 6 |
| [R780](cruces/CodexBAvocetasSemillasParaLosCuatroPrefijos.lean) | Todas las excepciones de cualquier ventana fija, con las tres formas de emparejar, son exactamente las inserciones de una lista finita calculable. | 3 |
| [R781](cruces/CodexBAvocetasElIntervaloDeUnaPalabra.lean) | Con a impares en n pasos, el resto aumenta como máximo hasta 2^(n-a) por (3^a−2^a). Se alcanza poniendo primero todos los pares. | 3 |
| [R782](cruces/CodexBAvocetasEliminarLaEntrada.lean) | Al eliminar el origen de las dos rectas se obtiene un intervalo necesario para C por el determinante. Funciona también si éste se anula. | 4 |
| [R783](cruces/CodexBAvocetasLosTresPesosDelFiltro.lean) | Durante K pasos todas las entradas tienen la misma paridad. Las diferencias de peso sólo pueden acumularse en los últimos cuatro pasos. | 3 |
| [R784](cruces/CodexBAvocetasElFiltroDelDeterminante.lean) | Condiciones enteras necesarias para ambas reuniones, sin división por una pendiente ni por el determinante. | 1 |
| [R785](cruces/CodexBAvocetasLosTresOrigenes.lean) | Se comprueban los tres orígenes de los dos encuentros. Cada origen adicional tendría que usar el tiempo cero en una de las parejas. | 5 |
| [R786](cruces/CodexBAvocetasLaPreguntaPorUnCuartoOrigen.lean) | La clasificación por tres familias hasta una altura se reduce exactamente a excluir nacimientos distintos. El criterio deja libre el número de impares. | 5 |
| [R787](cruces/CodexBAvocetasLaPruebaFinitaPorVentana.lean) | Se decide si hay un origen distinto examinando un número finito de pesos y destinos. La búsqueda por intervalos puede acelerar este control literal. | 2 |
| [R788](cruces/CodexBAvocetasDeUnOrigenALaFila.lean) | Todo destino unidad de la ventana tiene un representante real de profundidad a lo sumo 9K+50. También lo tiene por encima de cualquier altura prefijada. | 3 |
| [R789](cruces/CodexBAvocetasNoSeOcultaAlAmpliar.lean) | Si el primer origen disponible es nuevo, abrir la ventana aún más no lo convierte en uno de los tres. La afirmación vale en ambos bordes del rango. | 3 |
| [R790](cruces/CodexBAvocetasLasTresFormasEnLaV.lean) | Para los relojes completos, las tres familias se leen en V. Dos son potencias de dos. La tercera llega a 152 con dos impares en d menos uno pasos. | 2 |
| [R791](cruces/CodexBAvocetasLaClasificacionYUnaCuarta.lean) | Toda cuarta familia se ve en la fila con todos los relojes permitidos, a profundidad acotada en función de K y también tan arriba como se quiera. | 5 |
| [R792](cruces/CodexBAvocetasOSiempreExcepciones.lean) | Basta descartar cuartas familias a partir de cualquier altura. Una sola excepción fuera de las tres clases obliga a excepciones en alturas arbitrarias. | 3 |

## Las tres familias de columnas

[Ver la explicación](CodexBAvocetasSemillas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R793](cruces/CodexBAvocetasTresFirmasEnUnaFecha.lean) | Las tres familias se reconocen en una sola fecha d menos uno. Quedan dos destinos de peso cero y uno de peso dos. Todos los índices caben. | 5 |
| [R794](cruces/CodexBAvocetasCincuentaYCuatro.lean) | El conteo de las tres familias tiene segunda diferencia exactamente 54 al espaciar los niveles de 54 en 54, desde la profundidad dos. | 3 |
| [R795](cruces/CodexBAvocetasLaCuartaSeRepite.lean) | Toda cuarta familia reaparece seis niveles más arriba conservando su identidad. La multiplicación por 64 conserva por separado cada una de las tres firmas. | 6 |
| [R796](cruces/CodexBAvocetasSeisConteosSeguidos.lean) | Seis conteos exactos seguidos descartan toda excepción anterior desde la profundidad dos. La clasificación completa equivale a que ese control pase arbitrariamente arriba. | 4 |
| [R797](cruces/CodexBAvocetasLaFechaDelPrimerImpar.lean) | Descomposición exacta de un recorrido de peso positivo en su primer impar y el recorrido restante. Incluye el recíproco de la ecuación. | 3 |
| [R798](cruces/CodexBAvocetasLasTresTandasDePares.lean) | Con exactamente dos impares la ecuación afín es suficiente además de necesaria. Los tres parámetros son los números de pares antes, entre y después. | 3 |
| [R799](cruces/CodexBAvocetasIndiceDeLaTerceraFamilia.lean) | El resto módulo 81 determina si hay un índice para las tres tandas. De haberlo, una división exacta proporciona ese índice. | 4 |
| [R800](cruces/CodexBAvocetasSeisDieciochoYCincuentaYCuatro.lean) | Las tres longitudes de tandas se reducen de manera independiente. La equivalencia no requiere una cota sobre la profundidad. | 6 |
| [R801](cruces/CodexBAvocetasCientoOchoSemillas.lean) | Para cada uno de los 108 pares de residuos iniciales hay un único residuo final. Basta una fila de dieciocho números y seis rotaciones. | 5 |
| [R802](cruces/CodexBAvocetasNoHayDosCodigos.lean) | La fecha y el índice determinan las tres tandas. La menor potencia de dos localiza el primer impar y la siguiente localiza el segundo. | 3 |
| [R803](cruces/CodexBAvocetasElCodigoCompletoDeLosDosImpares.lean) | Los índices de peso dos y destino 152 están en biyección con una semilla de 108 y tres repeticiones libres. | 3 |
| [R804](cruces/CodexBAvocetasDosSemillasDePotencias.lean) | Las dos familias de peso cero comparten el mismo índice y ocupan dos fechas consecutivas de cada seis. | 3 |
| [R805](cruces/CodexBAvocetasLasCientoDiezSemillas.lean) | Dos semillas de peso cero y ciento ocho de peso dos generan emparejamientos auténticos. Una excepción fuera de ellas se repetiría. | 4 |
| [R806](cruces/CodexBAvocetasNingunaSemillaSobra.lean) | Las 110 semillas dan columnas válidas. No hay solapamiento entre códigos y la parametrización es inyectiva en fecha e índice. | 4 |

## Nueve orígenes más y una excepción en cada nivel desde 72

[Ver la explicación](CodexBAvocetasDoce.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R807](cruces/CodexBAvocetasLaCuartaEnSetenta.lean) | La columna de índice 11767897353 da un emparejamiento fuera de las 110 semillas en profundidad 70. La misma columna vuelve con otras parejas en profundidad 73. | 6 |
| [R808](cruces/CodexBAvocetasNueveOrigenesAdicionales.lean) | La misma llegada X certifica nueve orígenes distintos, de pesos cero a cuatro. Ninguno es heredado de una ventana más corta. | 7 |
| [R809](cruces/CodexBAvocetasCadaLlegadaALaCuarta.lean) | Cada llegada a X con una de las nueve firmas da una columna fuera de las tres familias. Tres ejemplos dan dos fechas cada uno. | 3 |
| [R810](cruces/CodexBAvocetasDesdeSetentaYDos.lean) | Hay excepciones al catálogo inicial en cada profundidad desde 72. El conteo real supera entonces siempre la predicción cuadrática. | 3 |

## Unicidad del origen y ley de grado cuatro

[Ver la explicación](CodexBAvocetasDoce.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R811](cruces/CodexBAvocetasUnOrigenPorColumna.lean) | Toda columna con dos citas tiene una única fecha de origen. Es la fecha inicial más tardía desde la que aún se pueden reunir los cuatro. | 7 |
| [R812](cruces/CodexBAvocetasUnaSumaPorOrigen.lean) | Cualquier lista finita de orígenes válidos proporciona una suma sin duplicados en profundidades que ya admiten todos los anchos de la lista. | 4 |
| [R813](cruces/CodexBAvocetasLosDoceOrigenes.lean) | Tres orígenes pequeños y nueve nacidos de X dan doce familias disjuntas. Queda una sola de peso cuatro. | 6 |
| [R814](cruces/CodexBAvocetasCuartaDiferencia.lean) | Desde profundidad 74 el total de las doce familias tiene cuarta diferencia 486 al cubo, con separación 486. Es una cota inferior universal del conteo real. | 3 |

## El error y las dos pendientes

[Ver la explicación](CodexBAvocetasExponente.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R815](cruces/CodexBAvocetasLosDosRelojesFinales.lean) | Se orientan las dos citas de cada origen. Al llegar a K, las entradas tienen paso Q y un valor común entre cero y Q. | 7 |
| [R816](cruces/CodexBAvocetasDenominadorDelError.lean) | El denominador F del error satisface 2^K ≤ 64 F^4. A peso fijo hay otras dos cotas útiles. | 6 |
| [R817](cruces/CodexBAvocetasDosRestosUnError.lean) | En dos relojes distintos, los dos restos se acotan con un único error relativo. La cota vale también para un reloj en cero. | 3 |
| [R818](cruces/CodexBAvocetasLasDosPendientes.lean) | Las dos igualdades implican dos desigualdades homogéneas con el mismo factor de error. Se usan enteros de signo libre. | 4 |
| [R819](cruces/CodexBAvocetasRedondeoPorFuera.lean) | Al encerrar cada pendiente entre dos enteros consecutivos sobre H se conservan las soluciones, incluidos los dos bordes. | 2 |
| [R820](cruces/CodexBAvocetasElDeterminantePequeno.lean) | La suma de cuatro términos enteros del determinante es pequeña respecto del producto de las sumas de pendientes. | 3 |

## Un viajero por exponente

[Ver la explicación](CodexBAvocetasExponente.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R821](cruces/CodexBAvocetasCuandoCoincidenLasPendientes.lean) | Si los coeficientes del paso de la progresión coinciden en la segunda pareja, su desfase vale cero o uno. La comparación se puede hacer en los últimos cuatro pasos. | 4 |
| [R822](cruces/CodexBAvocetasEstadoComunAcotado.lean) | Con pendientes coincidentes, el estado común en el último tramo es a lo sumo 130. La cota es independiente del paso de la progresión. | 4 |
| [R823](cruces/CodexBAvocetasDieciseisEnElPaso.lean) | Bajo coincidencia de pendientes basta reducir el paso Q módulo dieciséis. Sus cuatro residuos se eligen con el exponente módulo cuatro. | 4 |
| [R824](cruces/CodexBAvocetasDosPosibilidadesLocales.lean) | En caso de coincidencia de pendientes, el segundo encuentro usa las fechas cuarta y tercera. Sólo queda una de dos entradas según la paridad del exponente. | 3 |
| [R825](cruces/CodexBAvocetasUnViajeroPorExponente.lean) | Cada coincidencia de pendientes procede de una de dos fórmulas. Se pide a un solo viajero alcanzar 1 o 2 con presupuesto de impares fijado por el exponente. | 2 |
| [R826](cruces/CodexBAvocetasDeLaLlegadaAlTablero.lean) | Si el viajero llega con ese presupuesto, el peso que falta da una columna correcta de la ventana. El caso par y el impar producen emparejamientos diferentes. | 6 |
| [R827](cruces/CodexBAvocetasDosCotasParaElExponente.lean) | Por exponente e basta probar hasta 4e más dos pasos. Recíprocamente, la ventana K sólo puede ver exponentes con 3^e a lo sumo 2^(K+5). | 4 |

## Condiciones equivalentes a una lista finita

[Ver la explicación](CodexBAvocetasExponente.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R828](cruces/CodexBAvocetasElExponenteQueNoCambia.lean) | El exponente w más el peso de los K pasos más dos se conserva al quitar una fecha común. Para cualquier origen acota su ancho y queda acotado por él. | 4 |
| [R829](cruces/CodexBAvocetasLaListaFinitaYElPesoFinal.lean) | Una lista finita de orígenes equivale a una cota del peso en d más uno para todas las columnas que se emparejan con cuatro relojes hasta d más cinco. | 4 |
| [R830](cruces/CodexBAvocetasLaPreguntaDeUnSoloExponente.lean) | La finitud se separa en una cota para pendientes distintas y otra para los exponentes de una sola sucesión. Se demuestra la equivalencia sin postular ninguna de las dos. | 7 |

## Retirar una potencia de tres del período

[Ver la explicación](CodexBAvocetasBandas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R831](cruces/CodexBAvocetasUnSaltoQueVuelveAlIntervalo.lean) | Un bloque de pares seguido de impares produce una pendiente próxima a uno. El salto conserva la clase y añade al menos un factor tres a las diferencias. | 5 |
| [R832](cruces/CodexBAvocetasElMargenDelSalto.lean) | Se pueden colocar entrada y salida del salto en la misma ventana y elegir la entrada en cualquier resto de un módulo impar. | 3 |
| [R833](cruces/CodexBAvocetasUnTritoMenosDePeriodo.lean) | Un período impar múltiplo de tres en una ventana amplia se divide por tres sin encoger la ventana. Sólo se necesitan las posiciones unidad módulo tres. | 4 |
| [R834](cruces/CodexBAvocetasReducirTodoElPeriodo.lean) | Un factor binario se retira por duplicación. El resto de la escala puede elegirse de antemano para quitar todos los factores ternarios a la vez. | 4 |
| [R835](cruces/CodexBAvocetasUnaSubventanaBinaria.lean) | Cada ventana de escala arbitraria suficientemente grande contiene una ventana binaria en la progresión tres por i más uno. Sólo hacen falta finitos prefijos. | 3 |
| [R836](cruces/CodexBAvocetasNingunPeriodoConTritosLibres.lean) | Si dos positivos dan respuestas distintas, ningún período P por 3 elevado a W puede funcionar en la ventana fijada, para todo ancho binario suficiente independiente de W. | 2 |

## Ambas paridades en una banda de alturas

[Ver la explicación](CodexBAvocetasBandas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R837](cruces/CodexBAvocetasSoloSeUsanFinitasEscalas.lean) | En el argumento de R635 se puede elegir el período y la dirección antes de la tabla. Para fijar una ventana sólo se necesitan finitas ecuaciones. | 3 |
| [R838](cruces/CodexBAvocetasUnaBandaDePesosDaLasEscalas.lean) | Una banda finita de pesos ternarios proporciona las ecuaciones mixtas por separado en cada resto unidad de la escala inicial. | 3 |
| [R839](cruces/CodexBAvocetasJuntarLosRestosDeLaBanda.lean) | El mismo período en las filas de cada resto unidad da un período multiplicado por la potencia de tres sobre toda la ventana. | 3 |
| [R840](cruces/CodexBAvocetasHuecosAcotadosEntreLosPesos.lean) | Si las filas son invariantes y la última distingue dos clases, las dos paridades de las columnas ternarias tienen huecos acotados en el peso. La banda sirve a cualquier altura. | 3 |

## Tramos disjuntos que comparten una llegada

[Ver la explicación](CodexBAvocetasHuecos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R841](cruces/CodexBAvocetasUnaEleccionPorCuatroPasos.lean) | El árbol admite todas las elecciones de k bloques de cuatro con un impar entre t bloques. Un margen inicial absorbe cualquier peso adicional v+1. | 2 |
| [R842](cruces/CodexBAvocetasUnaFranjaPorCadaAntecesor.lean) | De cada origen de la fibra se obtiene un tramo en la progresión. A tiempo H, todos los puntos del tramo devuelven el origen que lo produjo. | 2 |
| [R843](cruces/CodexBAvocetasTramosDisjuntosDelTablero.lean) | Los inicios contados provienen de tramos disjuntos, incluso si la progresión devuelve los puntos en otro orden. | 2 |
| [R844](cruces/CodexBAvocetasTramosEnUnaFibraTernaria.lean) | Toda la franja reproduce los mismos relojes y el mismo peso hasta cada uno de los prefijos del destino. | 3 |
| [R845](cruces/CodexBAvocetasDosParidadesEnMuchosTramos.lean) | Siempre que la última fila distinga dos clases, ambos bits reaparecen exponencialmente en cada altura grande. Dentro de una misma familia todas las lecturas proceden del mismo destino. | 2 |
| [R846](cruces/CodexBAvocetasHuecosQueNingunRelojTapa.lean) | Una sola clase fuerza muchos tramos de cada paridad para cualquier selección finita no vacía. Los de paridad impar excluyen todas las parejas, también sin límite de tiempo. | 2 |
| [R847](cruces/CodexBAvocetasContarLosTramosSinReunion.lean) | Se cuenta cada inicio válido que queda sin amarre a plazo q. Si hubiera dos clases, un mismo conjunto de tramos disjuntos fallaría simultáneamente a todos los plazos. | 3 |

## Crecimiento certificado y tolerancia a fallos

[Ver la explicación](CodexBAvocetasHuecos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R848](cruces/CodexBAvocetasPesosEnUnaBandaDeSesentaYCuatro.lean) | Certificado entero de crecimiento con peso fijado. La prueba comprueba los tres levantamientos de cada unidad y los bordes donde se suprime una rama. | 1 |
| [R849](cruces/CodexBAvocetasLosTresLevantamientosDeCadaResto.lean) | El certificado se prolonga a todo y. El estado 64 da cero y el estado 16 da al menos un tercio de la cota en cada unidad. | 5 |
| [R850](cruces/CodexBAvocetasDosHijosDeDistintoPeso.lean) | La transición de un paso conserva la cantidad de antecedentes con peso fijado. El sumando impar sólo se admite donde existe el hijo correspondiente. | 3 |
| [R851](cruces/CodexBAvocetasUnaExponencialConElPesoFijado.lean) | En j pasos se compensa cada impar con cuatro unidades de estado. Al terminar, un margen constante permite ajustar el peso residual y alcanzar la progresión de partida. | 3 |
| [R852](cruces/CodexBAvocetasUnaFibraDePesoCercanoAlCuarto.lean) | Cuando el último prefijo distingue clases, cada paridad obliga a una fibra de peso a distancia acotada de d/4. Esa fibra ya contiene exponencialmente muchos tramos disjuntos. | 2 |
| [R853](cruces/CodexBAvocetasCantidadExponencialDeCadaParidad.lean) | La constante es independiente de la altura, el bit pedido y los relojes. Se conserva la información del peso de la fibra de origen. | 2 |
| [R854](cruces/CodexBAvocetasCuantosHuecosQuedanParaSiempre.lean) | Si hubiera dos clases, al menos una constante por (33/25)^d tramos disjuntos del tablero de cuatro ramas quedarían sin reunión a cualquier plazo. | 3 |
| [R855](cruces/CodexBAvocetasDosQuintosDeExponente.lean) | Comparación entera de las potencias. El margen estricto entre 33^5 y 4 por 25^5 absorbe cualquier constante fija. | 3 |
| [R856](cruces/CodexBAvocetasElAmarreToleraHuecosExponenciales.lean) | Criterio finito a cada altura con tolerancia exponencial al número de inicios fallidos. El plazo y la disposición de los huecos se pueden elegir de nuevo en cada altura. | 4 |

## Ancho uniforme y selección de inicios por peso

[Ver la explicación](CodexBAvocetasHuecos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R857](cruces/CodexBAvocetasAnchoIndependienteDeLasClases.lean) | El ancho en pesos se puede fijar antes de conocer la tabla y las dos clases. La altura inicial sí puede depender de ellas. | 3 |
| [R858](cruces/CodexBAvocetasUnMargenFijoDebajoDelCuarto.lean) | El margen R y la constante de la cota se fijan antes de elegir cualquier fila. Se exige 4w ≤ d ≤ 4w+R para todas las columnas del tramo. | 2 |
| [R859](cruces/CodexBAvocetasSoloLosTramosQueConfluyen.lean) | El filtro lee únicamente los primeros d pasos de cada sufijo en la progresión. Exige que los L+1 puntos lleguen al mismo y con el mismo peso en la franja prefijada. | 3 |
| [R860](cruces/CodexBAvocetasSoloUnaFranjaYConHuecos.lean) | En la franja de R858 aún se puede tolerar que falle una cantidad exponencial de inicios. Los huecos forzados proceden de una única salida común a todos los prefijos. | 4 |
| [R861](cruces/CodexBAvocetasElPesoDeLosPares.lean) | Con peso tres en cada par y uno en cada impar, la masa de una vuelta vale 4^d para un paso impar. Un intervalo mayor controla toda progresión de paso positivo. | 4 |
| [R862](cruces/CodexBAvocetasColasQueOcupanPocoTablero.lean) | El verificador filtrado mira a lo sumo (a+m) por (44/25)^d inicios. La fracción examinada cae al menos geométricamente, cualquiera que sea R. | 4 |
| [R863](cruces/CodexBAvocetasUnaFranjaSinConstantesOcultas.lean) | El ancho puede crecer tan lentamente como se quiera. Basta tomar el logaritmo binario entero de d. Todo se decide con d y q finitos. | 4 |

## De tres alturas a una traslación

[Ver la explicación](CodexBAvocetasNiveles.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R864](cruces/CodexBAvocetasBorrarLasParejasDeIndices.lean) | La cancelación por paridad se comprueba borrando dos copias del mismo índice. La lista final de dos extremos certifica que las dos respuestas coinciden. | 4 |
| [R865](cruces/CodexBAvocetasCuatroListasParaTresNiveles.lean) | Cada triple (k,v,i) pide las posiciones i+j·2^k·3^v, con 0≤j≤3. En el caso par basta una de tres listas. Las cuatro listas se verifican por reducción en el núcleo. | 2 |
| [R866](cruces/CodexBAvocetasDecidirLaListaPorCuatroBits.lean) | Los k pasos solicitados nunca exceden cuatro. Sus pesos dependen sólo del residuo módulo dieciséis. Esto eleva la verificación local a todo D impar y todo z. | 4 |
| [R867](cruces/CodexBAvocetasDeLasListasALosDosExtremos.lean) | La lista impar iguala las posiciones 3 y 7, la par iguala 2 y 6. Una sola columna de paso dos recupera los otros dos pares de extremos. | 5 |
| [R868](cruces/CodexBAvocetasLevantarUnaColumnaMixta.lean) | Cada orden solicita una sola columna en uno de tres niveles. El número de impares de los k primeros pasos determina el nivel que se usa. | 5 |
| [R869](cruces/CodexBAvocetasDeTresNivelesAUnSalto.lean) | Para D igual a una potencia positiva de tres, las cuatro listas recuperan la igualdad f(x)=f(x+D) en toda unidad menor que D. Se toma el cociente de 4x entre D. | 2 |
| [R870](cruces/CodexBAvocetasElGiroRecuperaCadaUnidad.lean) | Al reducir módulo D después de cada duplicación sólo se necesita el salto desde posiciones menores que D. El giro recorre todas las unidades. | 3 |

## La excepción que gana un dígito ternario

[Ver la explicación](CodexBAvocetasNiveles.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R871](cruces/CodexBAvocetasHastaElDobleDelNivel.lean) | En la primera potencia D, los tres niveles de paridad recuperan la marca de todas las unidades menores que 2D. | 5 |
| [R872](cruces/CodexBAvocetasLaParejaDeLasDosRamasAltas.lean) | Si se conoce el primer cuarto y la paridad, cada impar de la tercera rama tiene el mismo bit que la mitad del punto contiguo de la cuarta rama. | 3 |
| [R873](cruces/CodexBAvocetasUnaExcepcionConOtroTrito.lean) | El supuesto fallo se mueve dentro de la misma ventana. La nueva excepción cumple 4x' = 3x+1 o 4x' = 3x+1+2D y conserva la respuesta. | 4 |
| [R874](cruces/CodexBAvocetasLasExcepcionesAgotanLosTritos.lean) | Al repetirse la excepción dentro de la ventana, cada vuelta gana un trito de coincidencia con 1. Al alcanzar w tritos ya no existe tal impar. | 4 |
| [R875](cruces/CodexBAvocetasTresNivelesYTodoElIntervalo.lean) | Para D = 3^w, la paridad en D, 3D y 9D equivale a la misma respuesta en todas las unidades menores que 36D. Al pasar por T se cubren también todos los positivos hasta 24D. | 4 |

## Dos alturas bastan para recuperar la anterior

[Ver la explicación](CodexBAvocetasNiveles.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R876](cruces/CodexBAvocetasVeinticuatroListasHaciaAtras.lean) | Un banco para cada cociente r al dividir 8x entre D. Al sumar los cuatro índices objetivo a cada lista de órdenes, no queda ningún índice impar. | 2 |
| [R877](cruces/CodexBAvocetasLaEleccionDeCincoBits.lean) | Los residuos de D módulo ocho son 1 o 3. Con cinco bits se verifica qué lista usa sólo los dos niveles inmediatamente superiores. | 2 |
| [R878](cruces/CodexBAvocetasCincoBitsBastanParaTodaPotencia.lean) | Se eleva la elección finita a todas las alturas. Las órdenes del banco usan un peso ternario adicional o dos, nunca cero. | 3 |
| [R879](cruces/CodexBAvocetasTransportarHastaLosDosSiguientes.lean) | La proyección de una orden admisible termina en una columna de 3D o de 9D. Al sumar la lista desaparecen todos los índices salvo los cuatro que interesan. | 3 |
| [R880](cruces/CodexBAvocetasDosNivelesRecuperanElAnterior.lean) | Para el paso 3^w basta el tablero de los dos pasos siguientes. Se aplica una de veinticuatro cancelaciones a 8x y se retiran tres pasos pares. | 5 |

## Cadenas de columnas impares y bloques repetidos

[Ver la explicación](CodexBAvocetasNiveles.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R881](cruces/CodexBAvocetasLaReglaExactaDeUnaColumna.lean) | La paridad de una columna de paso D es la suma módulo dos de una lista explícita de paridades. Se conservan multiplicidades. La identidad vale también si la respuesta inicial es impar. | 4 |
| [R882](cruces/CodexBAvocetasSeguirUnaExcepcionConcreta.lean) | Una columna de paridad impar produce otra de la misma paridad en uno o dos niveles. La siguiente posición se calcula con una orden de la lista correspondiente a la columna inicial. | 2 |
| [R883](cruces/CodexBAvocetasLasDoscientasSesentaYDosOrdenes.lean) | El menú de órdenes con su cociente tiene 262 elementos distintos. La etiqueta guarda además el salto de nivel y los cinco bits de la escala y la posición. | 3 |
| [R884](cruces/CodexBAvocetasBloquesDeReglasQueVuelven.lean) | De cualquier fallo sale una cadena de fallos con alturas estrictamente crecientes. Para cada longitud hay un bloque de etiquetas que se repite infinitas veces en esa misma cadena. | 4 |

## Dos alturas con encuentros reales

[Ver la explicación](CodexBAvocetasNiveles.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R885](cruces/CodexBAvocetasElTableroTernarioConRelojes.lean) | El plazo se aplica por separado a los cuatro recorridos. Son suficientes las columnas de los dos niveles y sólo se examinan los sufijos no divisibles por tres. | 4 |
| [R886](cruces/CodexBAvocetasUnaFechaParaUnaVentanaFinita.lean) | Si todas las unidades menores que N llegan a 1, hay un plazo común para reunir cualquier pareja de ellas. Las citas con 1 se suman sin pedir fases sincronizadas. | 5 |
| [R887](cruces/CodexBAvocetasElAmarreEnDosAlturasExactas.lean) | Comprobar los dos niveles a algún plazo equivale exactamente a resolver las unidades que abarcan. Un solo éxito alcanza también a todo positivo hasta 24 por 3^w. | 3 |
| [R888](cruces/CodexBAvocetasLaCadenaDeFallosQueBastariaExcluir.lean) | Collatz falla exactamente si hay una cadena de paridades impares para la marca de 1. En ella ningún plazo reúne las cuatro ramas y se repiten bloques de instrucciones de cualquier longitud. | 4 |

## Una altura mediante dos familias de igualdades

[Ver la explicación](CodexBAvocetasNivelUnico.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R889](cruces/CodexBAvocetasLasDosFamiliasDeNueveBits.lean) | Enunciado de incidencia comprobado fuera de Lean. Una orden utiliza exactamente la quinta altura. El transporte de los pesos sólo lee nueve bits. | 3 |
| [R890](cruces/CodexBAvocetasUnSoloNivelEnCadaOrden.lean) | Una orden legal transporta sus cuatro posiciones al mismo nivel w+5. Se conserva la columna exacta para contar después los fallos. | 4 |
| [R891](cruces/CodexBAvocetasLasDosTraslaciones.lean) | Al quitar el factor ocho aparece una traslación de longitud D hasta 3D. En la clase 3 módulo 4 se obtiene otra hasta 320D. | 4 |
| [R892](cruces/CodexBAvocetasDeLasTraslacionesALaBase.lean) | Los casos pares y 1 módulo 4 bajan por el mapa. El resto baja 4D por la segunda traslación. El intervalo inicial se extiende hasta 324D. | 4 |
| [R893](cruces/CodexBAvocetasLasCincoAlturasIniciales.lean) | Todo entero de 2 a 971 baja en a lo sumo 81 pasos de T. Para w entre uno y cinco quedan cubiertas todas las unidades y se elimina la restricción de altura. | 4 |
| [R894](cruces/CodexBAvocetasElAmarreDeUnaSolaAltura.lean) | La incidencia finita implica la equivalencia de cada prueba con reloj y la resolución exacta de su intervalo de unidades. Las alturas que admiten algún plazo forman un segmento inicial. | 4 |
| [R895](cruces/CodexBAvocetasLaPrimeraAlturaQueNoCierra.lean) | Para una fila invariante, si aparece una columna impar, hay alguna en cada altura posterior. Se conserva el fallo frente a cualquier plazo. | 3 |

## Tres operaciones y el coste de una respuesta minoritaria

[Ver la explicación](CodexBAvocetasTritos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R896](cruces/CodexBAvocetasElPrecioDeCambiarUnBit.lean) | Si se conoce el bit después de cada sustitución salvo en un conjunto, el coste de componer dos sustituciones se acota sumando los tamaños de los conjuntos. | 6 |
| [R897](cruces/CodexBAvocetasUnaVueltaEnLosRestosUno.lean) | Se usa el representante impar a de x módulo D y su imagen q. Los restos de 2^j q tienen a lo sumo tres antecedentes por valor de salida. | 7 |
| [R898](cruces/CodexBAvocetasLosCuatroCostesDeEntrada.lean) | Si falla la sustitución por q reducido, o falla el paso al representante impar o la reducción de q cruza un salto con respuestas distintas. Se proyectan esos fallos módulo D. | 4 |
| [R899](cruces/CodexBAvocetasElPrecioDeLasDuplicaciones.lean) | Tras reducir la primera imagen, cada duplicación añade a lo sumo tres veces el número de saltos fallidos. Las tres vueltas cuestan como máximo 7, 13 y 19 veces ese número. | 5 |
| [R900](cruces/CodexBAvocetasCadaDestinoRecibeTresEntradas.lean) | En las unidades congruentes con 1 módulo 3 las tres vueltas se separan por el resto módulo nueve. La cota de tres entradas por destino se alcanza por recuento. | 4 |
| [R901](cruces/CodexBAvocetasUnaLetraConCosteMedio.lean) | Cualquier conjunto de destinos tiene el triple de entradas entre las tres vueltas. Dado un recorrido ya elegido se antepone una letra con coste adicional a lo sumo trece veces el número de saltos fallidos. | 4 |
| [R902](cruces/CodexBAvocetasUnaPalabraQueReuneLosRestos.lean) | Con w letras sobre tres símbolos, todos los restos 1 módulo tres por debajo de 3^(w+1) llegan al mismo destino. Se elige una palabra que cambia a lo sumo 13w veces el número de saltos fallidos. | 5 |
| [R903](cruces/CodexBAvocetasLaRespuestaMinoritaria.lean) | Para el nivel D igual a 3^(w+1) hay un bit que coincide con toda la fila de restos 1 módulo tres salvo en a lo sumo 13w veces la cantidad de traslaciones fallidas. | 2 |

## De las columnas impares al número de cambios

[Ver la explicación](CodexBAvocetasTritos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R904](cruces/CodexBAvocetasLosAntecedentesDeUnConjunto.lean) | Para contar una columna transportada sólo se necesita el número de pasos y la salida. Cada sitio admite a lo sumo dos antecedentes directos. | 5 |
| [R905](cruces/CodexBAvocetasLasColumnasQueNingunRelojReune.lean) | La paridad impar impide todos los emparejamientos. La reducción de los índices 2^k x módulo 3^w pierde a lo sumo un factor tres en una ventana de tres pisos. | 5 |
| [R906](cruces/CodexBAvocetasUnaParidadImparSostienePocosCambios.lean) | Con la incidencia de nueve bits, una columna de la quinta altura tiene como máximo 1023 antecedentes de longitud a lo sumo nueve. Al levantar tres pisos el factor queda en 3069. | 3 |
| [R907](cruces/CodexBAvocetasDosAlturasSostienenLaAnterior.lean) | Se cuantifica el coste de recuperar la altura anterior en R882. Cada columna impar distinta de abajo se inyecta en los restos de antecedentes de las impares de arriba. | 3 |
| [R908](cruces/CodexBAvocetasElPrimerPisoYLasTresAlturas.lean) | Para cada desigualdad entre x y D+x en la primera ventana, la lista local detecta una columna impar en una de tres alturas con a lo sumo cuatro pasos. | 4 |
| [R909](cruces/CodexBAvocetasUnaSolaColumnaYLaMitadPar.lean) | La paridad de una columna y las traslaciones de la base y de su mitad modular obligan a que coincidan los cuatro bits. Se usa la entrada superior par. | 3 |
| [R910](cruces/CodexBAvocetasCuantosCambiosExplicanDosAlturas.lean) | Sin ninguna hipótesis de incidencia externa, las paridades impares de dos alturas acotan la respuesta minoritaria del piso de abajo. | 3 |

## El peso de una clase en cada intervalo de duplicación

[Ver la explicación](CodexBAvocetasBorde.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R911](cruces/CodexBAvocetasLosPesosDelBordeExterior.lean) | Tabla de 6561 restos y tres levantamientos. El excedente de al menos uno por unidad se comprueba con enteros para el exponente cuatro quintos. | 2 |
| [R912](cruces/CodexBAvocetasLasDesigualdadesDeCadaUnidad.lean) | Los tres levantamientos permiten tratar la división entre tres en el hijo impar. Las constantes se aplican a todo entero positivo. | 5 |
| [R913](cruces/CodexBAvocetasElExponenteCuatroQuintos.lean) | El peso real es la masa entera multiplicada por 100000 y dividida por x elevado a cuatro quintos. La comparación de potencias se hace elevando a la quinta. | 7 |
| [R914](cruces/CodexBAvocetasLaMasaDeUnaRespuesta.lean) | Se conserva sólo la masa del bit elegido. Una unidad testigo aporta una cantidad extra fija y los múltiplos de tres aportan cero. | 4 |
| [R915](cruces/CodexBAvocetasDosRamasSinDobleCuenta.lean) | Se suman las preimágenes pares e impares por separado. Todos los índices usados son menores que 2X, cada uno se cuenta una sola vez. El interior se cancela con el del otro miembro. | 4 |
| [R916](cruces/CodexBAvocetasCuatroQuintosEnCadaIntervalo.lean) | Para toda unidad a y X mayor que a, al menos (X/a)^(4/5) dividido por 409500000 unidades de [X,2X) responden como a. La conclusión sólo usa potencias enteras. | 5 |

## Acumular el excedente por altura

[Ver la explicación](CodexBAvocetasBorde.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R917](cruces/CodexBAvocetasElExcedenteSeAcumula.lean) | Sumar la holgura en cada unidad del mismo color da aumento proporcional a la masa ya reunida. También se trata el caso de masa cero. | 5 |
| [R918](cruces/CodexBAvocetasElCosteLinealQuedaAbsorbido.lean) | Sobre potencias de tres la masa de una respuesta presente supera finalmente cualquier función lineal de la altura. Se usan dos sumaciones elementales del incremento. | 5 |
| [R919](cruces/CodexBAvocetasLaCotaConCualquierConstante.lean) | Sobre [3^w,2·3^w), la potencia quinta del recuento de una respuesta supera K^5 (w+1)^5 3^(4w) para toda constante K y toda altura suficientemente grande. | 3 |

## Cuántas columnas pueden quedar sin reunión

[Ver la explicación](CodexBAvocetasTolerancia.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R920](cruces/CodexBAvocetasAmbosBitsExigenMuchasColumnas.lean) | Si Collatz falla, la marca de 1 tiene ambos bits en las unidades. A alturas suficientes la respuesta menos frecuente supera cualquier constante por (w+1)·3^(4w/5). | 3 |
| [R921](cruces/CodexBAvocetasMasDeCuatroQuintosDeExponente.lean) | En dos alturas consecutivas, sin hipótesis externas, la cantidad de posiciones impares distintas supera finalmente cualquier múltiplo fijo de 3^(4w/5). Con la incidencia de nueve bits vale en cada altura. | 5 |
| [R922](cruces/CodexBAvocetasLosRelojesConToleranciaTernaria.lean) | El test de dos alturas permite una cantidad de fallos de orden 3^(4w/5). Si se usa la incidencia externa, la misma tolerancia vale por separado en un nivel. | 4 |

## Dos parejas fijas y el intervalo hasta veinte veces el paso

[Ver la explicación](CodexBAvocetasParejas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R923](cruces/CodexBAvocetasUnaFilaConDosEscalas.lean) | La fila h(r) lee el bit de 6r menos 1, siempre unidad. Lee también el de 4r menos 1 y satisface h(2r)=h(3r). Que h sea constante hasta N basta para resolver los positivos menores que 4N. | 5 |
| [R924](cruces/CodexBAvocetasUnPeriodoEntreTresPisos.lean) | Si h coincide a distancia D desde 1 hasta 2D, cada índice entre 1 y 3D se representa por un par entre 2 y 2D con el mismo bit. El paso de dos a tres gana un trito. | 3 |
| [R925](cruces/CodexBAvocetasDosRamasRecuperanDocePisos.lean) | El período D=3^w en los tres primeros pisos de la fila h equivale exactamente a una respuesta común en todos los positivos menores que 12D. Se incluye w=0. | 5 |
| [R926](cruces/CodexBAvocetasDosComparacionesFijas.lean) | Se toman los cuatro números 4r menos 1 más 4Dj. Se reúnen el primero con el segundo y el tercero con el cuarto. Con r entre 1 y 2D se comparan cuatro pisos con el siguiente. | 4 |
| [R927](cruces/CodexBAvocetasElAmarreHastaVeinteVecesD.lean) | Las dos citas de R926 para todo r y algún plazo común equivalen exactamente a la llegada de todos los positivos menores que 20D. Sólo se necesitan 2D columnas con las parejas fijadas de antemano. | 4 |

## Cinco reglas para seguir una diferencia

[Ver la explicación](CodexBAvocetasParejas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R928](cruces/CodexBAvocetasDosHijasOTresSinSaltarAltura.lean) | La diferencia binaria entre los índices x y x+D se descompone exactamente en dos o tres diferencias a distancia 3D. Sólo usa h(2r)=h(3r). | 4 |
| [R929](cruces/CodexBAvocetasCincoReglasParaSeguirUnFallo.lean) | Se numeran las dos opciones del índice impar y las tres del par. Cada regla válida conserva la ventana de dos pisos. De cualquier diferencia impar sale alguna que vuelve a ser impar. | 3 |
| [R930](cruces/CodexBAvocetasUnaCadenaEnCadaAltura.lean) | Cada fallo de Collatz daría cambios de la marca de 1 enlazados en todas las alturas desde una inicial. Ningún plazo reúne ni siquiera las dos ramas responsables del cambio. | 5 |
| [R931](cruces/CodexBAvocetasContarLasGananciasDeTritos.lean) | Las tres reglas 2, 3 y 4 añaden un dígito ternario cero al índice. Las dos primeras conservan los dígitos ya ganados y dejan impar el nuevo índice. | 6 |
| [R932](cruces/CodexBAvocetasElIndiceFijoOLosCerosQueCrecen.lean) | Toda cadena acaba repitiendo el mismo índice impar y la regla cero, o termina conservando cualquier cantidad prefijada de ceros ternarios en todos los índices posteriores. | 5 |

## La fracción reducida de cada excepción

[Ver la explicación](CodexBAvocetasVueltas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R933](cruces/CodexBAvocetasLaFraccionDeUnaExcepcion.lean) | Para un fallo se reduce la razón entre el índice y la potencia de tres. El extremo superior 2D nunca falla. La regla se escribe con una sola igualdad afín. | 4 |
| [R934](cruces/CodexBAvocetasElDenominadorDelCambio.lean) | Al reducir el índice sobre su escala, el denominador se conserva en las tres ganancias y se triplica en los otros dos pasos. El numerador satisface una ley afín de coeficientes pequeños. | 5 |
| [R935](cruces/CodexBAvocetasElRegresoExigeGanancias.lean) | El denominador reducido sólo puede crecer por divisibilidad. Dos índices a escala con la misma fracción reducida exigen ganancia en cada paso intermedio. | 6 |
| [R936](cruces/CodexBAvocetasUnBloqueFijaBitsDelIndice.lean) | Dos apariciones del mismo bloque fuerzan una congruencia binaria de los numeradores llevados al mismo denominador. Cada regla con ganancia fija un bit adicional. | 2 |

## El regreso y las dos colas periódicas

[Ver la explicación](CodexBAvocetasVueltas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R937](cruces/CodexBAvocetasCuandoDosCopiasSonElMismoPunto.lean) | Si dos copias coinciden en un bloque con suficientes ganancias para cubrir el doble del segundo denominador, sus puntos reducidos son idénticos. Todas las reglas entre ambos ganan un trito. | 3 |
| [R938](cruces/CodexBAvocetasCuantasCopiasAdmiteUnBloqueMixto.lean) | Un bloque con p ganancias y al menos un paso sin ganancia no admite q+1 copias consecutivas si 2^(qp) alcanza el doble del denominador al empezar la segunda copia. | 5 |
| [R939](cruces/CodexBAvocetasLasDosColasPeriodicas.lean) | Una cola periódica de reglas fija el mismo índice impar para siempre o gana en todos los pasos y multiplica el índice exactamente por 3^m en cada vuelta de longitud m. | 6 |
| [R940](cruces/CodexBAvocetasElOrdenCompletoDelDos.lean) | Para la potencia 3^(k+1), cualquier retorno de dos elevado a m hasta el residuo uno exige que 2·3^k divida m. Se prueba por la cantidad de unidades que recorre el dos. | 4 |
| [R941](cruces/CodexBAvocetasElGiroObligatorioEnCadaVuelta.lean) | Después de p ganancias el numerador multiplicado por 2^p devuelve el resto inicial en el denominador de partida. En el caso periódico que gana tritos se obtiene un divisor explícito de la longitud. | 5 |

## Cuántas posiciones admiten una vuelta formal

[Ver la explicación](CodexBAvocetasVueltas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R942](cruces/CodexBAvocetasLosTresDigitosDeUnaVuelta.lean) | Las reglas que ganan tritos, en coordenadas reducidas, satisfacen 2b=a+jD con j igual a cero, uno o dos. La recíproca se verifica al multiplicar a y D por un factor impar común. | 3 |
| [R943](cruces/CodexBAvocetasElRecorridoEnLaMismaMitad.lean) | La elección que conserva la mitad vuelve al punto de partida si la potencia de dos devuelve su resto. Todo recorrido de flechas verifica la congruencia necesaria. | 7 |
| [R944](cruces/CodexBAvocetasElCatalogoExactoDeFracciones.lean) | Con denominador reducido 3^(k+1) hay 4·3^k numeradores posibles. Todos admiten la vuelta formal de m pasos si 2·3^k divide m. En caso contrario ninguno. El denominador uno sólo admite la posición uno. | 4 |

## Dos filas de prueba que sostienen repeticiones

[Ver la explicación](CodexBAvocetasSiete.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R945](cruces/CodexBAvocetasUnaSegundaLeyDeLaFila.lean) | Una fila que procede del atajo cumple tanto h(2r)=h(3r) como h(8r+5)=h(3r+2). Para confrontar las reglas se trabaja también con filas abstractas que sólo se someten a la primera ley. | 4 |
| [R946](cruces/CodexBAvocetasUnaExcepcionFijaDePrueba.lean) | Una fila con una única excepción en 24K+7 cumple las dos primeras leyes y sostiene la regla cero después de cualquier prefijo prescrito. Una tercera ley del atajo elimina esa fila. | 6 |
| [R947](cruces/CodexBAvocetasUnaFilaQueAlternaEnLasPotencias.lean) | Se apaga el bit en 2^i·3^j cuando i+j es impar y supera K. La fila pasa todo el prefijo hasta K, respeta el intercambio de 2 por 3 y alterna en las potencias de tres desde K+1. | 8 |
| [R948](cruces/CodexBAvocetasLaSegundaLeyDetectaLaAlternancia.lean) | Para cada prefijo K, la fila de prueba sostiene una vuelta central perpetua. La identidad h(8r+5)=h(3r+2) la contradice en un índice explícito. | 4 |

## Las siete leyes de una fila real

[Ver la explicación](CodexBAvocetasSiete.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R949](cruces/CodexBAvocetasSeisRestosYUnaVuelta.lean) | Toda unidad x admite un índice r con 9r menos 1 igual a 2^k por x para un k de cero a cinco. Al duplicar x se repite r o se pasa a 64r menos 7. | 5 |
| [R950](cruces/CodexBAvocetasLasSeisEntradasImpares.lean) | Los seis restos impares que son unidades módulo 18 dan las seis leyes de los pasos impares. La séptima es el cierre de la vuelta binaria. | 8 |
| [R951](cruces/CodexBAvocetasRestaurarCadaPaso.lean) | Las siete leyes restauran los pasos impares y pares sobre las unidades. Los demás positivos se leen sobre la primera unidad de su trayectoria. | 3 |
| [R952](cruces/CodexBAvocetasSieteLeyesExactas.lean) | Una fila arbitraria se obtiene de una respuesta invariante si y sólo si satisface las siete familias. Se recupera también el valor auxiliar en cero. | 5 |

## Una única flecha por índice

[Ver la explicación](CodexBAvocetasSiete.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R953](cruces/CodexBAvocetasUnMapaDeSieteRamas.lean) | Las entradas de las siete familias forman una partición binaria. Una fila que cumple las siete leyes es constante en cada flecha del mapa H. | 4 |
| [R954](cruces/CodexBAvocetasTodasLasFlechas.lean) | Resuelta cada rama sin ambigüedad, se obtiene la equivalencia entre las siete leyes y la invariancia bajo H. | 9 |
| [R955](cruces/CodexBAvocetasLaDinamicaDeLosIndices.lean) | Collatz se cumple si y sólo si todo índice positivo alcanza el fijo 1 bajo el único mapa de las siete leyes. | 6 |

## Cuándo se puede romper exactamente una flecha

[Ver la explicación](CodexBAvocetasSiete.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R956](cruces/CodexBAvocetasUnaUnicaFlechaRota.lean) | La señal de visitar y rompe exactamente la flecha que sale de y si y es distinto de 1 y alcanza 1. | 5 |
| [R957](cruces/CodexBAvocetasEscaparDeTodoPrefijo.lean) | Sin presuponer Collatz, las flechas que llegan a 1 desde cualquier prefijo fijo tienen un máximo. Cortar más alto deja dicho prefijo sin señal. | 3 |
| [R958](cruces/CodexBAvocetasLosMismosDestinos.lean) | La señal de llegar a 1 por H lee exactamente la llegada del argumento 4x menos 1 por el mapa clásico. Se transportan a H los bloques de R502. | 2 |
| [R959](cruces/CodexBAvocetasCortesEnCadaProgresion.lean) | En cualquier progresión hay bloques arbitrariamente largos, con inicio en el resto elegido, donde cada flecha admite por separado una señal que sólo rompe esa flecha y es nula en todo el prefijo solicitado. | 2 |
| [R960](cruces/CodexBAvocetasCadaSubconjuntoDeUnBloque.lean) | La suma binaria de señales permite imponer exactamente cualquier subconjunto de un bloque de cortes como conjunto de flechas rotas sin alterar el prefijo. | 3 |

## Una altura y parejas fijas con errores

[Ver la explicación](CodexBAvocetasParejasConErrores.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R961](cruces/CodexBAvocetasLasComparacionesRotas.lean) | Un resto sin ninguna comparación rota permite sustituir cualquier posición de sus tres pisos por su representante par en los dos primeros. | 4 |
| [R962](cruces/CodexBAvocetasElRastroDeUnFallo.lean) | Si dos índices son iguales al multiplicarlos por 3 elevado a k módulo D y sus bits difieren, alguna comparación rota aparece en los k pasos o en el extremo. | 3 |
| [R963](cruces/CodexBAvocetasCuatroPasosDelIndice.lean) | Cada cambio a distancia 9P en los tres primeros pisos de las unidades induce un índice tocado a altura 81P, con P potencia de tres. | 3 |
| [R964](cruces/CodexBAvocetasLaClaveDeUnCambio.lean) | Se anota el piso de la unidad, el exponente binario, el paso y la comparación rota. Ninguna clave común puede explicar dos unidades distintas. | 2 |
| [R965](cruces/CodexBAvocetasOchocientasDiezClaves.lean) | Por cada comparación rota hay a lo sumo 810 claves. Esto basta para trasladar la cota de los dos bits al tablero pequeño sin hipótesis de incidencia. | 3 |
| [R966](cruces/CodexBAvocetasDosParejasConTolerancia.lean) | El tablero de una altura y parejas fijas admite cualquier constante por D elevado a cuatro quintos de fallos. Basta exigir la primera pareja. Prueba sin hipótesis externas de incidencia. | 7 |

## Seguir la posición cuyo bit difiere de los otros dos

[Ver la explicación](CodexBAvocetasDistinta.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R967](cruces/CodexBAvocetasLaPosicionDistinta.lean) | Entre tres posiciones de un mismo resto módulo B, un cambio de bit determina la única posición en desacuerdo con las otras dos. La escala c queda fuera del índice reducido. | 2 |
| [R968](cruces/CodexBAvocetasElCambioQueSeElige.lean) | Todo cambio de numerador unitario da una posición distinta. En sentido inverso se elige una pareja activa, incluida la decisión en el piso intermedio. | 4 |
| [R969](cruces/CodexBAvocetasDividirDentroDeTresPisos.lean) | La división por dos módulo 3B permuta las posiciones. La pareja elegida tiene siempre una de las tres flechas de ganancia hacia la nueva pareja. | 5 |
| [R970](cruces/CodexBAvocetasTransportarLosTresBits.lean) | Si no hay una salida horizontal en el trío, la nueva terna se obtiene por permutación. La posición distinta y su valor quedan transportados exactamente. | 3 |

## El recorrido exacto y la lista de las parejas visitadas

[Ver la explicación](CodexBAvocetasDistinta.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R971](cruces/CodexBAvocetasLaVueltaExactaDeLaDistinta.lean) | El índice distinto gira por división entre dos módulo 3B. Para B potencia de tres su primer regreso se produce exactamente a los 2B pasos. | 6 |
| [R972](cruces/CodexBAvocetasLaVueltaCubreTodasLasParejas.lean) | Antes de volver se recorren una sola vez todas las posiciones unitarias del trío ampliado y se visita toda pareja de numerador unitario. | 3 |
| [R973](cruces/CodexBAvocetasUnaVueltaSinSalidas.lean) | Sin salidas durante N pasos, el desacuerdo y su bit siguen el recorrido previsto hasta N inclusive. Un bloque completo cubre todas las parejas reducidas y vuelve al mismo desacuerdo. | 3 |

## El período mínimo de la cadena sin salidas

[Ver la explicación](CodexBAvocetasDistinta.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R974](cruces/CodexBAvocetasLaReglaDeLaDistinta.lean) | La posición distinta elige explícitamente la regla 2, 3 o 4, sin conocer los demás bits. La misma regla vale para cualquier factor de escala impar. | 4 |
| [R975](cruces/CodexBAvocetasUnaCadenaPeriodicaForzada.lean) | Sin salida horizontal en ningún momento se obtiene una cadena de R930 para la fila original, con reglas explícitas de período 2B. No se presupone periodicidad. | 4 |
| [R976](cruces/CodexBAvocetasElPeriodoMinimoDeLasReglas.lean) | El período exacto 2B de la posición distinta se conserva en las reglas de la cadena sin salidas, incluso si se descarta un prefijo cualquiera. | 3 |

## Un resto compatible aunque crezca el denominador

[Ver la explicación](CodexBAvocetasDistinta.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R977](cruces/CodexBAvocetasElRestoQueSobrevive.lean) | Se conserva el resto de dos a la escala por la posición distinta. En una salida el módulo se triplica y todos los dígitos anteriores quedan fijos. | 4 |
| [R978](cruces/CodexBAvocetasHastaLaPrimeraSalida.lean) | Se sigue cada división hasta la primera salida posible, aunque la salida corresponda al otro lado del trío. Si la salida no existe hay una cadena de período mínimo conocido. | 3 |
| [R979](cruces/CodexBAvocetasLaOtraPosibilidad.lean) | Si en el resto fijado falta la repetición, hay una sucesión de salidas con todos los denominadores ternarios consecutivos, tiempos no decrecientes y restos compatibles. | 3 |

## En qué restos deben aparecer ternas distintas

[Ver la explicación](CodexBAvocetasUnResto.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R980](cruces/CodexBAvocetasUnaTernaEnCadaResto.lean) | Si en un resto unitario faltan las posiciones distintas a partir de su altura inicial, la respuesta es constante en toda esa progresión a la escala fijada. | 2 |
| [R981](cruces/CodexBAvocetasArbitrariamenteAltasEnCadaResto.lean) | Un fallo de Collatz daría ternas de marca no constante de denominadores arbitrariamente grandes, en cada progresión unitaria y para cualquier escala positiva ya fijada. | 3 |
| [R982](cruces/CodexBAvocetasTodoRestoEnCadaAlturaGrande.lean) | Los fallos necesarios ocupan simultáneamente todos los prefijos unitarios de una longitud fijada en cada altura suficientemente grande. Dentro de cada prefijo hay repetición o escape. | 3 |

## Sólo las columnas de un resto elegido

[Ver la explicación](CodexBAvocetasUnResto.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R983](cruces/CodexBAvocetasLasColumnasDeUnSoloResto.lean) | Se generan las comparaciones de un único prefijo por grupos. El resto al dividir por 3 elevado a l se calcula dividiendo entre dos en cada escala. | 4 |
| [R984](cruces/CodexBAvocetasCuantasColumnasTieneUnResto.lean) | Cada pareja de índices j e i genera una columna distinta. La suma de las longitudes de los grupos es 3 elevado a t más uno, menos una unidad. | 4 |
| [R985](cruces/CodexBAvocetasUnTestEnUnSoloResto.lean) | La lista de un resto incluye una primera pareja que ningún plazo reúne si la altura tiene una terna de la marca viva en ese prefijo. | 4 |
| [R986](cruces/CodexBAvocetasCualquierPrefijoTernario.lean) | En una sola altura basta resolver la lista de un único resto unitario cuya longitud se fija de antemano. El resto puede elegirse después de conocer la altura. Basta la primera pareja. | 4 |

## El árbol de la progresión elegida

[Ver la explicación](CodexBAvocetasPrefijoConErrores.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R987](cruces/CodexBAvocetasLosVerticesDelArbol.lean) | En el grupo s se sacan de los dos extremos s factores de tres y se cambian por factores de dos. Así se obtienen las aristas dentro de una única progresión. | 3 |
| [R988](cruces/CodexBAvocetasElArbolDeUnaProgresion.lean) | La igualdad en todas las aristas equivale a la constancia en la progresión completa, para cualquier etiqueta binaria, sin leyes del atajo. | 3 |
| [R989](cruces/CodexBAvocetasLasParejasDelArbol.lean) | Las comparaciones exactas de h en el resto seleccionado se transforman en las aristas del árbol y viceversa. | 3 |
| [R990](cruces/CodexBAvocetasElPlazoDeLaProgresion.lean) | A altura fija hay un plazo común para la primera pareja del resto si y sólo si cada respuesta invariante es constante en los vértices de su progresión. | 4 |

## Un solo prefijo de longitud creciente

[Ver la explicación](CodexBAvocetasPrefijoConErrores.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R991](cruces/CodexBAvocetasLaUnidadEnElRestoElegido.lean) | Sea P la potencia de tres del prefijo. Con menos de 6P duplicaciones cualquier unidad se escribe como 9r menos 1 con r en la progresión elegida. | 3 |
| [R992](cruces/CodexBAvocetasUnIntervaloDesdeUnResiduo.lean) | Si la lista del prefijo P tiene plazo para la primera pareja, todo positivo x con 2 elevado a 6P por x menor que 27D llega a 1. | 4 |
| [R993](cruces/CodexBAvocetasUnPrefijoQueCrece.lean) | A altura 4P con P igual a tres a la longitud del prefijo ya se resuelven todos los positivos hasta 27 por dos elevado a P tercios. Se permite elegir un resto y crecer en longitud. | 6 |

## Proyectar cada diferencia a la lista elegida

[Ver la explicación](CodexBAvocetasPrefijoConErrores.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R994](cruces/CodexBAvocetasDeUnCambioALaLista.lean) | Si caben las duplicaciones, todo cambio de unidad induce dos índices del resto elegido. Alguno de ellos toca una comparación rota y coincide con el primero módulo 3 a la n. | 3 |
| [R995](cruces/CodexBAvocetasLaEscalaDeLaColumnaRota.lean) | La posición rota z identifica por sí misma la escala i y el numerador b. La pieza 2 elevado a i por b coincide con el índice inicial módulo 3 a la n. | 3 |
| [R996](cruces/CodexBAvocetasSoloFallosDelMismoResto.lean) | El fallo que explica un cambio pertenece a la lista del prefijo elegido. Se usa la cota estricta en la última columna de los dos pisos. | 3 |
| [R997](cruces/CodexBAvocetasDieciochoPorElModulo.lean) | Hay a lo sumo 18P cambios de unidades por cada columna rota del prefijo de módulo P. La clave es piso, número de duplicaciones y columna. | 2 |

## Cuántos fallos admite un prefijo creciente

[Ver la explicación](CodexBAvocetasPrefijoConErrores.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R998](cruces/CodexBAvocetasLaCotaUniformeEnElPrefijo.lean) | Con D igual a 3 elevado a n más d, P igual a 3 elevado a l y 2 elevado a 6P a lo sumo 3 elevado a d, el producto de P por los fallos supera cualquier constante por 3 elevado a cuatro quintos de n. | 4 |
| [R999](cruces/CodexBAvocetasLasReunionesDeUnRestoConErrores.lean) | Con cualquier longitud fija del prefijo se puede elegir un único resto y tolerar K por D elevado a cuatro quintos de columnas fallidas, tanto para una pareja como para dos. | 4 |
| [R1000](cruces/CodexBAvocetasMenosColumnasConErrores.lean) | Crecen juntos el prefijo y la tolerancia. Con P potencia de tres y altura 5 por P más 5j basta un resto y se admiten K por 3 elevado a 4j columnas fallidas. El umbral contrario es uniforme en j y en el resto. | 5 |

## Reordenar paridades sin cambiar la llegada

[Ver la explicación](CodexBAvocetasSieteFirmas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1001](cruces/CodexBAvocetasLaFirmaDelSufijo.lean) | Al añadir un paso, el bit elegido y la firma anterior fijan la nueva firma. El representante puede cambiar por una potencia de dos. | 8 |
| [R1002](cruces/CodexBAvocetasElPrimerParAntesDeUnImpar.lean) | Una firma admite el comienzo buscado si alguno de sus representantes empieza por unos, cero, uno. Los unos iniciales pueden faltar. | 5 |
| [R1003](cruces/CodexBAvocetasLosDosExtremosDeUnaFirma.lean) | Los únicos destinos que harán falta para describir las excepciones son el último y su mitad. Dos pares tras los unos equivalen a cerrar la V anterior por un impar. | 10 |
| [R1004](cruces/CodexBAvocetasLosComienzosQueSeReordenan.lean) | Cinco reglas para convertir una firma en favorable sin cambiar su altura, peso ni llegada. | 6 |

## Las siete firmas y la exclusión inversa

[Ver la explicación](CodexBAvocetasSieteFirmas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1005](cruces/CodexBAvocetasElCatalogoDeLasSieteFirmas.lean) | Toda firma sin comienzo favorable tiene peso nulo, peso uno o uno de los seis bordes superiores. | 4 |
| [R1006](cruces/CodexBAvocetasQueParidadPermiteLaLlegada.lean) | El destino tras al menos un impar es unidad. A partir de dos impares, un resto cinco módulo nueve obliga a terminar en par. | 6 |
| [R1007](cruces/CodexBAvocetasCuatroParesNoAlcanzan.lean) | Con dos impares o más y a lo sumo cuatro pares, la última llegada fuerza un último paso impar. Su mitad obliga a quitar un par. | 4 |
| [R1008](cruces/CodexBAvocetasLasSieteFirmas.lean) | La lista de las firmas sin representante favorable es exacta. Cada una se alcanza. | 6 |

## Las posiciones de los bordes

[Ver la explicación](CodexBAvocetasSieteFirmas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1009](cruces/CodexBAvocetasElBitQueSeAnade.lean) | La firma de un representante concreto en el piso siguiente decide el bit añadido por la izquierda al escribir el índice en binario. | 4 |
| [R1010](cruces/CodexBAvocetasLasDosOperacionesDelBorde.lean) | Para ir del último destino al siguiente se suma la potencia de dos completa. Para llegar a su mitad se conserva el índice. | 2 |
| [R1011](cruces/CodexBAvocetasUnImparCadaDosPisos.lean) | Las posiciones de la única excepción de peso uno se traducen todas y se incorpora un extremo nuevo cada dos pisos. | 3 |
| [R1012](cruces/CodexBAvocetasLasDocePosiciones.lean) | Las firmas superiores sin inicio favorable sólo pueden aparecer a seis distancias del extremo o del medio. | 5 |

## El número exacto de índices sin copia

[Ver la explicación](CodexBAvocetasSieteFirmas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1013](cruces/CodexBAvocetasTodasLasPosiciones.lean) | Desde el séptimo piso basta buscar a seis distancias conocidas del centro y del extremo, más la lista de peso uno. | 2 |
| [R1014](cruces/CodexBAvocetasCuantasPosicionesTieneCadaParte.lean) | A cada exponente le corresponde un solo índice de peso uno. Los otros grupos son traslaciones de seis distancias distintas. | 6 |
| [R1015](cruces/CodexBAvocetasDoceMasLaMitad.lean) | Hay doce posiciones y una más por cada par de alturas redondeando hacia arriba. Se cuentan índices positivos estrictamente por debajo de la potencia de dos. | 8 |

## Por qué tampoco hay otra pareja vecina

[Ver la explicación](CodexBAvocetasSieteFirmas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1016](cruces/CodexBAvocetasLaQuintaDivision.lean) | Al menos tres impares impiden terminar en par en el destino superior incluso cuando se dispone de cinco ceros. | 4 |
| [R1017](cruces/CodexBAvocetasUnSoloVecinoImpar.lean) | El único índice impar que termina en el extremo superior con uno, tres o cinco pares está a quince del borde. Tiene cinco pares y al menos dos impares. | 4 |
| [R1018](cruces/CodexBAvocetasUnBordeNoTieneVecina.lean) | La única posibilidad impar a distancia quince queda entre huecos de las posibles posiciones pares. No hay pareja consecutiva de la misma firma. | 4 |

## Dos columnas reproducen todos los prefijos

[Ver la explicación](CodexBAvocetasSieteFirmas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1019](cruces/CodexBAvocetasLasDosColumnasGemelas.lean) | Cada comienzo favorable da dos columnas vecinas con las mismas llegadas que la original, un paso más tarde y para todo prefijo. | 6 |
| [R1020](cruces/CodexBAvocetasLaParejaDeLaMismaFirma.lean) | La réplica exacta en dos columnas adyacentes equivale a tener un comienzo favorable en la firma. Basta exigir igualdad en los prefijos cero y uno. | 6 |

## Seis alturas para eliminar los huecos

[Ver la explicación](CodexBAvocetasMargen.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1021](cruces/CodexBAvocetasCincoNivelesDeMargen.lean) | Todo peso al menos dos se vuelve favorable tras añadir cinco ceros al comienzo. Ningún margen menor sirve para todas las firmas. | 5 |
| [R1022](cruces/CodexBAvocetasTransportarLosCuatroRelojes.lean) | Dos columnas que coinciden rama por rama a fechas fijas pueden intercambiar un emparejamiento a plazo explícito. | 7 |
| [R1023](cruces/CodexBAvocetasElPesoUnoSeResuelveEnSeis.lean) | Después de la firma de peso uno sólo quedan dos cuartetos. Los dos pasan con seis pasos adicionales y ninguno con cinco. | 4 |
| [R1024](cruces/CodexBAvocetasDeUnaParejaATodoElPiso.lean) | Un acierto en cada par de columnas consecutivas cubre sin huecos seis niveles más abajo, con un aumento explícito de plazo. La dirección opuesta requiere un nivel. | 6 |

## Decisión finita del margen para cualquier largo

[Ver la explicación](CodexBAvocetasMargen.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1025](cruces/CodexBAvocetasUnaAlturaDeSemillas.lean) | Para un peso fijo, basta una altura con una racha por unidad. Las alturas mayores se obtienen añadiendo ceros. | 5 |
| [R1026](cruces/CodexBAvocetasLaPruebaFinitaDeUnMargen.lean) | Para copiar todas las firmas de peso al menos W en rachas de una longitud fijada, el margen elegido se decide comprobando sólo el peso W y un intervalo finito de alturas. | 4 |
| [R1027](cruces/CodexBAvocetasElAlgoritmoDelMargen.lean) | Tres comprobaciones binarias para las rachas, las semillas y el margen. La última decide un enunciado sobre infinitas alturas. | 4 |

## De una cobertura por tramos a un tablero sin huecos

[Ver la explicación](CodexBAvocetasMargen.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1028](cruces/CodexBAvocetasLeerLaRachaEnElTablero.lean) | Acertar sobre cada racha de la longitud solicitada da un plazo para sus llegadas. Dos pesos consecutivos bastan para resolver todos los pesos pequeños. | 5 |
| [R1029](cruces/CodexBAvocetasUnTramoDaTodoElTablero.lean) | Para un largo fijo, de un solo tablero cubierto en tramos se obtiene otro sin huecos a distancia fija. Cada firma de peso alto se recupera con el mismo plazo tras la llegada. | 4 |

## El tope para la primera coincidencia entre vecinos

[Ver la explicación](CodexBAvocetasRachasMinimas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1030](cruces/CodexBAvocetasLaDistanciaDeDosVecinos.lean) | Tras igualar las pendientes, los destinos de dos vecinos distan menos de dos veces la potencia de tres mayor, aunque crucen una potencia de dos. | 4 |
| [R1031](cruces/CodexBAvocetasUnaTandaComunDePares.lean) | Si los dos destinos son divisibles por una potencia de dos mayor o igual que dos veces sus pendientes, las dos firmas ya coinciden. | 3 |
| [R1032](cruces/CodexBAvocetasElPrecioDeNoCoincidir.lean) | Mientras dos vecinos de peso acotado no estén juntos, cada bloque suficientemente ancho consume al menos un impar entre ambos. | 6 |
| [R1033](cruces/CodexBAvocetasElLimiteDeLaPrimeraCopia.lean) | Tras el cuadrado de dos W más uno pasos, todos los miembros de cualquier intervalo de peso a lo sumo W ya coinciden en peso y llegada. | 5 |

## Una sola altura decide el primer peso

[Ver la explicación](CodexBAvocetasRachasMinimas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1034](cruces/CodexBAvocetasElTramoNoCruzaElCorte.lean) | Un tramo de peso bajo no puede atravesar el índice de todos los unos. Si contiene al menos dos posiciones, su proyección tampoco puede comenzar en cero. | 4 |
| [R1035](cruces/CodexBAvocetasYaNoNacenRachas.lean) | Después del límite todas las rachas proceden de un mismo tramo del piso anterior y de añadir una paridad común. No aparece ninguna por primera fusión. | 2 |
| [R1036](cruces/CodexBAvocetasUnaAlturaParaElPesoMinimo.lean) | Para saber si existe alguna racha de peso a lo sumo W en alguna altura basta una sola altura predeterminada, sin necesidad de comparar llegadas. | 4 |
| [R1037](cruces/CodexBAvocetasLaPrimeraRacha.lean) | El menor peso alcanzable existe para cada longitud. Desde el límite común, llegar a ese peso en un piso más sólo permite añadir un par. | 6 |

## El regreso de las mismas ausencias

[Ver la explicación](CodexBAvocetasRachasMinimas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1038](cruces/CodexBAvocetasElPeriodoDeLasRachasMinimas.lean) | En el menor peso las llegadas simplemente se dividen por dos módulo tres elevado al peso. Todo el conjunto vuelve al cabo del período de la unidad. | 6 |
| [R1039](cruces/CodexBAvocetasLaTablaDeLasAusencias.lean) | En el menor peso una sola tabla decide cada llegada y cada ausencia posterior por multiplicación modular. El período válido para todo el vector es explícito. | 4 |

## Saturación de los pesos siguientes

[Ver la explicación](CodexBAvocetasRachasMinimas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1040](cruces/CodexBAvocetasUnImparEnLaPosicionElegida.lean) | Insertar un impar en un tramo de pares permite fijar la llegada de toda una racha en el peso siguiente. Se calcula la posición módulo el orden de dos. | 4 |
| [R1041](cruces/CodexBAvocetasDeUnaRachaATodasLasUnidades.lean) | Una sola racha a peso W garantiza todas las llegadas permitidas a peso W más uno en cualquier altura con dos por tres elevado a W pasos adicionales. | 3 |
| [R1042](cruces/CodexBAvocetasCuatroPasosPorPesoAdicional.lean) | Tras completar el primer peso por encima del mínimo, bastan cuatro fechas más por cada peso adicional. La cota vale simultáneamente para todas las unidades. | 3 |

## Los tres regímenes y la implicación entre tableros

[Ver la explicación](CodexBAvocetasRachasMinimas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1043](cruces/CodexBAvocetasLosTresRegimenes.lean) | Para cada longitud hay un primer peso computable. Por debajo no hay rachas, en él se repite una tabla y por encima se cubren todas las unidades a partir de una cota explícita. | 3 |
| [R1044](cruces/CodexBAvocetasDeUnaRachaAUnTableroSinHuecos.lean) | Una racha concreta fija la distancia entre tableros y el peso máximo de los controles pequeños. El plazo de los pesos grandes no depende del largo de la racha. | 4 |

## La última ausencia de cada código determina el margen óptimo

[Ver la explicación](CodexBAvocetasUltimoHueco.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1045](cruces/CodexBAvocetasLaPrimeraFechaDeUnCodigo.lean) | La llegada normalizada por dos elevado a la fecha se conserva al añadir un par. Cada código posible tiene una fecha de entrada tras la que permanece en todas las alturas. | 6 |
| [R1046](cruces/CodexBAvocetasLaAlturaDeUnSoloRepresentante.lean) | Una llegada sin normalizar se conserva al anteponer ceros. Su primera columna se obtiene sin exigir ningún comienzo especial. | 4 |
| [R1047](cruces/CodexBAvocetasElUltimoHuecoDeCadaCodigo.lean) | Para decidir el margen simultáneo de todos los pesos basta comparar la fecha de cada código con la primera columna para la llegada que le corresponde justo un nivel antes. | 4 |
| [R1048](cruces/CodexBAvocetasUnaComparacionPorUnidad.lean) | Cada unidad determina una sola fila. El mayor de los defectos de las filas da el menor margen válido, incluidos los casos en que el defecto se trunca a cero. | 5 |

## La dirección de la copia en cada vuelta

[Ver la explicación](CodexBAvocetasVeintitres.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1049](cruces/CodexBAvocetasLaPosicionDeLaCopia.lean) | El cociente euclidiano del nuevo objetivo por tres elevado al peso sitúa la copia de todo el tramo, con un mismo desplazamiento para todos los prefijos. | 4 |
| [R1050](cruces/CodexBAvocetasElMismoTramoCadaVuelta.lean) | Cada período recoloca la racha y reproduce exactamente sus valores a la nueva altura. Entre ambas fechas todas las ramas de la copia nueva son pares. | 4 |

## Los tres plazos exactos de una racha infinita de ejemplos

[Ver la explicación](CodexBAvocetasVeintitres.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1051](cruces/CodexBAvocetasUnEncuentroAntesDeLaAltura.lean) | Si dos recorridos se encuentran con algún reloj anterior al corte, una de las dos llegadas visita a la otra. Si no hay esas visitas, todos los plazos se trasladan exactamente. | 3 |
| [R1052](cruces/CodexBAvocetasElPlazoDeLasCuatroLlegadas.lean) | Una firma sin visitas entre sus cuatro llegadas determina exactamente cada uno de los tres plazos. Hay un certificado finito cuando las llegadas alcanzan el ciclo usual. | 4 |
| [R1053](cruces/CodexBAvocetasLosTresPlazosDeVeintitresColumnas.lean) | Cálculo certificado de la racha inicial y de los tres plazos de toda columna con la misma firma, a cualquier altura. | 6 |
| [R1054](cruces/CodexBAvocetasVeintitresColumnasCadaVuelta.lean) | Una progresión infinita de alturas con veintitrés columnas seguidas y sus tres plazos exactos. En la ventana completa a plazo mínimo el único reparto posible es el tercero. | 6 |

## Dos visitas por el final de una misma palabra

[Ver la explicación](CodexBAvocetasTempranas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1055](cruces/CodexBAvocetasLasDosVisitasAlCorte.lean) | Al plazo de la altura se pueden llevar ambos relojes mayores al corte. Las visitas de las dos llegadas encajan en un mismo final de la palabra de paridades. | 5 |
| [R1056](cruces/CodexBAvocetasElPesoDeUnaVisita.lean) | El salto entre dos llegadas recorre literalmente las paridades del final de la columna. El peso de ese final acota tanto la visita como la separación entre los dos relojes. | 6 |
| [R1057](cruces/CodexBAvocetasElErrorAntesDelCorte.lean) | Cada reunión da una franja cerrada de anchura dos elevado a menos el peso total, con un solo signo de error. Las dos franjas comparten una misma coordenada. | 5 |
| [R1058](cruces/CodexBAvocetasUnSoloPasoEntreLlegadas.lean) | La única visita de un paso va de la segunda llegada a la tercera y exige llegada inicial máxima. Las otras dos ramas deben ser los extremos. | 3 |

## Los sumandos visibles y la estimación externa

[Ver la explicación](CodexBAvocetasTempranas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1059](cruces/CodexBAvocetasElTerminoQueSobrevive.lean) | La única entrada externa es una estimación de sumas de unidades con primos dos y tres, enunciada como hipótesis explícita. Se separan los sumandos por divisibilidad binaria. | 4 |
| [R1060](cruces/CodexBAvocetasLosCuatroTerminosVisibles.lean) | Si los exponentes binarios se separan al menos dos a dos, ninguna subsuma se anula. Incluso sin la separación intermedia sobrevive el primer término. | 3 |
| [R1061](cruces/CodexBAvocetasCuandoSeSeparanLosRelojes.lean) | La cota de sumas controla el producto de las dos escalas si los saltos difieren en al menos dos. En los casos vecinos basta comparar cada escala con su componente impar. | 2 |
| [R1062](cruces/CodexBAvocetasDosRelojesVecinos.lean) | Si las diferencias de reloj son iguales o consecutivas, sus factores de dos son comparables con los de tres. Esto basta para aplicar al primer sumando la estimación de unidades. | 3 |
| [R1063](cruces/CodexBAvocetasElUltimoCasoDelDeterminante.lean) | Cuando la visita corta dura un paso, la ecuación se reduce a la diferencia entre un múltiplo de tres y una potencia de dos. Se reúnen todos los casos bajo la misma estimación. | 4 |

## El tope común de peso para los encuentros tempranos

[Ver la explicación](CodexBAvocetasTempranas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1064](cruces/CodexBAvocetasLaCotaDelPesoAlCorte.lean) | La cota externa para sumas y la cota interna de error obligan a un peso acotado independientemente de la altura. Se conserva la constante externa como parámetro. | 4 |
| [R1065](cruces/CodexBAvocetasUnPesoParaTodaLaZonaTemprana.lean) | Una sola estimación de sumas para los primos dos y tres limita el peso de todas las columnas que aciertan antes del corte o justo en él, en todas las alturas. | 3 |

## El adelanto y el recorte de los cuatro relojes

[Ver la explicación](CodexBAvocetasPerfiles.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1066](cruces/CodexBAvocetasElSaltoQuePagaUnImpar.lean) | En todo corte anterior las cuatro ramas siguen en progresión. Si una llegada visita a otra de índice positivo, necesita al menos un impar y paga como máximo tres pasos por cada impar. | 3 |
| [R1067](cruces/CodexBAvocetasElAdelantoDelSegundoPar.lean) | De la pareja sin rama cero se obtiene un límite universal para el adelanto. Entre la reunión y el corte quedan menos de tres pasos por impar de la columna. | 5 |
| [R1068](cruces/CodexBAvocetasRecortarLosCuatroRelojes.lean) | En las columnas que se resuelven al corte o antes bastan los últimos siete pasos por impar para conservar el mismo plazo. El recorte funciona para los tres repartos. | 4 |

## Una tabla finita para todas las alturas siguientes

[Ver la explicación](CodexBAvocetasPerfiles.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1069](cruces/CodexBAvocetasElCatalogoDelPlazoTemprano.lean) | Un límite de peso permite tabular todos los repartos y todos los plazos tempranos con cuatro índices acotados. Sólo se consulta la firma del prefijo ya recorrido. | 4 |
| [R1070](cruces/CodexBAvocetasTodaDireccionSeRealiza.lean) | Los estados intermedios admisibles de peso a lo sumo W se realizan a cualquier profundidad de prefijo desde cuatro veces W. Se permite llegada de peso cero si el índice completo es positivo. | 4 |
| [R1071](cruces/CodexBAvocetasElMismoPerfilEnTodasLasAlturas.lean) | Para dos columnas con la misma dirección antes de sus últimos siete W pasos, un peso total acotado por W basta para que coincidan todas las respuestas de los tres repartos hasta el corte. | 3 |

## El regreso de todos los perfiles y la prueba de un peso

[Ver la explicación](CodexBAvocetasPerfiles.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1072](cruces/CodexBAvocetasTodasLasExcepcionesTempranasVuelven.lean) | Desde once veces el tope de peso, las columnas tempranas tienen exactamente los mismos perfiles posibles en cada altura, y cada una se repite multiplicando su índice por dos. Con peso fijado no se necesita la estimación externa. | 4 |
| [R1073](cruces/CodexBAvocetasUnaAlturaDecideCadaPesoTemprano.lean) | Sin estimaciones externas, para decidir si un peso w acierta a tiempo en alguna altura basta consultar el nivel 11w. Todo peso que pasa la prueba reaparece en todas las alturas siguientes. | 5 |

## Los únicos saltos compatibles en los dos primeros pesos

[Ver la explicación](CodexBAvocetasTrece.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1074](cruces/CodexBAvocetasLasVisitasDePesoUnoYDos.lean) | Salvo para la firma de peso dos y llegada dos, en los dos primeros pesos queda un índice sin pareja posible. Se comprueban los saltos hasta el límite de cada peso. | 3 |
| [R1075](cruces/CodexBAvocetasSoloElRepartoCruzado.lean) | Las ramas dos y tres deben visitar respectivamente a la cero y la uno. La visita de siete pasos queda excluida por la diferencia entre las ramas a tres pasos del final. | 3 |
| [R1076](cruces/CodexBAvocetasCincoPasosDesdeVeinte.lean) | Hasta peso dos, la columna acierta al corte si y sólo si cinco pasos antes de terminar la rama cero vale veinte y ha gastado exactamente un impar. | 4 |

## Los índices exactos desde la raíz 13

[Ver la explicación](CodexBAvocetasTrece.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1077](cruces/CodexBAvocetasLaDireccionDeUnSoloImpar.lean) | Una entrada con un solo paso impar y llegada prescrita queda determinada por el lugar de ese paso. Para llegar a veinte, detrás de él hay un número par de pasos. | 3 |
| [R1078](cruces/CodexBAvocetasTreceYCadaCuadrupleMasUno.lean) | La lista completa hasta peso dos parte de 13 y aplica tantas veces como se quiera la regla cuatro por el índice más uno. Se permite además cualquier número de duplicaciones iniciales. | 6 |

## Dos pasos ganados y el conteo de todas las copias

[Ver la explicación](CodexBAvocetasTrece.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1079](cruces/CodexBAvocetasLosDosPasosGanados.lean) | Desde la segunda raíz, dos pasos antes del corte las ramas llegan a 8, 44, 80 y 116. El reparto cruzado ya funciona en ese instante. | 3 |
| [R1080](cruces/CodexBAvocetasLosRelojesQueFaltan.lean) | Las copias de 13 necesitan el plazo completo. En las otras raíces falta un paso para la reunión de las ramas uno y tres si se pretende adelantar tres pasos. | 2 |
| [R1081](cruces/CodexBAvocetasLaPrimeraFechaDeCadaRaiz.lean) | El plazo mínimo es la altura para las copias de 13 y dos menos para todas las otras. Hasta el corte sólo sirve el reparto 02 y 13. | 5 |
| [R1082](cruces/CodexBAvocetasElConteoHastaPesoDos.lean) | La lista a plazo fijo y hasta peso dos se parametriza por un intervalo de enteros sin repetición. Se incluyen las alturas demasiado bajas para una sola copia. | 5 |
| [R1083](cruces/CodexBAvocetasElConteoEnCadaAltura.lean) | Que el recuento observado valga en todas las alturas equivale a descartar los pesos desde tres. A un tope dado el descarte se aplica también en alturas mayores al restringir los pesos. | 4 |

## Por qué bastan los relojes posteriores al corte en la última columna

[Ver la explicación](CodexBAvocetasUltimaColumna.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1084](cruces/CodexBAvocetasElRestoAlSumarUno.lean) | Al trasladar todas las entradas una unidad, los impares no aportan término extra y los pares sí. El resto es inferior a tres elevado al número de pasos y sólo se anula en una palabra de impares. | 4 |
| [R1085](cruces/CodexBAvocetasLosImparesDelBorde.lean) | En la última columna todas las ramas recorren d impares. Pasados otros t pasos con t al menos tres el resto es positivo y menor que tres a la t. | 5 |
| [R1086](cruces/CodexBAvocetasNoVolverAlTramoImpar.lean) | Desde altura 3t+3 ningún extremo al plazo d+t puede encontrarse con la palabra inicial de d impares si t es al menos tres. | 2 |
| [R1087](cruces/CodexBAvocetasTrasladarLasDosReuniones.lean) | El tablero al borde se decide con los relojes posteriores al corte. La regla de sustitución vale para los tres repartos. | 4 |

## Un representante por fase para cualquier plazo adicional fijo

[Ver la explicación](CodexBAvocetasUltimaColumna.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1088](cruces/CodexBAvocetasSepararElCoeficienteDelResto.lean) | Cuando M alcanza tres a la t, cada paso de la rama se reconoce por dos enteros. Ambos dependen del resto de M al dividirlo por dos a la t. | 5 |
| [R1089](cruces/CodexBAvocetasUnRepresentantePorResiduo.lean) | La tabla completa de igualdades de los cuatro relojes se obtiene de un módulo pequeño de M. Vale para todo M mayor o igual que tres a la t. | 5 |
| [R1090](cruces/CodexBAvocetasLaVueltaDelTresEntrePotenciasDeDos.lean) | La potencia de tres vuelve a uno con un período de dos elevado a t menos dos. A la vuelta siguiente gana exactamente un factor dos. | 4 |
| [R1091](cruces/CodexBAvocetasElBordeVuelveEnUnMapaFinito.lean) | Para cada plazo adicional t desde tres, a partir de la altura 3t+3 la última columna queda decidida por una tabla finita de fases. | 5 |

## Las primeras fases y los cuatro relojes del reparto único

[Ver la explicación](CodexBAvocetasUltimaColumna.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1092](cruces/CodexBAvocetasLasPrimerasFasesDelBorde.lean) | Con siete pasos después del corte ninguna fase sirve. Con ocho sirve una de 64, con nueve tres de 128. | 4 |
| [R1093](cruces/CodexBAvocetasDesdeLaTerceraAltura.lean) | El contraste directo de las alturas menores muestra que los tres criterios sirven desde altura tres. Sólo hay dos excepciones iniciales en la última columna. | 6 |
| [R1094](cruces/CodexBAvocetasOchoPasosYPesoSinCota.lean) | Hay pesos arbitrariamente grandes con plazo mínimo d+8, en contraste con el catálogo a plazo d. La fase siguiente de nueve también es exacta. | 5 |
| [R1095](cruces/CodexBAvocetasLosRelojesDeLasDosFases.lean) | Al primer plazo de ocho o de nueve el único reparto es 02 con 13. Se dan cuatro fechas que sirven en todas las alturas de cada fase. | 3 |

## Las copias conservan el primer plazo relativo

[Ver la explicación](CodexBAvocetasRachasDeOchoYNueve.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1096](cruces/CodexBAvocetasLaColaDeImparesEnCadaCopia.lean) | Desde una llegada máxima, añadir n unos binarios al índice hace que cada rama siga la última columna desde su fecha W. | 5 |
| [R1097](cruces/CodexBAvocetasUnaReunionAnteriorNoSePuedeOcultar.lean) | Si un reloj termina antes de entrar en la cola, se empujan los dos hasta su comienzo y se aplica la separación de la última columna con el aumento exacto de reloj. | 4 |
| [R1098](cruces/CodexBAvocetasLaFirmaYElPrimerPlazoDeLaCopia.lean) | En la racha prolongada se conserva el primer plazo relativo y, para ocho y nueve, las cuatro fechas y el único reparto. | 3 |

## Rachas de cualquier fase en cada altura suficientemente grande

[Ver la explicación](CodexBAvocetasRachasDeOchoYNueve.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1099](cruces/CodexBAvocetasElegirLaFaseEnCadaAltura.lean) | Cada longitud admite una altura base H. Al moverla menos de un período se puede elegir la fase del peso en cualquier piso suficientemente alto. | 4 |
| [R1100](cruces/CodexBAvocetasCualquierFilaFinitaEnCadaPisoAlto.lean) | Todas las fases de un tramo finito de plazos de la última columna se reproducen dentro de cada altura suficientemente grande, con el largo elegido y el peso a distancia acotada de la altura. | 3 |
| [R1101](cruces/CodexBAvocetasOchoYNueveEnRachasDeCualquierLargo.lean) | Cada piso suficientemente alto contiene una racha de cada primer plazo, con los mismos cuatro relojes y reparto único en las dos rachas. La distancia del peso a la altura queda acotada. | 3 |

## Una suma telescópica para el mapa reflejado

[Ver la explicación](CodexBAvocetasPeriodicidad.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1102](cruces/CodexBAvocetasLaSumaDelReflejo.lean) | La suma de dos a la fecha dividido por tres al peso telescopa para el mapa de signo menos. Vale en cualquier órbita positiva, incluso si no entra en un ciclo. | 4 |
| [R1103](cruces/CodexBAvocetasLasAlturasDePocoCrecimiento.lean) | Para cada constante M se puede acotar cuántas veces la potencia de tres queda por debajo de M por dos a la altura. No se determina la última fecha. | 4 |
| [R1104](cruces/CodexBAvocetasLasDosEscalasDelReflejo.lean) | Las potencias en los dos extremos de cualquier segmento se comparan sin divisiones. La distancia transportada está entre uno y su término principal. | 7 |

## Cuándo sólo cuentan los relojes posteriores al corte

[Ver la explicación](CodexBAvocetasPeriodicidad.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1105](cruces/CodexBAvocetasElFinalVistoDesdeElOtroExtremo.lean) | Al mirar una columna a distancia k del borde derecho, toda la trayectoria anterior al corte resta la distancia reflejada. A partir de ahí basta el término aditivo usual. | 4 |
| [R1106](cruces/CodexBAvocetasElPrecioDeUnRelojAnterior.lean) | Dos términos principales distintos y múltiplos del mismo entero se separan por lo menos por ese entero. El reloj que termina antes del corte queda acotado por la distancia y el plazo. | 3 |
| [R1107](cruces/CodexBAvocetasElPocoCrecimientoDeUnaVisita.lean) | El regreso desde la fecha final a una rama anterior al corte obliga a una de las alturas de poco crecimiento. El límite es polinómico en la distancia al borde. | 3 |
| [R1108](cruces/CodexBAvocetasNingunRelojAntesDelCorte.lean) | Si la escala reflejada supera el umbral explícito, una reunión prolongada hasta d+t tiene los dos relojes después del corte, para t al menos tres. | 3 |
| [R1109](cruces/CodexBAvocetasTodoElRelojEnLaLlegada.lean) | En las alturas de crecimiento suficiente basta mirar los encuentros de las cuatro llegadas. La escala deja espacio para comparar enteros y residuos por separado. | 3 |

## La tabla finita y el número de errores posibles

[Ver la explicación](CodexBAvocetasPeriodicidad.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1110](cruces/CodexBAvocetasLasDosCifrasDelReloj.lean) | En cada salida se separa el coeficiente de la escala y la corrección. La corrección cruzada cabe en el espacio reservado. | 5 |
| [R1111](cruces/CodexBAvocetasLaDistanciaQuePermiteUnaCita.lean) | Reunirse obliga a que la distancia reflejada en el corte sea menor que tres a la t. Basta una sola pareja de índices distintos. | 4 |
| [R1112](cruces/CodexBAvocetasLaSegundaCoordenadaDeLaTabla.lean) | Con la misma distancia reflejada, la igualdad de dos relojes se conserva al cambiar la escala por otra de igual resto binario. | 5 |
| [R1113](cruces/CodexBAvocetasLaTablaDelBordeDerecho.lean) | Una tabla de tamaño fijo da la respuesta exacta a distancia k salvo en una cantidad explícitamente acotada de alturas. La misma tabla sirve para todo k. | 7 |

## Certificado de infinitud y periodicidad de la respuesta

[Ver la explicación](CodexBAvocetasPeriodicidad.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1114](cruces/CodexBAvocetasLaVueltaDeUnaDistancia.lean) | Si la distancia reflejada vuelve a un mismo valor, la fase binaria y la respuesta de la tabla se repiten tras a lo sumo dos a la t menos dos vueltas. | 4 |
| [R1115](cruces/CodexBAvocetasDosAciertosConUnaDistancia.lean) | Se certifican infinitos aciertos exhibiendo una fecha donde la tabla acierta y la distancia vuelve después. Si esto falla la tabla sólo acierta un número explícito de veces. | 4 |
| [R1116](cruces/CodexBAvocetasCuantosAciertosObliganARepetir.lean) | Para k y t fijos, superar el número de errores más el de distancias da una prueba de infinitud. Es equivalente a la existencia de dos fechas concretas. | 4 |
| [R1117](cruces/CodexBAvocetasLaPeriodicidadDeLaRespuesta.lean) | En toda distancia fija al borde derecho y con al menos tres pasos extra la respuesta acaba siendo periódica, sin suponer que el mapa reflejado alcance un ciclo. | 4 |

## El mismo período para todas las distancias iniciales

[Ver la explicación](CodexBAvocetasPeriodoComun.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1118](cruces/CodexBAvocetasUnPeriodoParaTodasLasDistancias.lean) | Con t fijo existe un período común a todas las distancias de partida. Sólo hay que tomar en cuenta ciclos que contienen un entero menor que tres a la t. | 6 |
| [R1119](cruces/CodexBAvocetasLasDistanciasQueNoVuelven.lean) | Antes de una posible vuelta sólo hay una visita a cada distancia pequeña. Los aciertos de la tabla que no se reproducen comparten una cota independiente de la entrada. | 4 |

## Un tope menor para el tamaño de la tabla

[Ver la explicación](CodexBAvocetasPeriodoComun.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1120](cruces/CodexBAvocetasUnSextoDelFactor.lean) | El término extra de cualquier palabra del atajo es a lo sumo un sexto de dos a la longitud por tres al peso. La constante es exacta a peso uno. | 4 |
| [R1121](cruces/CodexBAvocetasElCuartoDeLaEscalaBinaria.lean) | Con las dos reuniones la distancia reflejada multiplicada por cuatro no supera dos a la t. Para demostrarlo basta la pareja que incluye a la rama cero. | 4 |

## El censo de los mínimos y las 33 vueltas

[Ver la explicación](CodexBAvocetasPeriodoComun.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1122](cruces/CodexBAvocetasComprobarSoloLosMinimos.lean) | Para fijar el período basta probar que cada entero positivo hasta un límite baja o regresa a sí mismo después de un divisor del período. | 5 |
| [R1123](cruces/CodexBAvocetasTreintaYTresVueltas.lean) | El censo de mínimos hasta dos a la 32 permite fijar el mismo período para márgenes de tres a 34. La comprobación del censo queda como hipótesis. | 4 |

## Los quince valores cíclicos que pueden intervenir hasta once pasos

[Ver la explicación](CodexBAvocetasOncePasos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1124](cruces/CodexBAvocetasLosCiclosDeLasPrimerasFases.lean) | Para los márgenes hasta diez basta revisar los enteros hasta 256. El núcleo certifica por descenso los posibles períodos y obtiene las distancias que están dentro de un ciclo. | 5 |
| [R1125](cruces/CodexBAvocetasLasTresListasDelReflejo.lean) | Para once pasos sólo se necesitan los enteros hasta 512. En un ciclo sólo es posible acertar pasando por una de tres listas concretas. | 5 |

## Las fases que certifican la equivalencia con los tres ciclos

[Ver la explicación](CodexBAvocetasOncePasos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1126](cruces/CodexBAvocetasElegirElPesoEnUnCiclo.lean) | Para volver a acertar basta poder ajustar el peso en las vueltas de un ciclo hasta una fase aceptada por la tabla. | 4 |
| [R1127](cruces/CodexBAvocetasLasDosParidadesDelDiez.lean) | El ciclo de cinco, siete y diez aporta dos impares cada tres pasos. Las dos paridades dan aciertos recurrentes en el diez, una en el margen diez y otra en el once. | 3 |
| [R1128](cruces/CodexBAvocetasOncePasosDetectanLosTresCiclos.lean) | El mapa reflejado entra en uno de los tres ciclos si y sólo si en la columna que queda a esa distancia del borde las dos parejas aciertan infinitas veces a plazo d más once. | 4 |

## Qué distingue los márgenes siete, ocho, nueve, diez y once

[Ver la explicación](CodexBAvocetasOncePasos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1129](cruces/CodexBAvocetasUnaFaseFueraDelUno.lean) | Entre las distancias cíclicas distintas de uno, al margen diez sólo sirve la distancia diez en la fase 72 módulo 256. | 4 |
| [R1130](cruces/CodexBAvocetasDeSieteANuevePasos.lean) | En ocho y en nueve el acierto recurrente equivale a entrar en uno. Hasta siete sólo se dan aciertos aislados a distancia fija. | 5 |
| [R1131](cruces/CodexBAvocetasOnceEsElPrimerMargenComun.lean) | La distancia 17 exige once pasos extra para obtener infinitas reuniones. Un margen fijo menor nunca cubre a la vez los tres ciclos. | 4 |

## El intervalo de razones que exige una cita con la rama cero

[Ver la explicación](CodexBAvocetasDosEscalas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1132](cruces/CodexBAvocetasUnaColumnaJuntoAUnaFraccion.lean) | Se elige una columna a distancia dos a la b más e del borde. Cada rama admite una descripción con el mismo error inicial e. | 5 |
| [R1133](cruces/CodexBAvocetasMedirCualquierReloj.lean) | Se controla cada reloj antes y después de la fecha b. La escala central sólo depende del peso y el error normalizado no pasa de un dieciseisavo. | 2 |
| [R1134](cruces/CodexBAvocetasLaSeparacionDeLosDosFactores.lean) | Una reunión con la rama cero exige dos factores con cociente estrictamente mayor que uno. Se acota su exceso por los dos lados. | 3 |
| [R1135](cruces/CodexBAvocetasLosExponentesDeUnaCita.lean) | Se extraen dos potencias de dos y tres con exponentes acotados por el plazo más dos. El factor común del tramo se cancela. | 3 |

## Dos escalas incompatibles por un determinante entero

[Ver la explicación](CodexBAvocetasDosEscalas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1136](cruces/CodexBAvocetasDosLogaritmosEnUnaFranja.lean) | El logaritmo del cociente queda entre uno sobre ocho B y dos sobre B. Sólo se usan las desigualdades elementales del logaritmo. | 3 |
| [R1137](cruces/CodexBAvocetasElDeterminanteDeDosEscalas.lean) | Dos formas enteras en logaritmos de dos y tres no pueden ser pequeñas en escalas tan separadas con los coeficientes binarios acotados. El determinante tendría módulo entre cero y uno. | 3 |
| [R1138](cruces/CodexBAvocetasUnaDeLasDosFranjasEstaVacia.lean) | Si B es al menos 32 veces la cota D, las franjas de B y de B al cuadrado no pueden contener las dos una de las razones exigidas. | 4 |

## Huecos de largo exponencial con el margen fijado

[Ver la explicación](CodexBAvocetasDosEscalas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1139](cruces/CodexBAvocetasLaMismaEscalaParaTodaLaRacha.lean) | Entre dos posiciones relativas al borde una misma elección sirve para todos los desplazamientos que cumplen las dos cotas. La primera rama no puede encontrar a ninguna de las otras tres. | 3 |
| [R1140](cruces/CodexBAvocetasUnTramoSinParejaParaElCero.lean) | Con una lista consecutiva de distancias cuyo peso es suficiente, se obtiene un tramo de pago imposible para el plazo dado. El orden de los índices se invierte. | 3 |
| [R1141](cruces/CodexBAvocetasUnHuecoDeLargoExponencial.lean) | Sin preparar semillas se obtiene un tramo entero de ramas cero aisladas. El largo crece como dos a la altura menos el margen, dividido por un polinomio de grado cuatro. | 4 |

## La semilla de llegada máxima y la cota inferior del plazo

[Ver la explicación](CodexBAvocetasDosEscalas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1142](cruces/CodexBAvocetasLosUnosDetrasDelHueco.lean) | La misma semilla de llegada máxima que producía aciertos tempranos después del corte da una lista de distancias con peso casi máximo para crear huecos más largos en el tiempo. | 3 |
| [R1143](cruces/CodexBAvocetasElCosteDeLasDosEscalas.lean) | Un criterio con enteros decide cuándo la elección de escala deja peso suficiente. El coste multiplicativo crece como mucho con la sexta potencia del plazo más dos. | 5 |
| [R1144](cruces/CodexBAvocetasElPolinomioFrenteAlExponencial.lean) | La corrección de grado seis se absorbe por una potencia de dos. Las cotas fijan también desde qué altura el plazo d queda descartado. | 5 |
| [R1145](cruces/CodexBAvocetasElPlazoQueNecesitaElAmarre.lean) | Para cubrir todos los tramos de largo fijo hacen falta más de logaritmo en base dos de seis pasos por altura salvo una corrección logarítmica explícita. Antes de la cota hay un tramo de ramas cero aisladas. | 4 |

## Muchos tramos sin una sola reunión

[Ver la explicación](CodexBAvocetasSeisParejas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1146](cruces/CodexBAvocetasCadaRelojConErrorDeUnaUnidad.lean) | Dentro de un bloque binario de dos a la b columnas se puede variar todo el residuo inferior. El error de cada reloj al quitar la potencia principal no pasa de una unidad del coeficiente alto. | 3 |
| [R1147](cruces/CodexBAvocetasLaRazonEnUnaEscalaComun.lean) | Se normalizan los dos relojes a un denominador dos por tres a la Q. El numerador queda definido por las dos diferencias con signo trasladadas por Q. | 5 |
| [R1148](cruces/CodexBAvocetasLosLimitesDeCadaRazon.lean) | Un encuentro en una rama de índice menor exige un factor mayor por al menos un cuarto. También se acota el factor por arriba a partir de la posición del bloque. | 2 |
| [R1149](cruces/CodexBAvocetasDiecinuevePosicionesPorPendiente.lean) | En una misma pareja y con el mismo cociente, dos posiciones compatibles distan menos de diecinueve. Un resto módulo diecinueve decide la posición. | 5 |
| [R1150](cruces/CodexBAvocetasContarLosBloques.lean) | En cualquier conjunto de posiciones de la franja sólo una cantidad lineal en el plazo y en el rango de ternarios puede admitir algún encuentro de cualquier pareja. | 2 |
| [R1151](cruces/CodexBAvocetasLasSeisParejasAisladas.lean) | Cada posición que queda fuera del recuento separa las seis parejas en todas sus columnas de peso suficiente. | 4 |
| [R1152](cruces/CodexBAvocetasLaMitadDerechaDeLosBloques.lean) | Como mínimo un cuarto de los bloques tiene las seis parejas separadas en toda columna de peso suficiente. | 3 |
| [R1153](cruces/CodexBAvocetasUnTramoEnCadaBloque.lean) | La misma posición dentro de cada bloque recoge un tramo sin reuniones. Los tramos son disjuntos. | 5 |
| [R1154](cruces/CodexBAvocetasMuchosTramosLargos.lean) | Sin semillas se pueden prolongar los tramos como dos elevado a la altura menos el exceso del plazo, dividido por el cuadrado del plazo más uno. | 4 |
| [R1155](cruces/CodexBAvocetasUnCuartoDeLosBloques.lean) | Cuando se elige el sufijo que termina en unos se pueden gastar todos los pasos que deja libres el coste de los bits altos. | 4 |
| [R1156](cruces/CodexBAvocetasLaCorreccionLogaritmica.lean) | Se descuenta dieciséis más la parte entera del logaritmo binario de la altura. Se conserva al menos un cuarto de los bloques. | 4 |
| [R1157](cruces/CodexBAvocetasElPlazoDeLasSeisParejas.lean) | Para cubrir todos los tramos con al menos una reunión se necesita un plazo mayor que el de R1145, con la corrección reducida a logaritmo en base dos de seis por el logaritmo de la altura más una constante. | 5 |

## Una pareja fija en la misma altura

[Ver la explicación](CodexBAvocetasUnaPareja.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1158](cruces/CodexBAvocetasUnaReglaParaCuatroEntradas.lean) | Se considera toda regla sobre cuatro entradas estable al avanzar un paso simultáneo. Una altura da todas las inferiores, incluso con plazo fijo. | 5 |
| [R1159](cruces/CodexBAvocetasDeUnaColumnaBinariaATres.lean) | Una preimagen impar transforma el paso dos elevado a k más uno por S en el paso tres por S. Los cuatro números avanzan juntos. | 4 |
| [R1160](cruces/CodexBAvocetasElCosteDeUnaPreimagen.lean) | Un cálculo con el resto módulo tres elevado a a certifica que una columna se obtiene a partir de una altura permitida. | 2 |
| [R1161](cruces/CodexBAvocetasQuincePasosPosibles.lean) | Se verifican en el núcleo quince tamaños de paso con sus clases de restos permitidos. Los módulos de los restos dividen a ochenta y uno. | 3 |
| [R1162](cruces/CodexBAvocetasCopiarLasMascaras.lean) | Cada marca de la máscara de una fila está antes del tamaño del paso y conserva un resto permitido. | 4 |
| [R1163](cruces/CodexBAvocetasDieciseisRondasParaLosRestos.lean) | En dieciséis rondas se duplican las posiciones cubiertas para todo paso unitario módulo ochenta y uno. Cálculo de las cincuenta y cuatro posibilidades en el núcleo. | 2 |
| [R1164](cruces/CodexBAvocetasLaPosicionDeCadaNumero.lean) | La posición comprimida conserva cada resto utilizado y todas las traslaciones por múltiplos del paso. | 5 |

## Recuperar el doble del intervalo en dieciséis rondas

[Ver la explicación](CodexBAvocetasUnaPareja.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1165](cruces/CodexBAvocetasTresMarcasArrastranLaCuarta.lean) | Con las dos entradas inferiores y una superior ya justificadas, la regla de la columna permite justificar la otra superior. Se conserva el coste de una sola aplicación. | 3 |
| [R1166](cruces/CodexBAvocetasLaGarantiaDeUnaRonda.lean) | Una ronda entera sólo gasta el coste de una aplicación, pues todas las filas consultan las posiciones anteriores a la ronda. | 4 |
| [R1167](cruces/CodexBAvocetasSeDuplicaLaFranja.lean) | Los dieciséis pasos de propagación cubren todo origen menor que el doble del corte que no sea múltiplo del módulo inferior. | 5 |
| [R1168](cruces/CodexBAvocetasLaInduccionPorAlturas.lean) | Una sola altura que cumple una regla estable permite justificar todas las entradas positivas por debajo del doble de su tamaño. Se explicitan la base y el coste. | 3 |
| [R1169](cruces/CodexBAvocetasOchentaPasosParaLaBase.lean) | La pertenencia al ciclo uno dos al tiempo t es creciente. Los primeros doscientos cincuenta y cinco ya están dentro al tiempo ochenta. | 7 |
| [R1170](cruces/CodexBAvocetasCadaRamaAltaTieneCompania.lean) | Basta que las dos ramas altas se reúnan entre sí o que cada una llegue a alguna rama baja. No es necesario que las dos bajas elegidas sean distintas. | 6 |
| [R1171](cruces/CodexBAvocetasLaParteBajaDeUnSoloTablero.lean) | El éxito de R653 con largo uno en una altura garantiza que todos los positivos menores que el doble del tamaño llegan al uno, con un plazo explícito. | 6 |
| [R1172](cruces/CodexBAvocetasUnSoloRepartoEnLaMismaAltura.lean) | En la misma altura, el requisito de compañía para las dos ramas altas da el reparto fijo de las dos primeras entre sí y las dos últimas entre sí. Se cuantifica el plazo. | 5 |
| [R1173](cruces/CodexBAvocetasUnaParejaEnLugarDeDos.lean) | En cada altura son equivalentes con plazo libre el tablero binario completo, las citas de las dos ramas altas, el reparto fijo y la condición de compañía. | 6 |

## Las impares y cuatro excepciones que se repiten

[Ver la explicación](CodexBAvocetasImpares.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1174](cruces/CodexBAvocetasUnaFirmaConIndiceImpar.lean) | Para copiar una firma en un índice impar del piso siguiente se puede usar cualquier comienzo favorable. Hay una posibilidad adicional a partir de una plantilla de siete bits. | 5 |
| [R1175](cruces/CodexBAvocetasCuandoTodosLosIndicesSonPares.lean) | La obstrucción exacta a que una firma tenga copia impar está en los dos primeros márgenes de cada extremo y en el peso uno. | 5 |
| [R1176](cruces/CodexBAvocetasCuatroFirmasAltasSinImpar.lean) | En cada altura desde seis hay exactamente cuatro firmas de peso al menos dos que no tienen índice impar. La quinta excepción tiene peso uno. | 4 |
| [R1177](cruces/CodexBAvocetasLasSeisPosicionesSinImpar.lean) | Para las cuatro firmas de peso alto, las posiciones exactas se obtienen restando dos, seis y ocho al extremo y al centro. | 3 |
| [R1178](cruces/CodexBAvocetasDosDistanciasEnDosExtremos.lean) | Para cualquier firma de peso al menos dos basta un índice impar o restar dos u ocho a la mitad del ancho o al ancho completo. | 3 |
| [R1179](cruces/CodexBAvocetasTrasladarLaParejaAlta.lean) | Una reunión de las ramas altas se conserva entre firmas iguales. El peso uno sólo necesita siete pasos desde el corte. | 6 |
| [R1180](cruces/CodexBAvocetasLasImparesYCuatroMas.lean) | A la misma altura, todas las parejas altas se reducen a las de índices impares más cuatro posiciones, con un coste explícito. | 5 |
| [R1181](cruces/CodexBAvocetasElMargenDeCuatroParaLasImpares.lean) | Cuatro alturas extra bastan para copiar todas las firmas de peso al menos dos en índices impares. Es el menor margen universal para este tipo de copia. | 5 |

## Las firmas nuevas que resisten el corte

[Ver la explicación](CodexBAvocetasNuevas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1182](cruces/CodexBAvocetasLaUltimaRamaNoPuedeBajar.lean) | Si la rama tres entra debajo del corte antes de terminar la palabra, la dos entra con ella. Resistir obliga a un peso alto en cada prefijo. | 4 |
| [R1183](cruces/CodexBAvocetasLasFirmasNuevasQueResisten.lean) | Para decidir si una firma aparece por primera vez sólo hay que mirar el piso anterior. Todos sus índices de estreno son impares. | 5 |
| [R1184](cruces/CodexBAvocetasReunionOEntradaEnElCiclo.lean) | La alternativa entre una reunión y dos entradas ya resueltas es estable. Se pueden usar las mismas dieciséis rondas con un desplazamiento del reloj. | 7 |
| [R1185](cruces/CodexBAvocetasUnaSolaBajadaLiberaLaFirma.lean) | Si una sola aparición en la primera altura baja del corte, las dos salidas altas se justifican para todas las copias de esa firma. | 4 |
| [R1186](cruces/CodexBAvocetasElPlazoDeLaListaDeFirmas.lean) | Cada altura nueva gasta dieciséis veces el plazo de la lista más diecisiete veces la altura. Se obtiene una cota conjunta cuadrática en la altura y lineal en el plazo. | 4 |
| [R1187](cruces/CodexBAvocetasLaListaExactaDeSalidas.lean) | El tablero completo a una altura equivale a pedir sólo las reuniones en las salidas de firmas nuevas que resisten, de esa altura y de las anteriores. | 6 |

## Número de preguntas y control ejecutable

[Ver la explicación](CodexBAvocetasNuevas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1188](cruces/CodexBAvocetasLaSumaSegunElPesoBinario.lean) | Los dos levantamientos binarios de cada índice suman el mismo factor al polinomio de los pesos. La fórmula vale también si se cuenta sólo a los impares. | 4 |
| [R1189](cruces/CodexBAvocetasElPesoDeUnaFirmaDificil.lean) | Los índices impares con peso suficiente para la lista nueva tienen una cota exponencial por suma ponderada entera. | 4 |
| [R1190](cruces/CodexBAvocetasCuantasParejasHayEnLaLista.lean) | Las preguntas de una altura y las anteriores se cuentan por firmas distintas. Ninguna se añade en dos alturas. | 4 |
| [R1191](cruces/CodexBAvocetasDiecinueveVeinteavos.lean) | Incluyendo todas las alturas anteriores, el total de preguntas es a lo sumo tres veces dos elevado a diecinueve veinteavos de la altura. | 4 |
| [R1192](cruces/CodexBAvocetasUnSoloBarridoParaLasFirmas.lean) | Una firma entra en la lista del piso exactamente si se ve en algún impar y nunca se ve en un par ni en una columna que baje antes del corte o en él. | 6 |
| [R1193](cruces/CodexBAvocetasLaPruebaFinitaDeLaLista.lean) | El algoritmo deduplica las preguntas y decide todas las citas de la lista a plazo fijo. Con plazo libre equivale al tablero sin huecos de la misma altura. | 6 |

## Los estados de las excepciones

[Ver la explicación](CodexBAvocetasEstados.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1194](cruces/CodexBAvocetasCuatroPasosParaLaParejaAlta.lean) | La salida a distancia uno con peso par reúne a las dos ramas altas en dos y cuatro pasos. Hay rachas de longitud arbitraria con ese plazo en todo piso suficientemente alto. | 5 |
| [R1195](cruces/CodexBAvocetasUnBloqueAlineadoEnCadaAltura.lean) | Para cada anchura potencia de dos, todo piso grande tiene un bloque completo de esa anchura que ya pasa a cuatro pasos del corte. | 4 |
| [R1196](cruces/CodexBAvocetasEnCadaPrefijoHayExcepciones.lean) | Si Collatz falla, en todo prefijo binario fijo hay tramos arbitrarios de separaciones definitivas entre las ramas altas, en cada altura grande. | 4 |
| [R1197](cruces/CodexBAvocetasUnSoloPrefijoDeLongitudAcotada.lean) | En el criterio binario basta un único bloque de tamaño relativo fijo, que puede cambiar de un piso al siguiente. | 3 |
| [R1198](cruces/CodexBAvocetasLaLecturaDeLasColumnas.lean) | Lectura de d bits con ceros iniciales desde el dígito más significativo y una misma transición en cada paso. | 3 |
| [R1199](cruces/CodexBAvocetasDosConjuntosDeEstados.lean) | El conjunto de estados alcanzables avanza por el último bit. El de estados seguros avanza por el primero. | 3 |
| [R1200](cruces/CodexBAvocetasUnPeriodoParaLaEntradaYLaSalida.lean) | Para un lector con N estados, los dos conjuntos conjuntamente tienen un período que empieza antes de la fecha 4^N. | 4 |
| [R1201](cruces/CodexBAvocetasAcortarUnPrefijoSinCambiarLaAltura.lean) | Un bloque completo de anchura al menos 2^(4^N) obliga a otro de tamaño relativo al menos 2^(-4^N) en la misma palabra de respuestas. | 3 |
| [R1202](cruces/CodexBAvocetasLosEstadosDeLasExcepciones.lean) | Si Collatz falla, todo lector con número fijo de estados termina equivocándose en cada piso, aunque se le permita clasificar a voluntad los encuentros tardíos. | 4 |
| [R1203](cruces/CodexBAvocetasDosMapasParaElMismoCriterio.lean) | Equivalencias con las excepciones definitivas y con el mapa decidible a plazos variables. Cambiar de lector en cada piso no altera la exigencia. | 5 |

## El coste de los bloques y los mapas a plazo corto

[Ver la explicación](CodexBAvocetasPlazoEstados.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1204](cruces/CodexBAvocetasLaMitadDeCadaPrefijo.lean) | Se pueden contar bloques de las seis parejas dentro de cualquier prefijo binario, incluso el de ceros. | 4 |
| [R1205](cruces/CodexBAvocetasUnaSeparacionDentroDelBloque.lean) | Al reservar suficientes posiciones en un mismo prefijo hay una columna que no reúne ninguna de las seis parejas hasta Q. | 3 |
| [R1206](cruces/CodexBAvocetasElCosteDeUnBloqueCompleto.lean) | Si en un prefijo de a lo sumo B bits cada columna positiva reúne alguna pareja, el coste Q tiene cota explícita en B y d. | 3 |
| [R1207](cruces/CodexBAvocetasLoQueDebeCubrirUnLector.lean) | Basta exigir el sí para la pareja alta temprana y permitir para cada sí cualquier pareja hasta Q. Un lector pequeño aún obliga a un bloque costoso. | 4 |
| [R1208](cruces/CodexBAvocetasSepararLaPendienteDelPolinomio.lean) | Un múltiplo entero evita redondeos en la comparación con cualquier pendiente racional estrictamente menor que el logaritmo binario de seis. | 4 |
| [R1209](cruces/CodexBAvocetasLasPendientesPorDebajoDeSeis.lean) | Toda pendiente b/a con 2^b menor que 6^a deja de ser posible para cubrir con alguna pareja un prefijo de longitud acotada. | 5 |
| [R1210](cruces/CodexBAvocetasNoBastanLosEstadosALosCuatroPasos.lean) | Los mapas de la pareja alta en cualquier plazo entre d+4 y una pendiente subcrítica requieren cada vez más estados, sea cierta o falsa Collatz. | 4 |

## La distancia y el número de copias de una firma

[Ver la explicación](CodexBAvocetasDistancias.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1211](cruces/CodexBAvocetasElMayorSaltoEnCadaPeso.lean) | Antes de cada paso impar de una copia que resiste, la potencia de dos queda acotada por el mayor salto admisible con el peso previo. | 4 |
| [R1212](cruces/CodexBAvocetasDoceCargosConsecutivos.lean) | En todo tramo de doce pesos, la suma de los doce cargos normalizados queda a lo sumo en doce. | 6 |
| [R1213](cruces/CodexBAvocetasUnaUnidadPorPasoImpar.lean) | La suma normalizada de todos los cargos máximos es a lo sumo el peso menos un cuarto para cualquier peso positivo. | 3 |
| [R1214](cruces/CodexBAvocetasElSumandoDeLaColumna.lean) | Se sigue el término aditivo de la fórmula afín en cada prefijo, con una cota inferior universal y un cargo máximo si hay resistencia. | 7 |
| [R1215](cruces/CodexBAvocetasElAhorroDelPrimerImpar.lean) | Si el índice inicial es impar, el primer cargo real es uno y el máximo era dos. Esa unidad se conserva al normalizar los demás cargos. | 5 |
| [R1216](cruces/CodexBAvocetasLaVentanaDeLasCopias.lean) | Toda copia resistente de una firma positiva se encuentra en las w posiciones anteriores a un centro computable que incluye el extremo derecho. | 6 |
| [R1217](cruces/CodexBAvocetasElNumeroDeCopiasQuePermanecen.lean) | Una pregunta de peso w de la lista tiene a lo sumo el máximo de uno y la parte entera de w/2 copias. | 4 |

## Un mapa finito de todas las copias a número de pares fijo

[Ver la explicación](CodexBAvocetasPerfilesDeCopias.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1218](cruces/CodexBAvocetasLeerLosImparesEnOrdenInverso.lean) | La palabra registra para cada paso impar cuántos pares lo precedieron. Se lee desde el último impar y se conserva el término aditivo exacto. | 5 |
| [R1219](cruces/CodexBAvocetasUnCambioDeEstadoPorImpar.lean) | Dos palabras se comparan con una división exacta por tres en cada letra. Si una división falla se rechaza la comparación. | 4 |
| [R1220](cruces/CodexBAvocetasLaDivisibilidadDeLaDiferencia.lean) | Para dos columnas de igual peso y altura, llegar al final sin fallo certifica salidas idénticas. El estado de llegada mide la distancia con signo. | 4 |
| [R1221](cruces/CodexBAvocetasLasCotasDelComparador.lean) | Con s pasos pares hay como máximo 2^(s+1)-1 estados enteros de éxito. Al fallar una división se rechaza la comparación. | 5 |
| [R1222](cruces/CodexBAvocetasTodaPalabraOrdenadaSeRealiza.lean) | Cada lista no creciente de letras entre cero y s se realiza en una columna con s pasos pares. Se incluye el índice auxiliar cero. | 5 |
| [R1223](cruces/CodexBAvocetasLaUnicidadDeCadaPalabra.lean) | Entre los índices del piso hay una biyección con las palabras ordenadas, si se especifican las cantidades de pares e impares. | 6 |
| [R1224](cruces/CodexBAvocetasElUltimoEstadoRecuerdaLaParidad.lean) | El número de pasos pares antes del primer impar se lee en el extremo de la palabra. Su positividad detecta una copia antigua. | 4 |
| [R1225](cruces/CodexBAvocetasBuscarTodasLasPalabrasDeLaFirma.lean) | A cada letra se permite elegir una letra menor o igual que la anterior para la segunda palabra. Quedan registrados el desplazamiento y la paridad. | 4 |
| [R1226](cruces/CodexBAvocetasLasCopiasEnElEstadoFinal.lean) | Las rutas desde la diferencia cero enumeran exactamente los índices de una misma firma. Se identifican todas las copias impares y pares. | 3 |
| [R1227](cruces/CodexBAvocetasConcatenarLasRutasDeCopias.lean) | Para separar un tramo se conserva el último número de pares permitido y la diferencia entera acumulada en la unión. | 3 |
| [R1228](cruces/CodexBAvocetasSiNoBajaLaSegundaLetra.lean) | En una racha con las dos letras fijas, restar la diferencia de las potencias de dos transforma cada paso en una multiplicación por dos tercios. | 4 |
| [R1229](cruces/CodexBAvocetasUnaRachaObligaAlBucle.lean) | Si las dos letras permanecen constantes durante s+1 impares, la ruta ya está en el punto fijo y se puede repetir cualquier número de veces. | 3 |
| [R1230](cruces/CodexBAvocetasAcortarLasRachasDePasosImpares.lean) | Una racha suficientemente larga permite quitar una letra o agregar las que se desee conservando los dos estados de sus extremos. | 3 |
| [R1231](cruces/CodexBAvocetasLasRachasDeUnaPalabra.lean) | Una palabra con s pasos pares se especifica mediante las s+1 longitudes de sus rachas de pasos impares, algunas de las cuales pueden ser cero. | 6 |
| [R1232](cruces/CodexBAvocetasElRecorteSimultaneoDeLasRachas.lean) | Al truncar por separado todas las longitudes en (s+1)^2 se conserva cada estado final de la búsqueda de copias. | 4 |
| [R1233](cruces/CodexBAvocetasElPerfilDeTodasLasCopias.lean) | El perfil de una columna contiene cada desplazamiento con signo hasta una copia y cuántos pares preceden al primer impar de esa copia. | 5 |
| [R1234](cruces/CodexBAvocetasUnRepresentanteDeAlturaAcotada.lean) | Para cada número s de pasos pares, todos los perfiles de copias de peso positivo aparecen ya a más tardar en la altura s+(s+1)^3. Se conserva la primera aparición. | 3 |

## Qué copias resisten con un número fijo de pasos pares

[Ver la explicación](CodexBAvocetasDatos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1235](cruces/CodexBAvocetasLasTresVecesDelNumeroDePares.lean) | En una columna con s pasos pares sólo las primeras 3s fechas pueden ser necesarias para decidir si resiste, sin importar la altura. | 5 |
| [R1236](cruces/CodexBAvocetasBastaMirarLasCopiasCercanas.lean) | Para la decisión exacta basta el perfil y las primeras 3s comparaciones en los desplazamientos de valor absoluto inferior a 2^s. | 3 |
| [R1237](cruces/CodexBAvocetasElErrorDeLosPrimerosBits.lean) | El término aditivo hasta k lo dan los k bits bajos, y nunca supera la diferencia entre tres y dos elevados a k. | 5 |
| [R1238](cruces/CodexBAvocetasUnConjuntoFinitoDeUmbrales.lean) | Una comparación lineal entera en el índice y el tamaño decide la bajada de una copia. El término independiente pertenece a un intervalo que sólo depende de s. | 2 |
| [R1239](cruces/CodexBAvocetasLeerElUmbralBitABit.lean) | Una tabla finita de comparaciones lineales se actualiza con cada nuevo bit alto a bajo mediante división entera por dos. | 3 |
| [R1240](cruces/CodexBAvocetasLosDatosFinitosDelIndice.lean) | Un estado finito lee la columna en binario de izquierda a derecha. Conserva la altura truncada, el residuo y todas las comparaciones acotadas. | 4 |
| [R1241](cruces/CodexBAvocetasElMismoJuicioSobreCadaCopia.lean) | A igualdad de datos binarios, cada desplazamiento compartido tiene el mismo veredicto de resistencia incluso si cambia la altura. | 3 |
| [R1242](cruces/CodexBAvocetasElPerfilYLaTablaDecidenLaLista.lean) | Al coincidir perfil y tabla binaria, dos columnas con igual número de pares pertenecen simultáneamente a la lista de sus respectivas alturas. | 2 |
| [R1243](cruces/CodexBAvocetasElConjuntoFinitoDeDesplazamientos.lean) | Las rutas se guardan mediante un subconjunto de un conjunto finito. Al agregar una letra sólo hace falta actualizar ese subconjunto. | 4 |
| [R1244](cruces/CodexBAvocetasLaMarcaFinitaDeCadaPregunta.lean) | Para s fijo, la pertenencia a la lista de preguntas es constante en cada marca finita obtenida leyendo la columna y sus paridades. | 4 |
| [R1245](cruces/CodexBAvocetasLaComparacionEnLaTabla.lean) | La lectura de una casilla con el resto bajo de una copia y su desplazamiento equivale a la desigualdad de resistencia en la fecha pedida. | 2 |
| [R1246](cruces/CodexBAvocetasLaLecturaFinalDeLaLista.lean) | Se comprueba que ningún estado final corresponde a un índice par y que cada copia pasa las comparaciones necesarias. | 2 |
| [R1247](cruces/CodexBAvocetasLaActualizacionDeLosEstados.lean) | El conjunto de copias se actualiza con una letra mediante operaciones finitas, sin buscar un índice del tablero. | 3 |
| [R1248](cruces/CodexBAvocetasLasParidadesDesdeLaUltimaFecha.lean) | A partir de las paridades leídas al revés se obtiene la lista de letras sin almacenar la altura. | 3 |
| [R1249](cruces/CodexBAvocetasLeerLaColumnaYLasParidades.lean) | Para s fijo, una lectura de los bits de la columna y otra de las paridades en orden inverso deciden si su firma se añade a la lista. No se requiere una tabla de pisos anteriores. | 4 |

## Una familia alterna y se retira en todos los pisos

[Ver la explicación](CodexBAvocetasAntecesores.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1250](cruces/CodexBAvocetasUnaColumnaParaDosAlturas.lean) | El índice (64 por cuatro a la n menos trece) dividido por tres da cinco paridades fijas. Las dos alturas consecutivas empiezan con los mismos bits bajos. | 8 |
| [R1251](cruces/CodexBAvocetasLaColaComunDeLaColumna.lean) | Después de cinco pasos vienen sólo impares hasta el corte. Las dos firmas se leen en forma cerrada. | 7 |
| [R1252](cruces/CodexBAvocetasElUnicoIndiceDeLaFamilia.lean) | La letra tres puede repetirse arbitrariamente. Después de las letras uno y cero sólo queda el desplazamiento cero, con índice impar. | 5 |
| [R1253](cruces/CodexBAvocetasLaBajadaAlternaEnCadaPiso.lean) | La firma es siempre nueva. Una altura sí y otra no pasa además la prueba de resistencia, con el mismo índice de la pareja de alturas. | 5 |
| [R1254](cruces/CodexBAvocetasDosAntecesoresDelPisoInferior.lean) | Una pregunta se puede retirar si cada salida alta es alcanzable desde un positivo menor que el tamaño del tablero en a lo sumo m pasos. Los antecesores pueden ser diferentes. | 5 |
| [R1255](cruces/CodexBAvocetasLasExcepcionesQueSeRetiranSiempre.lean) | En toda altura impar desde cinco se ahorra una pregunta que resistía en todas sus copias. Los dos antecesores son dieciséis y veintidós veces cuatro a la n, menos uno. | 3 |

## Dos antecesores y el mismo plazo de llegada a uno

[Ver la explicación](CodexBAvocetasAntecesores.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1256](cruces/CodexBAvocetasLaBajadaEsUnAntecesor.lean) | La condición de que todas las copias resistan es redundante al exigir que falte un antecesor en al menos una salida. | 3 |
| [R1257](cruces/CodexBAvocetasInduccionDesdeLasDosSalidas.lean) | Con las preguntas reducidas, toda columna se reúne o tiene las dos ramas resueltas por la altura anterior. | 2 |
| [R1258](cruces/CodexBAvocetasElMismoPlazoConMenosPreguntas.lean) | La reducción no cambia la cota de llegada a uno. | 2 |
| [R1259](cruces/CodexBAvocetasLaListaDeAntecesores.lean) | Equivalencia en el mismo piso con plazo libre y recuperación de un plazo para la lista anterior. | 4 |

## Un solo antecesor para la rama alta

[Ver la explicación](CodexBAvocetasPico.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1260](cruces/CodexBAvocetasLosDosCocientesDeUnaVisita.lean) | En una visita cualquiera, el cociente binario de entrada y el ternario de salida son idénticos. El resto da una firma ordinaria. | 4 |
| [R1261](cruces/CodexBAvocetasTodosLosPesosDelSufijo.lean) | Una visita de peso v suministra representaciones de todos los residuos ternarios de orden u hasta v. Cada impar que se omite ahorra al menos una fecha. | 3 |
| [R1262](cruces/CodexBAvocetasElPesoDeUnAntecesorInterior.lean) | Una llegada a la salida de una firma nueva en d pasos o menos no aumenta el peso. Si el origen está por debajo de 2^d y se usó una rama positiva, se pierden peso y tiempo. | 2 |
| [R1263](cruces/CodexBAvocetasUnaPruebaParaCadaPeso.lean) | En cada peso basta comparar la parte alta ternaria con el espacio de bits disponible por encima de una copia del resto. | 3 |
| [R1264](cruces/CodexBAvocetasLosCocientesDeLasCuatroRamas.lean) | A peso menor o igual al de la firma, todas las ramas tienen el mismo resto. El cociente se ordena con la rama. | 4 |
| [R1265](cruces/CodexBAvocetasSoloHaceFaltaLaUltimaRama.lean) | Para una firma nueva basta encontrar un antecesor interior de la rama tres. A igual peso se obtiene uno para cada rama positiva menor. | 4 |

## Los precios de los restos ternarios y su máximo

[Ver la explicación](CodexBAvocetasPico.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1266](cruces/CodexBAvocetasLaPrimeraAlturaDeCadaResto.lean) | Para los restos ternarios de una firma se fija la primera altura, con crecimiento de al menos un paso por trito. | 5 |
| [R1267](cruces/CodexBAvocetasElPrecioDeCadaPesoMenor.lean) | El coste de una visita se compara con un solo producto, sin divisiones redondeadas. La altura cero cuesta cero cuando no se exige ningún impar. | 4 |
| [R1268](cruces/CodexBAvocetasElMaximoDeLasAlturasTernarias.lean) | Para decidir la entrada interior de la rama positiva se reúnen los precios en un único máximo entero, común a todas las ramas. | 5 |
| [R1269](cruces/CodexBAvocetasTresComparacionesParaUnaPregunta.lean) | Una salida necesita trabajo sólo si supera o iguala el máximo de los niveles. La frontera exacta incluye la igualdad. | 4 |

## La pregunta que domina y el final de la lista de pesos

[Ver la explicación](CodexBAvocetasPico.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1270](cruces/CodexBAvocetasElMaximoEnLaAlturaDelResto.lean) | Todos los niveles anteriores de un resto ternario se transportan a la altura completa multiplicando por la misma potencia de dos. | 4 |
| [R1271](cruces/CodexBAvocetasElResponsableTambienEsPregunta.lean) | Todo máximo alcanzado en un peso positivo señala una firma que ya figura en la lista reducida, a su propia altura. | 4 |
| [R1272](cruces/CodexBAvocetasUnMaximoSinEmpates.lean) | El peso responsable de la comparación es único. Se recupera de la descomposición del máximo en potencias de dos y tres. | 4 |
| [R1273](cruces/CodexBAvocetasElNumeroDeParesAhorrados.lean) | Al recortar tritos bajos de una firma a su primera altura, la cantidad de pares ahorrados es no creciente y pasa de s a cero. | 5 |
| [R1274](cruces/CodexBAvocetasUnSoloCandidatoPorAhorro.lean) | Entre dos pesos con el mismo ahorro prevalece estrictamente el mayor. Basta mirar antes de una pérdida de ahorro o al llegar al final. | 3 |
| [R1275](cruces/CodexBAvocetasUnFinalCortoParaElMaximo.lean) | A una distancia de dos veces el ahorro el peso anterior ya no puede ser el máximo. La ventana se acota por el número de pares de la firma. | 3 |

## Hasta ocho tercios y sesenta y cinco treintaidosavos

[Ver la explicación](CodexBAvocetasAmpliacion.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1276](cruces/CodexBAvocetasMasAllaDelDobleEnDieciseisRondas.lean) | Las dieciséis rondas también cubren todos los índices unitarios módulo tres hasta la posición 384 cuando E es dos módulo tres. Para el otro resto sirven hasta 260. | 2 |
| [R1277](cruces/CodexBAvocetasLosResiduosUnidadPorEncimaDelCorte.lean) | Traslado de la tabla extendida a todos los enteros no divisibles por tres ni por el módulo inferior. | 3 |
| [R1278](cruces/CodexBAvocetasLosMultiplosDelModuloInferior.lean) | Con la regla alternativa, los múltiplos de E por debajo de tres tableros se recuperan avanzando un paso par. Se añade una fecha al coste unitario. | 3 |
| [R1279](cruces/CodexBAvocetasElPasoDeUnaRamaAltaALaOtra.lean) | Si la pregunta se resuelve o si ambas ramas llegan al ciclo, basta conocer la llegada de una de ellas para obtener la de la otra. | 4 |
| [R1280](cruces/CodexBAvocetasHastaOchoTerciosEnLosPisosPares.lean) | Si D es uno módulo tres, una vuelta por la pareja alta y las posiciones unitarias cubren cada x con 3x menor que 8D. | 2 |
| [R1281](cruces/CodexBAvocetasUnTritoMenosPorVuelta.lean) | Cuando D es dos módulo tres, un múltiplo de tres en la rama dos lleva a otra columna con un factor de tres menos en el índice más uno. | 3 |
| [R1282](cruces/CodexBAvocetasUnaFranjaEnLosPisosImpares.lean) | El consumo de tritos extiende la cobertura de las unidades hasta todos los números del primer tramo adicional. | 2 |
| [R1283](cruces/CodexBAvocetasElIntervaloQueSeRecuperaEnCadaAltura.lean) | La prueba del tablero con plazo libre alcanza 8D/3 en altura par y 65D/32 en impar, con cotas explícitas del reloj. | 3 |
| [R1284](cruces/CodexBAvocetasLaListaCubreUnTramoMayor.lean) | El máximo intervalo recuperado por la propagación ampliada también se obtiene de la lista reducida y de la pareja única con plazo fijo. | 2 |

## Una cota exponencial inferior para los récords

[Ver la explicación](CodexBAvocetasRecords.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1285](cruces/CodexBAvocetasAnadirUnTritoSinCambiarLosAnteriores.lean) | Toda firma admite un paso impar adicional al principio. Aumentan en uno la altura y el peso y se conservan los tritos previos de la salida. | 3 |
| [R1286](cruces/CodexBAvocetasCuantoCuestaBorrarUnPrefijoDePesos.lean) | El mayor de los precios no puede estar en los pesos menores que w cuando el bloque añadido paga todas las divisiones anteriores. | 4 |
| [R1287](cruces/CodexBAvocetasTodoRestoAlcanzaUnRecord.lean) | Cada salida de peso w a altura d se conserva como resto de un récord en altura no mayor que d más dos veces el número de pares. | 3 |
| [R1288](cruces/CodexBAvocetasLasListasQueSeCuentan.lean) | Los récords de peso positivo hasta d son un subconjunto de la lista reducida. Se cuentan firmas distintas y se conserva la cota superior. | 4 |
| [R1289](cruces/CodexBAvocetasLasSalidasSeInyectanEnLosRecords.lean) | El número de récords acumulados domina el de salidas distintas de un peso concreto si se permite el coste de anteponer los impares. | 4 |
| [R1290](cruces/CodexBAvocetasDosLetrasQueSePuedenLeer.lean) | La salida de un impar o de un impar seguido de un par determina la letra aplicada por el residuo módulo tres y permite recobrar la salida de partida. | 5 |
| [R1291](cruces/CodexBAvocetasLasDosImagenesNoSeMezclan.lean) | Un bloque final con un solo impar puede ocupar una o dos fechas. Las dos inyecciones suman sus tamaños en la nueva altura. | 5 |
| [R1292](cruces/CodexBAvocetasUnaCotaExponencialParaLosRecords.lean) | A peso n en altura 2n hay al menos 2^n salidas. Cada una se recupera de un récord de altura a lo sumo 4n. | 5 |

## Cuatro pisos para recuperar una pregunta pendiente

[Ver la explicación](CodexBAvocetasCuatroPisos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1293](cruces/CodexBAvocetasLevantarSoloLoQuePideElMaximo.lean) | Al añadir impares sólo importa el cociente del máximo por el peso ternario. | 4 |
| [R1294](cruces/CodexBAvocetasCuatroPisosParaTodosLosPendientes.lean) | Un récord y un desplazamiento entre cero y cuatro recuperan la pregunta. | 3 |
| [R1295](cruces/CodexBAvocetasLasSalidasDeMaximoLimitado.lean) | Cuenta las salidas de un peso con un límite para el cociente. | 2 |

## Rotar palabras de paridad y contar las que no pierden

[Ver la explicación](CodexBAvocetasFirmes.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1296](cruces/CodexBAvocetasSepararDosPalabrasDeParidades.lean) | Los dos índices reducidos de tramos consecutivos determinan el índice inicial. | 3 |
| [R1297](cruces/CodexBAvocetasUnirDosPalabrasDeParidades.lean) | Toda pareja de índices de dos tramos admite un único índice conjunto y se suman los pesos. | 6 |
| [R1298](cruces/CodexBAvocetasLasDosContribucionesAUnPeso.lean) | Un bit alto genera una continuación de cada paridad, cualquiera que sea el prefijo. | 3 |
| [R1299](cruces/CodexBAvocetasCuantasPalabrasTienenCadaPeso.lean) | En todo el tablero las multiplicidades de los pesos son los coeficientes binomiales. | 3 |
| [R1300](cruces/CodexBAvocetasElMenorCocienteDeUnRecorrido.lean) | Un corte minimiza simultáneamente el cociente ternario y binario contra todos los prefijos. | 4 |
| [R1301](cruces/CodexBAvocetasEmpezarDespuesDelMinimo.lean) | Rotación de un recorrido sin pérdida total para que ningún prefijo pierda. | 3 |
| [R1302](cruces/CodexBAvocetasCuantasPalabrasNuncaPierden.lean) | Al menos una fracción inversa en la longitud se mantiene sobre la diagonal multiplicativa. | 3 |
| [R1303](cruces/CodexBAvocetasLaVentanaDeUnaPalabraFirme.lean) | La diagonal basta para encerrar una copia junto al centro de su salida. | 4 |

## El coste de acortar una palabra de máximo excesivo

[Ver la explicación](CodexBAvocetasCoste.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1304](cruces/CodexBAvocetasElPesoElegidoAlFinal.lean) | Cualquier peso del sufijo se realiza cortando la propia trayectoria. | 3 |
| [R1305](cruces/CodexBAvocetasLaParteDelErrorQueQueda.lean) | La constante afín del sufijo entra multiplicada por una potencia de dos en la del recorrido completo. | 3 |
| [R1306](cruces/CodexBAvocetasUnMaximoExcesivoAhorraAltura.lean) | Un nivel alto obliga a acortar el sufijo y acota el error que hay que guardar. | 2 |
| [R1307](cruces/CodexBAvocetasVolverALaPalabraLarga.lean) | La palabra acortada, los dos tamaños y una distancia determinan toda la entrada. | 2 |
| [R1308](cruces/CodexBAvocetasLaCajaDeLasPalabrasRecortadas.lean) | Para cada corte y ahorro se usa una palabra más corta del mismo peso y un entero acotado. | 2 |
| [R1309](cruces/CodexBAvocetasTodasLasPerdidasDelMaximo.lean) | Toda palabra firme está en la parte buena o en una de las cajas de ahorro grande. | 3 |
| [R1310](cruces/CodexBAvocetasElPrecioDeQuitarUnaFecha.lean) | El cociente de dos coeficientes consecutivos da una caída uniforme incluso al guardar un bit. | 3 |
| [R1311](cruces/CodexBAvocetasElAhorroPagaLaDistancia.lean) | El coste de recuperar la palabra larga deja una ganancia de al menos cuatro tercios por fecha. | 2 |
| [R1312](cruces/CodexBAvocetasLaSumaDeTodasLasCajas.lean) | Se suman todos los posibles cortes sin imponer disjunción entre sus códigos. | 2 |
| [R1313](cruces/CodexBAvocetasElBinomialSeRecuperaConRecords.lean) | Desigualdad inferior con parámetros libres y coste polinomial. | 1 |

## Un mismo coeficiente binomial para las tres listas

[Ver la explicación](CodexBAvocetasBinomial.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1314](cruces/CodexBAvocetasMargenLogaritmicoParaLosRecords.lean) | Una elección explícita del margen con potencias de dos acotadas por un polinomio. | 3 |
| [R1315](cruces/CodexBAvocetasElPrimerPesoQueCompensaLaAltura.lean) | El peso crítico crece de cero en uno y se mantiene entre dos rectas racionales. | 7 |
| [R1316](cruces/CodexBAvocetasElCambioDeUnPisoAlSiguiente.lean) | El coeficiente del peso crítico crece a lo sumo por un factor tres. | 5 |
| [R1317](cruces/CodexBAvocetasSinMargenDeAltura.lean) | Una pérdida polinómica basta para contar récords a la misma altura que el binomial. | 4 |
| [R1318](cruces/CodexBAvocetasLosDosPesosAnteriores.lean) | Una pregunta original puede quedar hasta dos pesos por debajo del peso crítico. | 4 |
| [R1319](cruces/CodexBAvocetasLaColaDeLosPesosAltos.lean) | Al pasar el umbral, la suma de los binomiales se acota por tres veces el primero. | 5 |
| [R1320](cruces/CodexBAvocetasNueveVecesElCoeficiente.lean) | En un solo piso las preguntas originales se acotan por la cola y sus dos pesos anteriores. | 2 |
| [R1321](cruces/CodexBAvocetasSumaDeLosCoeficientesCriticos.lean) | Tras los primeros pisos la subida mínima permite contar hacia atrás por una progresión geométrica. | 3 |
| [R1322](cruces/CodexBAvocetasDosCotasAlrededorDelMismoBinomial.lean) | Las preguntas, las pendientes y los récords tienen la misma escala exponencial. | 3 |

## La tasa exacta del número de firmas

[Ver la explicación](CodexBAvocetasEntropia.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1323](cruces/CodexBAvocetasElTerminoMayorDelBinomio.lean) | Elegir como proporción el peso deseado coloca el máximo exactamente en ese peso. | 4 |
| [R1324](cruces/CodexBAvocetasElBinomioConSuPropioPeso.lean) | Se acota el coeficiente sin factoriales mediante el término máximo de una potencia. | 3 |
| [R1325](cruces/CodexBAvocetasLaProporcionDelPesoCritico.lean) | Los dos exponentes que encierran una potencia fijan la proporción límite. | 4 |
| [R1326](cruces/CodexBAvocetasEntropiaEnElPesoCritico.lean) | La entropía de las proporciones finitas tiende a la del cociente de logaritmos. | 3 |
| [R1327](cruces/CodexBAvocetasElLogaritmoDelCoeficiente.lean) | El error de la entropía para el logaritmo del binomial es menor o igual que el logaritmo de la longitud más uno. | 5 |
| [R1328](cruces/CodexBAvocetasLosFactoresQueNoCambianLaTasa.lean) | Al dividir los logaritmos por la altura se anulan los costes polinómicos demostrados. | 4 |
| [R1329](cruces/CodexBAvocetasLaTasaDelBinomialCritico.lean) | El límite de los logaritmos normalizados del coeficiente es la entropía del peso crítico relativo. | 2 |
| [R1330](cruces/CodexBAvocetasElPasoDeLasCotasALaTasa.lean) | Cualquier contador entre récords y preguntas tiene el mismo exponente en base dos. | 3 |
| [R1331](cruces/CodexBAvocetasLaTasaExactaDeLasTresListas.lean) | El número de récords, el de preguntas reducidas y el original tienen el mismo exponente explícito. | 3 |

## El árbol de los récords y el menor origen de una llegada

[Ver la explicación](CodexBAvocetasArbolDeRecords.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1332](cruces/CodexBAvocetasGanarPorLaPendiente.lean) | Un récord compara su multiplicador con el de cada visita al mismo destino hasta su fecha. | 3 |
| [R1333](cruces/CodexBAvocetasElMismoRecordEnTodasLasCopias.lean) | La comparación de multiplicadores equivale al récord y es independiente del cociente alto. | 5 |
| [R1334](cruces/CodexBAvocetasTodoPrefijoDeUnRecord.lean) | Cambiar el tramo inicial por una llegada mejor también mejoraría la palabra completa. | 3 |
| [R1335](cruces/CodexBAvocetasLaCopiaMenorDelRecord.lean) | Los mínimos para fecha, peso y destino comunes se recuperan con los bits bajos. | 4 |
| [R1336](cruces/CodexBAvocetasElArbolDeLosIndicesElegidos.lean) | La copia menor de un récord tiene como antecesores las copias menores de los récords de sus prefijos. | 5 |
| [R1337](cruces/CodexBAvocetasLaVentajaDeUnPesoMenor.lean) | Un rival con menos impares debe partir más arriba en toda copia trasladada de un récord. | 3 |
| [R1338](cruces/CodexBAvocetasLasCopiasAltasSonLasMenores.lean) | Toda trasladada positiva de la copia elegida es ya la menor preimagen dentro del plazo. | 4 |
| [R1339](cruces/CodexBAvocetasElErrorDeUnaEntradaSinSocioMenor.lean) | Una trayectoria que no baja hasta el corte tiene poco error afín si la fecha no supera el origen. | 3 |
| [R1340](cruces/CodexBAvocetasElSaltoEnteroEntreDosPendientes.lean) | Una diferencia entera en los multiplicadores supera el error si el cociente alto cubre el peso. | 3 |
| [R1341](cruces/CodexBAvocetasElUmbralDeLasCopiasAltas.lean) | Para b positivo al menos igual al peso, se decide de una vez la minimalidad de toda la progresión. | 4 |

## Las filas consecutivas de los récords bastan

[Ver la explicación](CodexBAvocetasFilasDeRecords.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1342](cruces/CodexBAvocetasLaFranjaQueCorrespondeACadaAltura.lean) | Cada natural mayor que uno tiene una posición inequívoca entre dos múltiplos consecutivos de potencias de dos. | 5 |
| [R1343](cruces/CodexBAvocetasLaFilaDeUnRecord.lean) | Las reuniones entre salidas sucesivas de un récord corresponden a las de cualquier copia de entrada. | 5 |
| [R1344](cruces/CodexBAvocetasCuandoElRecordBastaParaElIntervalo.lean) | Una sola fila por récord recupera precisamente la siguiente franja bajo la hipótesis de la anterior. | 2 |
| [R1345](cruces/CodexBAvocetasCollatzSoloConLasFilasDeLosRecords.lean) | A plazo libre bastan los récords y parejas consecutivas de una franja de ancho lineal. | 4 |

## Una cota de 79 para la suma de recíprocos

[Ver la explicación](CodexBAvocetasReciprocos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1346](cruces/CodexBAvocetasDosSumandosParaLaImagen.lean) | El número de destinos de un piso se controla por las salidas de poco peso y las entradas de peso alto. | 2 |
| [R1347](cruces/CodexBAvocetasLasDosRazonesDeLaImagen.lean) | Cotas geométricas uniformes en cada altura a partir del umbral de tres quintos. | 3 |
| [R1348](cruces/CodexBAvocetasCuantasSalidasPuedeTenerUnPiso.lean) | Se suman las estimaciones de ambos lados del corte con una constante para cada una. | 3 |
| [R1349](cruces/CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion.lean) | La cuenta de imágenes limita las fechas en que una órbita inyectiva cae por debajo de una potencia de dos. | 3 |
| [R1350](cruces/CodexBAvocetasRestarLaFronteraDelAnillo.lean) | Se descuenta a cada recíproco la contribución de la frontera para evitar contar dos veces una visita. | 2 |
| [R1351](cruces/CodexBAvocetasSetentaYNueveParaLosReciprocos.lean) | Toda órbita positiva sin repetición tiene suma de recíprocos a lo sumo setenta y nueve. | 3 |

## Una fuga dejaría infinitas ramas que acaban en ceros

[Ver la explicación](CodexBAvocetasRamasDeCeros.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1352](cruces/CodexBAvocetasLaCoordenadaDeCadaVisita.lean) | El valor de Perdices tras quitar el multiplicador es creciente y se compone al cortar el recorrido. | 6 |
| [R1353](cruces/CodexBAvocetasElProductoNormalizadoDePerdices.lean) | El producto de correcciones de la parte lineal se acota con la suma de recíprocos de la órbita. | 4 |
| [R1354](cruces/CodexBAvocetasLaCoordenadaLimiteDeUnaFuga.lean) | La coordenada límite existe en toda órbita inyectiva positiva y queda entre el origen y un múltiplo universal. | 4 |
| [R1355](cruces/CodexBAvocetasCompararDosCoordenadasPorUnaLlegada.lean) | En dos órbitas con cola común basta comparar los multiplicadores hasta una coincidencia. | 3 |
| [R1356](cruces/CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias.lean) | Se ordenan los posibles encuentros por cuál de los dos relojes es menor. | 5 |
| [R1357](cruces/CodexBAvocetasElMenorPuntoDisponible.lean) | En una órbita sin repetición, los candidatos a mejorar la coordenada forman un conjunto finito. | 3 |
| [R1358](cruces/CodexBAvocetasElIndiceQueNuncaSeDescarta.lean) | El origen seleccionado por la coordenada mínima permanece en el árbol a toda altura. | 3 |
| [R1359](cruces/CodexBAvocetasUnaRepeticionDescartaLaRama.lean) | Una repetición positiva permite volver al mismo punto con un multiplicador estrictamente menor. | 4 |
| [R1360](cruces/CodexBAvocetasRamasDeCerosYOrbitasInyectivas.lean) | Una clase positiva se escapa si y sólo si el árbol tiene en ella una rama que acaba en ceros. | 4 |
| [R1361](cruces/CodexBAvocetasElDesfaseDeUnaLlegada.lean) | En una órbita inyectiva la diferencia entre los relojes queda determinada por los orígenes. | 4 |
| [R1362](cruces/CodexBAvocetasUnaFugaDariaInfinitasRamas.lean) | Una sola órbita inyectiva deja índices permanentes arbitrariamente grandes en su misma clase. | 3 |

## El menor índice detecta la fuga

[Ver la explicación](CodexBAvocetasPrimerIndice.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1363](cruces/CodexBAvocetasLosDosPredecesoresDeUnaVisita.lean) | Se calcula el menor origen sin enumerar las copias de cada firma. | 4 |
| [R1364](cruces/CodexBAvocetasUnaPruebaRecursivaPorIndice.lean) | Comparar una sola visita con su menor preimagen decide el índice elegido. | 3 |
| [R1365](cruces/CodexBAvocetasElExtremoSiemprePerteneceAlArbol.lean) | La columna de todos unos es la única de peso máximo y está elegida a toda altura. | 5 |
| [R1366](cruces/CodexBAvocetasElPrimerIndiceElegido.lean) | El mínimo de cada nivel se computa con una recursión finita y nunca decrece. | 6 |
| [R1367](cruces/CodexBAvocetasGenerarSoloLosHijosDelPisoAnterior.lean) | Cada nuevo nivel es exactamente el filtro de los dos levantamientos de cada índice retenido. | 2 |
| [R1368](cruces/CodexBAvocetasCuantoTiempoEsperaElPrimerIndice.lean) | Si las órbitas se repiten, el mínimo supera cada entero en una fecha finita. | 4 |
| [R1369](cruces/CodexBAvocetasLaMesetaQueDariaUnaFuga.lean) | La fuga equivale al bloqueo definitivo del primer índice, que en ese caso es permanente y tiene órbita inyectiva. | 4 |

## Una pregunta de ramas bajas por récord con la cota de Rhin

[Ver la explicación](CodexBAvocetasRhin.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1370](cruces/CodexBAvocetasLaDistanciaEntreDosPotencias.lean) | Una hipótesis entera de separación se comprueba sin hipótesis externas hasta la altura 127. | 3 |
| [R1371](cruces/CodexBAvocetasLaHipotesisDeRhinParaElCorte.lean) | Se explicita como hipótesis la especialización homogénea usada desde altura 128. | 2 |
| [R1372](cruces/CodexBAvocetasDelLogaritmoALaBrecha.lean) | La desigualdad de Rhin sólo se necesita a partir de 128 para la separación entera. | 4 |
| [R1373](cruces/CodexBAvocetasElPesoAbsorbidoPorLaDiferencia.lean) | Al cambiar de peso se gana en el coeficiente alto al menos el peso completo. | 1 |
| [R1374](cruces/CodexBAvocetasUnaSolaCopiaAltaBasta.lean) | Con la separación entera, vencer en cualquier copia positiva ya obliga a ser el índice elegido. | 3 |
| [R1375](cruces/CodexBAvocetasUnaPreguntaPorRecord.lean) | Al usar las ramas cero y uno, una sola pregunta por récord cubre la franja binaria bajo la brecha. | 3 |
| [R1376](cruces/CodexBAvocetasElPrimerHuecoTieneQueSerUnRecord.lean) | Un primer natural sin llegada al uno forzaría la pregunta de ramas bajas de su propio récord. | 2 |
| [R1377](cruces/CodexBAvocetasLasDosRamasBajasDeCadaRecord.lean) | Equivalencia hasta dos elevado a 128 sin hipótesis externas y equivalencia global suponiendo la cota de Rhin. | 4 |

## Cómo calcular los mínimos con una franja de anchura lineal

[Ver la explicación](CodexBAvocetasFranja.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1378](cruces/CodexBAvocetasUnTercioPorCadaPasoImpar.lean) | Si los prefijos anteriores son firmes, el sumando afín normalizado cuesta a lo sumo un tercio por impar. | 3 |
| [R1379](cruces/CodexBAvocetasLosRivalesQuePuedenGanar.lean) | Todo rival con multiplicador al menos igual parte como mucho un tercio del peso por encima del origen. | 3 |
| [R1380](cruces/CodexBAvocetasUnConcursoEnUnIntervaloFinito.lean) | La comparación contra los orígenes de cero a B también se hereda al cortar un prefijo. | 3 |
| [R1381](cruces/CodexBAvocetasUnaFranjaDeUnTercioDelPeso.lean) | La comparación en el intervalo con ese margen decide la elección sin recurrir a copias altas. | 3 |
| [R1382](cruces/CodexBAvocetasLeerElMinimoPorDebajoDeUnTecho.lean) | El piso hasta M se decide mirando las trayectorias de los primeros M más la franja. | 3 |
| [R1383](cruces/CodexBAvocetasLaPuntuacionDeCadaLlegada.lean) | Comparar los multiplicadores por enteros permite escoger una sola llegada por destino. | 3 |
| [R1384](cruces/CodexBAvocetasElMejorDeUnDestinoHastaHoy.lean) | Existe un máximo de las puntuaciones con desempate por el origen menor. | 2 |
| [R1385](cruces/CodexBAvocetasUnicamenteLasLlegadasVivas.lean) | Para decidir si un origen sigue en concurso basta comparar las llegadas de quienes aún estaban en él la víspera. | 2 |
| [R1386](cruces/CodexBAvocetasUnaComparacionDePesosEnteros.lean) | Sólo se necesita el umbral entero para la diferencia de fechas, y el origen para desempatar en la misma fecha. | 2 |

## El mínimo del árbol frente al borde aritmético

[Ver la explicación](CodexBAvocetasBordeAritmetico.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1387](cruces/CodexBAvocetasElCocienteDeUnaDiferencia.lean) | Una cota finita para el cociente entre una potencia de tres y la diferencia hasta la potencia de dos. | 4 |
| [R1388](cruces/CodexBAvocetasLaVentajaDeUnRivalMasRapido.lean) | La misma cota sirve para cualquier par de multiplicadores con fechas ordenadas. | 1 |
| [R1389](cruces/CodexBAvocetasElCosteDePerderSinUnSocioMenor.lean) | Un rival que gana por pendiente sin reducir el origen obliga a un límite proporcional al peso. | 3 |
| [R1390](cruces/CodexBAvocetasLaZonaDondeVencerExigeSerElegida.lean) | Por encima de un umbral calculable, la ausencia de socio menor obliga a pertenecer al árbol. | 3 |
| [R1391](cruces/CodexBAvocetasLaMenorRazonEnteraParaCadaPiso.lean) | El mejor factor entero común se actualiza con una sola división por fecha. | 4 |
| [R1392](cruces/CodexBAvocetasUnIntervaloDeReunionesConUnMenor.lean) | El primer índice y las razones de las potencias acotan un intervalo completo de reuniones en plazo. | 4 |
| [R1393](cruces/CodexBAvocetasLosVecinosDeLaFranjaDelMinimo.lean) | El escalón entre bordes aritméticos se decide por reuniones de vecinos en el árbol de récords. | 3 |
| [R1394](cruces/CodexBAvocetasUnaListaEntreBordesAritmeticos.lean) | La reunión de los vecinos seleccionados es equivalente a Collatz sin ninguna premisa externa. | 3 |
| [R1395](cruces/CodexBAvocetasCuandoElPrimerIndiceSuperaElBorde.lean) | Una sola desigualdad entre dos sucesiones bastaría para que las preguntas fueran finitas. | 3 |
| [R1396](cruces/CodexBAvocetasLaCotaPolinomicaDeLaRazon.lean) | El menor factor entero no supera la potencia catorce de la altura positiva bajo la cota publicada de Rhin. | 4 |
| [R1397](cruces/CodexBAvocetasUnaBusquedaPolinomicaEnLaAltura.lean) | Bajo la cota de Rhin cada pregunta hasta la altura d menos uno se decide dentro de la primera franja polinómica. | 4 |

## Una base formal y un período para todos los orígenes por encima del margen

[Ver la explicación](CodexBAvocetasPeriodoDelSocio.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1398](cruces/CodexBAvocetasUnaPruebaDeDescensoAntesDelCorte.lean) | Una verificación de descensos individuales basta para resolver la base de las franjas. | 2 |
| [R1399](cruces/CodexBAvocetasLaBaseHastaElPisoOchentaYUno.lean) | El núcleo verifica la llegada de los primeros 2349 positivos y basta comparar los dos bordes desde 81. | 4 |
| [R1400](cruces/CodexBAvocetasElSufijoQuePagaElSumando.lean) | En cualquier trayectoria un sufijo de multiplicador al menos uno acota el valor de la salida. | 3 |
| [R1401](cruces/CodexBAvocetasTodoSufijoDeUnSocioMenorPierde.lean) | La comparación es estricta en el sufijo de un socio menor que llega a tiempo. | 2 |
| [R1402](cruces/CodexBAvocetasElCocientePorEncimaDeLaPotenciaDeDos.lean) | La distancia a la primera potencia de tres por encima del corte controla a todo rival más lento. | 4 |
| [R1403](cruces/CodexBAvocetasDondeUnIndiceElegidoNoPuedePerder.lean) | La cota superior elimina la necesidad de suponer una copia alta al excluir socios menores. | 2 |
| [R1404](cruces/CodexBAvocetasElFactorMinimoPorLaDerecha.lean) | Un segundo cociente entero es la menor constante común para los multiplicadores inferiores. | 4 |
| [R1405](cruces/CodexBAvocetasLasExcepcionesDeUnPeriodoExacto.lean) | A partir del mayor de los dos bordes la ausencia de socio menor es exactamente periódica. | 4 |
| [R1406](cruces/CodexBAvocetasElOtroLadoDeLaCotaDeRhin.lean) | La misma premisa logarítmica de Rhin acota la distancia por exceso. | 3 |
| [R1407](cruces/CodexBAvocetasUnMargenPolinomicoParaElPeriodo.lean) | Bajo Rhin las excepciones al período de longitud dos a la altura sólo pueden encontrarse en una franja polinómica. | 5 |
| [R1408](cruces/CodexBAvocetasLaUnicaExcepcionEnElPeriodo.lean) | Para eliminar todo el margen por encima del uno basta revisar el tramo corto y encadenar comparaciones de bordes. | 4 |
| [R1409](cruces/CodexBAvocetasElUnoYLaPrimeraCopia.lean) | La repetición exacta por encima de uno equivale a cotejar una sola pareja por cada origen corto. | 5 |

## Cuatro enteros para leer los dos bordes

[Ver la explicación](CodexBAvocetasDosFracciones.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1410](cruces/CodexBAvocetasDosFraccionesConsecutivas.lean) | Dos fracciones de determinante uno entre las que cae el logaritmo se actualizan con una sola comparación entera. | 3 |
| [R1411](cruces/CodexBAvocetasElIntervaloAntesDeLaMediante.lean) | Antes de sumar denominadores, las parejas de exponentes se sitúan por fuera del intervalo. | 3 |
| [R1412](cruces/CodexBAvocetasRestarLosDosExtremos.lean) | Cada exponente admisible es una diferencia entera de múltiplos de los dos extremos. | 2 |
| [R1413](cruces/CodexBAvocetasLaSeparacionSeHeredaPorResta.lean) | La cota de cualquiera de los dos extremos vale hasta el siguiente cambio. | 3 |
| [R1414](cruces/CodexBAvocetasLosDosBordesEnUnaSolaLectura.lean) | En todo el intervalo ambas razones enteras se leen en los dos extremos, sin recorrer las alturas intermedias. | 4 |
| [R1415](cruces/CodexBAvocetasUnCertificadoCortoParaCadaAltura.lean) | Cada altura positiva tiene un certificado por cuatro enteros que da los dos factores simultáneamente. | 3 |

## La única excepción y su comprobación por intervalos

[Ver la explicación](CodexBAvocetasPeriodosComprobados.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1416](cruces/CodexBAvocetasNingunaOtraExcepcionEnOchentaYUno.lean) | En el plazo 81 se obtiene la equivalencia para todos los enteros mayores que uno, sin excepciones pendientes. | 3 |
| [R1417](cruces/CodexBAvocetasPeriodosSinExcepcionPorEncimaDeUno.lean) | Basta que cada margen entre en el mínimo anterior para propagar la periodicidad a cualquier tramo seguido desde 81. | 3 |

## Qué excepciones se repiten en todas las copias

[Ver la explicación](CodexBAvocetasExcepcionesPermanentes.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1418](cruces/CodexBAvocetasUnaColumnaDesdeSuPrimeraPerdida.lean) | Si se pierde en un piso, desde el doble ninguna copia alta conserva el destino sin socio menor. | 3 |
| [R1419](cruces/CodexBAvocetasLaRespuestaFinalDeTodasLasCopias.lean) | Para cada columna fija las copias positivas estabilizan simultáneamente la respuesta a los plazos crecientes. | 3 |
| [R1420](cruces/CodexBAvocetasElMinimoEnteroDeLasLlegadas.lean) | El mínimo ordinario de la región de llegadas simultáneas o anteriores siempre gana por origen en todos los plazos. | 7 |
| [R1421](cruces/CodexBAvocetasCuandoUnaLlegadaSeAdelanta.lean) | La región de la visita siguiente se obtiene exigiendo que el otro reloj sea estrictamente menor. | 4 |
| [R1422](cruces/CodexBAvocetasUnOrigenPermanentePorCuencaCiclica.lean) | En una clase con repetición el mínimo ordinario es el único origen que gana en todos los plazos. | 5 |
| [R1423](cruces/CodexBAvocetasElSiguienteDeUnaClase.lean) | En cada clase sin repetición el siguiente origen que gana para siempre cuesta a lo sumo un paso impar. | 6 |
| [R1424](cruces/CodexBAvocetasUnaFugaTocariaCadaIntervalo.lean) | Por encima de un origen sin repetición, cada intervalo de M a tres medios de M contiene un ganador permanente de esa misma clase. | 2 |
| [R1425](cruces/CodexBAvocetasLaExcepcionQueNoSeVa.lean) | Una columna que sigue ganando en la base y perdiendo en sus copias positivas tiene una caracterización exacta. | 3 |
| [R1426](cruces/CodexBAvocetasUnaSolaColumnaPorCadaCiclo.lean) | Exactamente una columna de cada clase con repetición conserva para siempre la excepción. | 3 |

## Una franja encierra la base y permite detectar los ciclos

[Ver la explicación](CodexBAvocetasRecintoFinito.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1427](cruces/CodexBAvocetasUnIntervaloDeTresMediosSinGanadores.lean) | El test conjunto de la franja superior y la periodicidad inferior es equivalente a Collatz. | 4 |
| [R1428](cruces/CodexBAvocetasElRecintoDeUnaFranja.lean) | Para encerrar todas las visitas basta conservar la base y los prefijos que parten de la franja. | 4 |
| [R1429](cruces/CodexBAvocetasLaUltimaFechaNoAnadeVertices.lean) | Si todo origen alto tiene socio menor en plazo, la última fecha ya pertenece al recinto finito. | 3 |
| [R1430](cruces/CodexBAvocetasElPlazoDelRecintoFinito.lean) | En una órbita encerrada toda visita aparece antes del tamaño del recinto y toda cola repite dentro de ese mismo plazo. | 4 |
| [R1431](cruces/CodexBAvocetasEnDosPlazosSeReconoceLaClase.lean) | Si dos orígenes del recinto son idénticos, el primero puede llegar antes del plazo N al mismo sitio que el segundo entre N y dos N. | 2 |
| [R1432](cruces/CodexBAvocetasLaPruebaFinitaDeLaExcepcion.lean) | El doble del tamaño del recinto identifica las columnas que seguirán siendo excepciones para siempre. | 4 |
| [R1433](cruces/CodexBAvocetasLaCopiaQueDecideTodoElIntervalo.lean) | La repetición a una fecha explícita decide la llegada al uno en la base y la franja. | 2 |
| [R1434](cruces/CodexBAvocetasLaFechaExplicitaDelSegundoTest.lean) | La franja y el test de copias con su segundo plazo calculado son una condición finita por escala equivalente a Collatz. | 3 |

## El máximo tiempo de primera repetición basta para las copias

[Ver la explicación](CodexBAvocetasUnaVuelta.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1435](cruces/CodexBAvocetasLasCopiasPierdenEnLaPrimeraVuelta.lean) | La vuelta misma construye un socio menor para cada copia alta y para todos los plazos posteriores. | 2 |
| [R1436](cruces/CodexBAvocetasDespuesDeLaRepeticionSeVuelveAlPlazo.lean) | Con una vuelta previa al plazo N toda visita se alcanza antes de N y desde ella se puede regresar al valor de fecha N. | 4 |
| [R1437](cruces/CodexBAvocetasElPasoAnteriorALaVuelta.lean) | Si ambas trayectorias se repiten hasta N y se tocan, una llega a cada destino de la otra desde N menos uno en como máximo N menos uno pasos. | 3 |
| [R1438](cruces/CodexBAvocetasLaBaseYLasCopiasEnUnaSolaVuelta.lean) | El último corte antes de la vuelta común ya clasifica todas las bases. En la vuelta se estabilizan también todas las copias. | 5 |
| [R1439](cruces/CodexBAvocetasElTestDeUnaVueltaComun.lean) | Un plazo común de repetición para los primeros L reduce la llegada al uno a las bases que ganan en el paso anterior. | 3 |
| [R1440](cruces/CodexBAvocetasBastaConLosPendientesDeLaBase.lean) | Al cubrir la franja basta decidir las bases que aún ganan. Un plazo de repetición sólo para ellas permite probar el intervalo con una copia. | 3 |
| [R1441](cruces/CodexBAvocetasElCardinalYaBasta.lean) | En un recinto cerrado basta el cardinal para las copias y el paso anterior para las bases. | 5 |

## Cuándo el mapa ya contiene todas las primeras visitas

[Ver la explicación](CodexBAvocetasPrimerasVisitas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1442](cruces/CodexBAvocetasQuienEstrenaUnVertice.lean) | Dentro de un intervalo gana la primera fecha de llegada y, en empate, el origen menor. El ganador conserva todos los prefijos. | 6 |
| [R1443](cruces/CodexBAvocetasElMapaAntesDelCorte.lean) | El conjunto acumulado hasta el paso anterior coincide con el recinto y se puede describir por las fechas de visita. | 4 |
| [R1444](cruces/CodexBAvocetasUnOrigenPorCadaVerticeNuevo.lean) | Cada valor añadido por un corte tiene un único primer origen. Los anteriores lo alcanzan sólo después del plazo. | 3 |
| [R1445](cruces/CodexBAvocetasLosEstrenosCuentanElCrecimiento.lean) | La diferencia de los mapas consecutivos es exactamente la imagen sin repeticiones de los orígenes que estrenan. | 4 |
| [R1446](cruces/CodexBAvocetasCerrarSinPedirSocioMenor.lean) | La desaparición de los estrenos en una sola fecha equivale a que el mapa ya contenga todas las visitas futuras. | 5 |
| [R1447](cruces/CodexBAvocetasLasDosPruebasConCualquierCierre.lean) | Un mapa completo a cualquier fecha permite decidir el intervalo y sustituir la franja por la ausencia de estrenos. | 4 |

## La pendiente eventual cuenta las clases de fuga

[Ver la explicación](CodexBAvocetasPendienteDelMapa.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1448](cruces/CodexBAvocetasElUltimoFondoEnElIntervalo.lean) | Un origen estrena para siempre exactamente si es de fondo y el siguiente de su clase rebasa el intervalo. | 3 |
| [R1449](cruces/CodexBAvocetasUnoPorClaseDeFuga.lean) | Cada clase sin repetición presente en el intervalo aporta exactamente un origen que estrena en todos los cortes. | 2 |
| [R1450](cruces/CodexBAvocetasLaListaFinalDeLosEstrenos.lean) | Al fijar el intervalo, los orígenes que estrenan se estabilizan simultáneamente en una lista con un representante por clase de fuga. | 5 |
| [R1451](cruces/CodexBAvocetasLaPendienteEnteraDeCadaMapa.lean) | Desde algún corte el cardinal del mapa es una función afín de la fecha. La pendiente cuenta las clases de fuga presentes. | 4 |
| [R1452](cruces/CodexBAvocetasUnSoloEnsayoPorDebajoDeUnaRecta.lean) | Un crecimiento menor que j en cualquier ventana de j pasos certifica la ausencia de fuga. La primera fecha sin estrenos queda dentro de la ventana o antes. | 3 |
| [R1453](cruces/CodexBAvocetasElRelevoDentroDeCadaClase.lean) | Al añadir un origen, un representante perpetuo se retira exactamente si el nuevo es su sucesor. El recién llegado ocupa entonces su lugar. | 5 |
| [R1454](cruces/CodexBAvocetasElCambioExactoDeLaLista.lean) | Cuando se amplía el intervalo en una unidad la lista se queda igual, cambia un representante por otro o incorpora una nueva clase. | 3 |
| [R1455](cruces/CodexBAvocetasDondeAumentaLaPendiente.lean) | La pendiente crece en una unidad precisamente al entrar el mínimo de una clase de fuga. | 4 |
| [R1456](cruces/CodexBAvocetasLaDiferenciaEntreDosIntervalos.lean) | La diferencia de cardinales de dos mapas vecinos se estabiliza o aumenta en uno cada paso. El segundo caso equivale a añadir una clase de fuga. | 3 |

## Las salidas que bastan para comprobar un cierre

[Ver la explicación](CodexBAvocetasSalidasDelIntervalo.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1457](cruces/CodexBAvocetasElPrimerOrigenAlCorte.lean) | El menor origen que llega no más tarde en un corte es no creciente en la fecha y termina en el mínimo de todas las llegadas. | 7 |
| [R1458](cruces/CodexBAvocetasCadaOrigenCubreUnIntervaloDeExtremos.lean) | A fecha positiva cada origen estrena para un intervalo de extremos L. Su tope es el menor origen que se adelanta. | 5 |
| [R1459](cruces/CodexBAvocetasLaUnionExactaDeLosIntervalos.lean) | Los extremos que no cierran a fecha d más uno forman la unión de los intervalos de los ganadores de esa fecha. | 3 |
| [R1460](cruces/CodexBAvocetasBastaElPrimerPasoQueSale.lean) | Un mapa cierra en el corte siguiente si y sólo si el menor origen al corte para cada imagen inmediata ya está en el intervalo. | 4 |
| [R1461](cruces/CodexBAvocetasElTestExactoDeLasSalidas.lean) | Para excluir fugas desde el intervalo basta y hace falta una reunión adelantada con la base desde cada salida inmediata. | 4 |
| [R1462](cruces/CodexBAvocetasLosGanadoresDeLaSalida.lean) | Cada ganador que se encuentra en una salida inmediata obliga a un origen activo en el paso siguiente. | 5 |
| [R1463](cruces/CodexBAvocetasElSucesorDeRestoDos.lean) | Para una base de fondo que se fuga, el sucesor es el paso de T exactamente cuando tiene resto dos módulo tres. | 3 |
| [R1464](cruces/CodexBAvocetasElTopeDeRestoDos.lean) | Si el menor origen que se adelanta tiene resto dos y la base gana, el tope es exactamente la imagen inmediata. | 3 |

## Un techo explícito para el mayor intervalo cerrado

[Ver la explicación](CodexBAvocetasMayorCierre.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1465](cruces/CodexBAvocetasLasPrimerasImagenesMaximas.lean) | Una racha de impares tiene el mayor destino posible. Se calcula la salida exacta y se descartan todos los socios menores durante la racha. | 4 |
| [R1466](cruces/CodexBAvocetasUnaDivisionDespuesDeLaRacha.lean) | Tras dos o más impares iniciales, todavía se gana al paso siguiente, sea par o impar. | 3 |
| [R1467](cruces/CodexBAvocetasLaColumnaQueImpideCerrar.lean) | En toda fecha d de cuatro en adelante, cualquier L desde dos elevado a d menos uno tiene un origen activo explícito. | 4 |
| [R1468](cruces/CodexBAvocetasElMayorExtremoQueCierra.lean) | Para cada fecha hay un mayor extremo cerrado. Basta buscar entre cero y dos elevado al máximo de cuatro y la fecha. | 7 |
| [R1469](cruces/CodexBAvocetasLaFugaYElMayorCierre.lean) | La fuga equivale a un techo para los mayores cierres. Para Collatz basta la prueba de la copia en cierres máximos arbitrariamente grandes. | 3 |

## El mayor cierre global y el origen que lo sigue

[Ver la explicación](CodexBAvocetasPuenteDeCierres.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1470](cruces/CodexBAvocetasLeerElTopeAlReves.lean) | El primer origen de toda llegada en plazo se calcula recorriendo las dos posibles preimágenes. Dos cotas permiten podar ese recorrido. | 3 |
| [R1471](cruces/CodexBAvocetasUnaTrayectoriaDescartaUnTramo.lean) | Una sola salida sin antecesor suficientemente bajo mantiene abiertos todos los intervalos de un tramo, también en los cortes anteriores. | 3 |
| [R1472](cruces/CodexBAvocetasElPrimerOrigenTrasElMayorCierre.lean) | El origen que sigue al mayor cierre aporta una visita nueva a fecha d incluso frente a todas las visitas futuras de sus predecesores. | 6 |

## Cómo reconocer el tipo del menor fallo con dos índices

[Ver la explicación](CodexBAvocetasLosDosPrimeros.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1473](cruces/CodexBAvocetasSiLosAnterioresYaTienenSocio.lean) | En un intervalo resuelto a plazo común los socios pueden llegar a cualquier fecha. Su primer encuentro siempre se puede adelantar. | 4 |
| [R1474](cruces/CodexBAvocetasElPrimerGanadorMayorQueUno.lean) | El primer ganador mayor que uno se calcula en un intervalo finito. Desde la primera fecha su destino carece de socio menor a cualquier hora. | 8 |
| [R1475](cruces/CodexBAvocetasElPrimerGanadorYElPrimerFallo.lean) | El primer ganador se estabiliza exactamente si falla Collatz y en tal caso su valor estable es el menor contraejemplo. | 4 |
| [R1476](cruces/CodexBAvocetasElPrimerMapaQueNoCierra.lean) | El primer extremo desde dos que todavía deja abierto el mapa es no decreciente. Nunca queda por debajo del primer ganador. | 6 |
| [R1477](cruces/CodexBAvocetasLaRepeticionQueSeparaLosDosIndices.lean) | Que el primer ganador preceda al primer mapa abierto equivale a una repetición del ganador en ese mismo plazo. | 4 |
| [R1478](cruces/CodexBAvocetasSiSeSeparanElFalloEsDefinitivo.lean) | Una separación detecta un ciclo no trivial y deja fijo para siempre el mínimo de los fallos. | 4 |
| [R1479](cruces/CodexBAvocetasLaSeparacionReconoceElPrimerCiclo.lean) | Hay una separación en alguna fecha exactamente si el menor contraejemplo existe y termina repitiendo. | 3 |
| [R1480](cruces/CodexBAvocetasSiElPrimerFalloSeFuga.lean) | Si el menor contraejemplo se fuga, los dos primeros índices coinciden a todas las fechas positivas y los tres índices quedan fijados. | 3 |
| [R1481](cruces/CodexBAvocetasElDestinoQueDecideElSalto.lean) | Para saber si crece el primer ganador basta una prueba de pertenencia en el mapa de los anteriores. | 3 |
| [R1482](cruces/CodexBAvocetasLosDosExtremosSinFuga.lean) | El primer mapa abierto y el último completo crecen sin cota a la vez. Ambos detectan la ausencia de fuga. | 2 |
| [R1483](cruces/CodexBAvocetasLaAlternativaDeLosDosPrimeros.lean) | Para concluir Collatz basta y hace falta que el primer mapa abierto crezca sin límite y siga coincidiendo con el primer ganador en plazos sin cota. | 2 |

## Cuánto sobrevive al quitar el plazo del socio

[Ver la explicación](CodexBAvocetasGanadoresSinPlazo.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1484](cruces/CodexBAvocetasLaPerdidaDeUnaImagenFinita.lean) | Pasar a un subconjunto nunca aumenta la cantidad de valores que se pierden al aplicar una función. | 2 |
| [R1485](cruces/CodexBAvocetasLosPrimerosPasosDeVariasOrbitas.lean) | Un conjunto de caminos de igual largo queda cubierto por su imagen futura y sus primeros pasos, contando todos los solapamientos una sola vez. | 4 |
| [R1486](cruces/CodexBAvocetasCuantoPuedeCubrirUnaFamilia.lean) | Para cualquier conjunto finito de valores visitados por una familia finita de orígenes, una imagen tras h pasos pierde a lo sumo h valores por origen. | 2 |
| [R1487](cruces/CodexBAvocetasDosListasParaElMismoDestino.lean) | Cada destino de un ganador en plazo está en la trayectoria de un ganador del mismo corte frente a rivales sin plazo. | 4 |
| [R1488](cruces/CodexBAvocetasLaComparacionSinRelojParaElSocio.lean) | La pérdida al retirar el plazo del socio está gobernada por la imagen de un corte posterior. | 4 |
| [R1489](cruces/CodexBAvocetasLaImagenDeBloquesEnteros.lean) | Las salidas a H pasos desde M bloques binarios completos se cuentan a partir de la imagen de un bloque y de H más uno pesos. | 2 |
| [R1490](cruces/CodexBAvocetasUnFactorTresCadaSesentaYCuatro.lean) | El número de destinos de un bloque completo admite una cota entera con un factor tres de ahorro por cada sesenta y cuatro pasos. | 2 |
| [R1491](cruces/CodexBAvocetasUnCortePosteriorQueSirveSiempre.lean) | Después de un número lineal de pasos se ahorra el factor necesario incluso al cubrir intervalos incompletos. | 2 |
| [R1492](cruces/CodexBAvocetasColumnasGarantizadasEnCadaBloque.lean) | Para d positivo hay un ganador en plazo al final de cada bloque completo de largo dos elevado a d. | 3 |
| [R1493](cruces/CodexBAvocetasMenosDeLaMitadEnLaImagenPosterior.lean) | Tras el corte auxiliar, el número de destinos es como máximo la mitad de los ganadores en plazo, también en el último bloque incompleto. | 4 |
| [R1494](cruces/CodexBAvocetasElCosteDeRetirarElPlazo.lean) | Al permitir cualquier hora al socio menor, los ganadores restantes tienen proporción al menos inversa lineal entre los ganadores en plazo. | 3 |
| [R1495](cruces/CodexBAvocetasInfinitosGanadoresAunSinPlazo.lean) | A fecha positiva fija hay ganadores arbitrariamente altos aunque los rivales puedan llegar a cualquier hora al destino. | 2 |

## Una subprogresión entera pierde en cada familia

[Ver la explicación](CodexBAvocetasHuecosSinPlazo.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1496](cruces/CodexBAvocetasElCaminoImparQueVuelveAlPrimerPaso.lean) | Si cierta copia del primer paso es una unidad menos que un múltiplo suficientemente profundo de tres, un origen menor llega al mismo valor. | 3 |
| [R1497](cruces/CodexBAvocetasPrepararUnaProgresionDeRivales.lean) | Se separa el factor de tres del paso y se ajusta una potencia de dos en la parte fija de la progresión. | 3 |
| [R1498](cruces/CodexBAvocetasUnaSubprogresionConLaMismaDivisibilidad.lean) | En cualquier progresión de paso positivo se puede forzar la divisibilidad buscada en una subprogresión entera. | 2 |
| [R1499](cruces/CodexBAvocetasUnaSubprogresionEnteraPierde.lean) | Dentro de cada progresión de paso positivo hay otra en la que un origen menor alcanza el primer paso, sin acotar el reloj de ese origen. | 3 |
| [R1500](cruces/CodexBAvocetasNingunPeriodoParaLosGanadoresSinPlazo.lean) | A fecha positiva fija hay ganadores arbitrariamente altos pero no hay una sola progresión infinita de ganadores. Falla todo período eventual. | 3 |

## La respuesta exacta requiere memoria sin cota

[Ver la explicación](CodexBAvocetasNucleoDelLector.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1501](cruces/CodexBAvocetasHuecosDeUnaFamiliaFinita.lean) | Si cada predicado evita una subprogresión en cualquier progresión, una lista finita de ellos evita alguna progresión común. | 3 |
| [R1502](cruces/CodexBAvocetasLosRestosDeUnLectorFinito.lean) | Si los predicados que quedan al fijar los dígitos bajos forman una familia finita, hay una progresión que ningún prefijo alto puede ocupar. | 3 |
| [R1503](cruces/CodexBAvocetasUnBloqueProhibidoPorPrefijo.lean) | Una progresión ausente de todos los prefijos descarta por lo menos una prolongación en cada bloque de longitud fija. | 2 |
| [R1504](cruces/CodexBAvocetasLaCuentaDeTodosLosPrefijos.lean) | El número de prefijos altos permitidos se acota por una potencia de base estrictamente menor. | 2 |
| [R1505](cruces/CodexBAvocetasLaCotaDelLectorConHuecos.lean) | Un lector finito que sólo acepta ganadores sin plazo reconoce a lo sumo una fracción exponencialmente pequeña en largos múltiplos de cierto bloque. | 2 |
| [R1506](cruces/CodexBAvocetasNingunNucleoFinito.lean) | En cualquier base de numeración la prueba frente a rivales sin plazo tiene infinitas respuestas residuales distintas. | 3 |

## Autómatas en las dos direcciones

[Ver la explicación](CodexBAvocetasDosLecturas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1507](cruces/CodexBAvocetasLasConsultasConParteAltaPositiva.lean) | Si hay un catálogo finito de respuestas para los prefijos positivos, basta añadir los dos posibles valores en cero para obtener un núcleo finito. | 2 |
| [R1508](cruces/CodexBAvocetasLosRestosAlLeerDesdeLasUnidades.lean) | Si el lector empieza por las unidades, cada sufijo fijo conduce a una de las respuestas de sus estados sobre la parte alta positiva. | 3 |
| [R1509](cruces/CodexBAvocetasLosRestosAlLeerDesdeLaCifraMayor.lean) | Si el lector empieza por la cifra mayor, cada sufijo acepta un subconjunto del conjunto de estados alcanzados por prefijos positivos. | 2 |
| [R1510](cruces/CodexBAvocetasLasDosDireccionesDelLector.lean) | En cualquier base y en ambos sentidos, un lector seguro cubre una fracción que se acerca a cero y ninguno reconoce exactamente a los ganadores sin plazo. | 3 |
| [R1511](cruces/CodexBAvocetasColeccionesDeRestosDistintos.lean) | La infinitud del núcleo proporciona tantas consultas distintas como se quiera incluso fijando como falsa la respuesta de cada una en cero. | 2 |
| [R1512](cruces/CodexBAvocetasUnaVentanaDistingueLasRespuestas.lean) | Se pueden distinguir simultáneamente los restos de cualquier colección finita con un solo intervalo finito de partes altas positivas. | 2 |
| [R1513](cruces/CodexBAvocetasLaLongitudQueExigeUnCatalogo.lean) | Una sola ventana de enteros obliga a todo catálogo que acierte en ella a incluir tantas respuestas como restos elegidos. | 2 |
| [R1514](cruces/CodexBAvocetasElTamanoDeLosLectoresNoSeEstabiliza.lean) | Dado un número de estados hay un intervalo inicial que ningún lector en esa base con tan pocos estados puede acertar, aun si cambia con el intervalo. | 2 |

## Estados exigidos por filas y columnas distintas

[Ver la explicación](CodexBAvocetasEstadosMedidos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1515](cruces/CodexBAvocetasLaMatrizDePrefijosYSufijos.lean) | Una matriz de respuestas con entrada b^k x+r exige tantos estados como filas distintas al leer desde arriba o columnas distintas al leer desde abajo. | 2 |

## Una cota de error que sirve para todas las fechas

[Ver la explicación](CodexBAvocetasMargenParaTodosLosTiempos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1516](cruces/CodexBAvocetasLaFechaDelSocioSePuedeCortar.lean) | Al cortar la espera del rival en H, todo falso ganador en fecha d tiene destino en el futuro de la imagen H del intervalo original. | 4 |
| [R1517](cruces/CodexBAvocetasLaCotaDeTodasLasLlegadasTardias.lean) | El número de falsos ganadores en d no supera H menos d más uno veces el cardinal de la imagen H para todo H mayor o igual que d. | 4 |
| [R1518](cruces/CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta.lean) | Para acertar el perfil a todas las fechas basta excluir las llegadas tardías de los primeros H pasos y los orígenes que siguen ganando en H. | 3 |
| [R1519](cruces/CodexBAvocetasUnDestinoPorCadaPerfilEnRiesgo.lean) | Cada origen en riesgo aporta un destino distinto visitado desde la imagen H y que vuelve a ella dentro de H pasos. | 4 |
| [R1520](cruces/CodexBAvocetasUnSoloMargenParaElPerfilCompleto.lean) | El número de orígenes en riesgo para toda la sucesión infinita de respuestas no supera dos H más uno veces el cardinal de la imagen H. | 2 |
| [R1521](cruces/CodexBAvocetasUnCorteExplicitoParaCualquierPrecision.lean) | Un plazo H = 64 (2 B + 19) basta para dejar a lo sumo una parte entre dos a la B de perfiles en riesgo. | 3 |

## Una tabla de residuos para el historial completo

[Ver la explicación](CodexBAvocetasTablaDelPerfil.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1522](cruces/CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas.lean) | Con ambas fechas a lo sumo H, una llegada a la misma altura desde un origen menor exige pendiente al menos tan grande cuando el origen mayor alcanza seis a la H. | 4 |
| [R1523](cruces/CodexBAvocetasElTrasladoComunDelDestino.lean) | Al trasladar el origen por seis a la H, el cambio de destino es un múltiplo del factor ternario de todos los caminos de hasta H pasos. | 4 |
| [R1524](cruces/CodexBAvocetasElSocioSePuedeBajarUnBloque.lean) | Ningún socio de la traslación alta queda por debajo de su propio desplazamiento inverso, por lo que el descenso de un bloque existe en los naturales. | 2 |
| [R1525](cruces/CodexBAvocetasLaMismaComparacionTrasElTraslado.lean) | Por encima del primer bloque se conserva en las dos direcciones que el socio sea estrictamente menor. | 2 |
| [R1526](cruces/CodexBAvocetasElPeriodoDeLaPruebaConCorte.lean) | El período común seis a la H sirve para todos los cortes de la prueba hasta H y para cada respuesta del perfil estimado a partir del primer bloque completo. | 3 |
| [R1527](cruces/CodexBAvocetasUnaTablaPeriodicaParaTodosLosTiempos.lean) | Se puede usar sólo el resto del origen, con el mismo módulo y plazo para decidir todas las respuestas estimadas fuera de una fracción prefijada. | 5 |

## La ley del historial completo con rival sin plazo

[Ver la explicación](CodexBAvocetasLeyDelPerfil.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1528](cruces/CodexBAvocetasLaAproximacionDeLaListaInfinita.lean) | La tabla periódica controla el perfil completo en el sentido preciso de la ley uniforme del laboratorio. | 4 |
| [R1529](cruces/CodexBAvocetasLaLeyDeCualquierPreguntaSobreElPerfil.lean) | Todas las preguntas sobre la lista infinita de respuestas poseen densidad natural y la misma tabla da una cota de error independiente de la pregunta. | 4 |
| [R1530](cruces/CodexBAvocetasLaLeyEnCualquierFamiliaDeRectas.lean) | También existe una única ley para los perfiles completos observados juntos en cualquier lista finita de progresiones, con las preguntas elegidas después de fijar el margen. | 3 |
| [R1531](cruces/CodexBAvocetasUnaDensidadPositivaCalculablePorFecha.lean) | La densidad natural de ganadores sin plazo es positiva con cota inferior explícita y se aproxima por una fracción finita con cualquier precisión binaria. | 3 |
| [R1532](cruces/CodexBAvocetasCuantoPesaLaEsperaIndefinida.lean) | Para toda pregunta que exige seguir ganando hasta el corte de la tabla, la densidad cae por debajo del margen de esa tabla, y ganar para siempre tiene densidad cero. | 3 |

## Dos plazos y una lista finita por origen

[Ver la explicación](CodexBAvocetasDosPlazos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1533](cruces/CodexBAvocetasLasEsquinasDeLosDosPlazos.lean) | Una reunión en un rectángulo de fechas siempre contiene una reunión mínima para el orden en ambas fechas. | 4 |
| [R1534](cruces/CodexBAvocetasUnCuadradoFinitoParaCadaOrigen.lean) | Para cada origen, incluso en una clase que se fugue, las reuniones mínimas quedan en un cuadrado finito que puede depender del origen. | 3 |
| [R1535](cruces/CodexBAvocetasBastanLasDosEsquinasExtremas.lean) | En un diagrama no vacío, conocer el encuentro más temprano en cada reloj y desempatar por el otro fija exactamente el menor cuadrado suficiente. | 3 |
| [R1536](cruces/CodexBAvocetasElDescensoYLaHoraDelPrimerSocio.lean) | Cuando el origen desciende, los únicos dos datos necesarios para el tamaño exacto del cuadrado son el primer descenso y la hora del rival en el primer encuentro del origen. | 4 |

## Un rectángulo entero sin rivales durante la subida

[Ver la explicación](CodexBAvocetasSubidaSinRivales.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1537](cruces/CodexBAvocetasElResiduoDeLaImagenSigueDebajo.lean) | Si el origen está estrictamente por debajo de un múltiplo de dos a la k, su imagen queda estrictamente por debajo del mismo múltiplo de tres a su peso. | 4 |
| [R1538](cruces/CodexBAvocetasLaFranjaQueExigeUnaSubidaMaxima.lean) | Toda entrada que imita el destino de d pasos impares está entre dos múltiplos consecutivos de la potencia que le falta en el peso. | 2 |
| [R1539](cruces/CodexBAvocetasUnaFranjaInaccesibleDesdeMenores.lean) | Cuando tres a la k divide al origen n, ningún x menor aterriza en los intervalos desde C por n hasta antes de C por n más C en k pasos, para ningún C positivo. | 2 |
| [R1540](cruces/CodexBAvocetasNadieSeAdelantaDuranteLaSubida.lean) | Si n más uno es múltiplo de dos a la R y n es múltiplo de tres a la K, el rectángulo de plazos R y K no contiene encuentro alguno con un origen menor. | 2 |

## Ajustar muchas alturas dentro de una misma bajada

[Ver la explicación](CodexBAvocetasAjustarAlturas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1541](cruces/CodexBAvocetasDosRazonesCasiIguales.lean) | En toda sucesión de razones entre dos tercios y uno hay dos términos ordenados cuyo cociente acerca un punto positivo a sí mismo dentro del intervalo dado. | 2 |
| [R1542](cruces/CodexBAvocetasAjustarElPasoPorUnMultiplo.lean) | Con un salto positivo en e múltiplo de cualquier entero prescrito se puede colocar una potencia nueva de tres medios en el intervalo trasladado. | 2 |
| [R1543](cruces/CodexBAvocetasLaDivisibilidadQueConservaCadaDescenso.lean) | Un desplazamiento común múltiplo de dos por tres a la K conserva simultáneamente la condición ternaria de todos los índices de peso hasta K. | 3 |
| [R1544](cruces/CodexBAvocetasUnConjuntoDeAlturasCompatibles.lean) | Desplazar simultáneamente las alturas conserva sus congruencias y multiplica todos los pesos por un único factor. | 3 |
| [R1545](cruces/CodexBAvocetasTantasAlturasComoSeQuiera.lean) | Se pueden reunir arbitrariamente muchas alturas distintas en un intervalo multiplicativo de razón menor que cuatro tercios conservando todas las congruencias. | 2 |
| [R1546](cruces/CodexBAvocetasUnaPotenciaComunParaTodasLasAlturas.lean) | Se elige una única longitud de subida para que todas las bajadas caigan entre la mitad y el total del peso buscado. | 2 |
| [R1547](cruces/CodexBAvocetasLaDobleDesigualdadDelAjuste.lean) | La alineación equivale a situar el cociente entre una y dos veces la altura y obliga a que la subida sea más larga que cada reloj rival. | 2 |
| [R1548](cruces/CodexBAvocetasLaEleccionDeLaBasePorDosRestos.lean) | Para cualquier par de longitudes de subida y bajada hay una progresión completa de factores altos que cumplen los dos requisitos de divisibilidad del origen y de la cima. | 3 |
| [R1549](cruces/CodexBAvocetasLaSubidaYLaBajadaElegidas.lean) | Las dos congruencias del factor garantizan los R pasos impares, las E divisiones y el rectángulo sin rival en la subida. | 3 |

## Listas finitas que se repiten sin cota

[Ver la explicación](CodexBAvocetasListasSinCota.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1550](cruces/CodexBAvocetasLaEntradaDesdeOtraSubida.lean) | En cada bajada seleccionada existe un origen menor que llega por una racha de pasos impares a la misma visita. | 3 |
| [R1551](cruces/CodexBAvocetasLaBajadaAnteriorTodaviaEsMuyAlta.lean) | Con un reloj rival de a lo sumo k pasos ninguna visita en la bajada anterior a la elegida puede proceder de un origen menor. | 2 |
| [R1552](cruces/CodexBAvocetasUnaEsquinaEnCadaBajadaElegida.lean) | Para cada altura alineada, el reloj del origen en el encuentro mínimo es exactamente la subida más el número de divisiones elegidas. | 2 |
| [R1553](cruces/CodexBAvocetasUnaBajadaComunYElRestoDelOrigen.lean) | Se puede exigir que todos los orígenes sean múltiplos de tres y que hayan bajado en una misma fecha sin perder ninguna esquina garantizada. | 3 |
| [R1554](cruces/CodexBAvocetasUnaProgresionConTantasEsquinasComoSePida.lean) | Una progresión completa de orígenes que descienden en plazo común tiene tantas fechas distintas del origen con esquina como se pida. | 2 |
| [R1555](cruces/CodexBAvocetasDosTestigosQueCierranElDiagrama.lean) | En un múltiplo de tres basta conocer un encuentro al primer paso propio y cualquier descenso para acotar todas las esquinas. | 3 |
| [R1556](cruces/CodexBAvocetasLaHoraComunDelSocioEnElPrimerPaso.lean) | Cada progresión contiene otra en que todos los orígenes tienen un socio del primer paso en un mismo plazo finito. | 2 |
| [R1557](cruces/CodexBAvocetasUnaProgresionEntreDosCotas.lean) | Para cada número de esquinas solicitado hay una progresión completa donde todas las listas quedan entre ese mínimo y un mismo cuadrado finito. | 1 |
| [R1558](cruces/CodexBAvocetasLaTraslacionQueConservaTodasLasCitasAcotadas.lean) | El traslado por cualquier múltiplo del período conserva cada reunión de horas exactas en el cuadrado y por ello cada esquina que esté dentro de ese cuadrado. | 3 |
| [R1559](cruces/CodexBAvocetasTodosLosPlazosSeRepitenEnUnaSubfamilia.lean) | En la progresión con un cuadrado común se extrae otra con exactamente las mismas esquinas en todas las fechas. | 2 |
| [R1560](cruces/CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo.lean) | Las esquinas son la única lista mínima de pares que decide todas las preguntas rectangulares de un origen, incluso si se admite cualquier lista de pares naturales. | 4 |
| [R1561](cruces/CodexBAvocetasDiagramasFinitosQueSeRepitenSinCota.lean) | Para cada m existe una progresión infinita con un único diagrama completo de reuniones mínimas que se repite en todos sus orígenes y necesita por lo menos m pares. | 4 |

## Decidir qué listas se repiten en una progresión

[Ver la explicación](CodexBAvocetasPruebaDeRepeticion.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1562](cruces/CodexBAvocetasLaParteImparYUnaDivisionElegida.lean) | Para una progresión de paso impar se puede imponer cualquier cantidad de divisiones en una subprogresión. | 4 |
| [R1563](cruces/CodexBAvocetasUnaBajadaDentroDeCualquierProgresion.lean) | Si el paso tiene exactamente r factores dos y la base es positiva, toda una subprogresión desciende al cabo de 2r más un paso. | 2 |
| [R1564](cruces/CodexBAvocetasAjustarElOrigenLibreDeTres.lean) | Si la base no es múltiplo de tres, una potencia fija de dos lleva toda una subprogresión hasta menos uno módulo una potencia de tres suficiente. | 2 |
| [R1565](cruces/CodexBAvocetasElSocioQueEncuentraAlOrigenSinSalir.lean) | De una base libre de tres se extrae una progresión en que un socio menor llega al origen mismo en una fecha fija. | 3 |
| [R1566](cruces/CodexBAvocetasDosExtremosDeUnaListaQueSeRepite.lean) | Una lista repetida en una progresión completa contiene la fecha cero del socio y comienza en la fecha cero del origen o en la uno si sólo hay múltiplos de tres. | 4 |
| [R1567](cruces/CodexBAvocetasReconocerUnaListaEntreDosExtremos.lean) | El cuadro finito reconoce exactamente la lista completa cuando caben en él los dos extremos requeridos por una progresión. | 3 |
| [R1568](cruces/CodexBAvocetasElPeriodoDelEnsayoParaTodaLaLista.lean) | Por encima del paso seis elevado al lado del cuadro, la prueba de una lista se conserva al sumar cualquier múltiplo del paso. | 4 |
| [R1569](cruces/CodexBAvocetasUnaSolaCopiaPermiteDecidirLaRepeticion.lean) | Una lista se repite en una progresión si y sólo si pasa la prueba en el segundo bloque del período. | 3 |
| [R1570](cruces/CodexBAvocetasLaPruebaFinitaDeCualquierOrigen.lean) | Para un origen mayor que uno basta comparar su cuadro con el primer traslado, incluyendo los dos extremos necesarios. | 2 |
| [R1571](cruces/CodexBAvocetasUnaVersionAcotadaDeLosExtremos.lean) | La lista de entrada proporciona su propio lado de prueba y permite buscar los dos extremos sin salir del conjunto finito. | 3 |
| [R1572](cruces/CodexBAvocetasUnProcedimientoFinitoParaLaRepeticion.lean) | Dos funciones booleanas deciden la repetición de cualquier lista finita en alguna progresión o partiendo de un origen positivo concreto. | 3 |
| [R1573](cruces/CodexBAvocetasUnCuadroComunEnCualquierFamilia.lean) | Dentro de cualquier progresión de base positiva hay otra donde un mismo lado finito basta para decidir los dos plazos de todos los orígenes. | 3 |
| [R1574](cruces/CodexBAvocetasUnaListaCompletaDentroDeCadaProgresion.lean) | En toda progresión hay una subprogresión de orígenes mayores que uno con una única lista de plazos mínimos. | 2 |

## Ley de la lista completa de encuentros

[Ver la explicación](CodexBAvocetasLeyDeLasEsquinas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1575](cruces/CodexBAvocetasElPesoNecesarioParaSeguirArriba.lean) | Un origen al menos tan grande como tres elevado al plazo que no ha bajado en esa fecha necesita tres quintos de pasos impares. | 3 |
| [R1576](cruces/CodexBAvocetasLosPesosGrandesEnUnIntervaloCualquiera.lean) | Al extender la cuenta de pesos altos a bloques binarios completos basta un margen explícito para el último bloque. | 4 |
| [R1577](cruces/CodexBAvocetasUnSoloConjuntoDeExcepcionesParaLosDosRelojes.lean) | Un corte lineal en los bits de precisión basta para acotar todas las esquinas salvo una proporción explícita de orígenes en intervalos suficientemente largos. | 2 |
| [R1578](cruces/CodexBAvocetasLaListaCompletaYElCuadroCalculable.lean) | La lista mínima de cada origen coincide con el filtro computable del cuadro si todas las esquinas caben en él. | 5 |
| [R1579](cruces/CodexBAvocetasUnaTablaPeriodicaParaLasDosFechas.lean) | Una tabla periódica de listas finitas estima toda la frontera de encuentros del origen y permite fijar de antemano una cota simultánea del error. | 5 |
| [R1580](cruces/CodexBAvocetasLaLeyDeLaListaCompletaDeEncuentros.lean) | Existe una ley uniforme para todas las preguntas sobre las listas completas y una aproximación periódica de precisión arbitraria. | 5 |
| [R1581](cruces/CodexBAvocetasLosDiagramasDeTodaUnaFila.lean) | La ley conjunta de todas las listas de una familia lineal finita existe para el mismo índice y cubre cualquier pregunta sobre las listas. | 3 |

## Todos los largos finitos y ninguna progresión entera

[Ver la explicación](CodexBAvocetasTramosSinFila.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1582](cruces/CodexBAvocetasLaProbabilidadDeUnaListaFueraDeUnCatalogo.lean) | La masa que queda fuera del catálogo de una tabla se acota con cualquier precisión. Se puede sumar la cota de dos condiciones. | 2 |
| [R1583](cruces/CodexBAvocetasUnaListaConDensidadPositiva.lean) | Toda condición de densidad positiva sobre el diagrama contiene una lista determinada que se da con densidad positiva. | 2 |
| [R1584](cruces/CodexBAvocetasLasListasQueEmpiezanTarde.lean) | Para cualquier demora existen listas completas de densidad positiva que empiezan después de esa demora y no pueden repetirse en una progresión entera. | 4 |
| [R1585](cruces/CodexBAvocetasLosIniciosDescartadosPorUnaListaDeSaltos.lean) | Con el paso de una tabla periódica, salvo un conjunto acotado de inicios, todos los puntos de la progresión finita tienen la misma lista y descienden. | 3 |
| [R1586](cruces/CodexBAvocetasUnMismoPasoParaCasiTodasLasListas.lean) | Para dar dos elevado a b saltos y perder como máximo una fracción dos elevado a menos C de los inicios, basta la precisión b más C más dos. | 3 |
| [R1587](cruces/CodexBAvocetasLaListaSeRepiteDuranteTodosLosSaltos.lean) | A la precisión calculada, todos los inicios fuera del conjunto acotado comparten su lista completa con los dos elevado a b traslados siguientes. Todos esos orígenes descienden. | 3 |
| [R1588](cruces/CodexBAvocetasCuantosIniciosConservanUnaListaConcreta.lean) | Para cualquier lista, la frecuencia de inicios de una progresión finita que la conserve pierde a lo sumo el error elegido frente a la frecuencia de la lista. | 2 |
| [R1589](cruces/CodexBAvocetasTodosLosLargosFinitosPeroNingunaProgresionCompleta.lean) | Para cada demora positiva alguna lista de densidad positiva comienza aún más tarde, se repite a todo largo finito y nunca llena una progresión infinita. | 2 |

## Pendientes para cualquier rectángulo de plazos

[Ver la explicación](CodexBAvocetasPendientesDeLosDosRelojes.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1590](cruces/CodexBAvocetasCompararDosRelojesEnCualquierOrden.lean) | Un solo coeficiente separa cualesquiera dos pendientes distintas cuando los relojes no superan H, sea cual sea el orden de las fechas. | 5 |
| [R1591](cruces/CodexBAvocetasUnaLlegadaDeCadaLadoDelOrigen.lean) | Si dos viajeros se encuentran partiendo de lados opuestos de n y el de abajo tiene prefijos firmes, el de arriba no puede tener mayor pendiente más allá del borde. | 3 |
| [R1592](cruces/CodexBAvocetasLosPrefijosNecesariosEnUnaEsquina.lean) | Si una trayectoria no cae por debajo del origen hasta la fecha de interés, sus multiplicadores previos son al menos uno fuera del borde. Esto incluye al socio de una esquina. | 3 |
| [R1593](cruces/CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo.lean) | Por encima del borde, la existencia de un encuentro con un menor en un rectángulo equivale a que algún viajero gane en pendiente o empate viniendo de abajo. | 3 |
| [R1594](cruces/CodexBAvocetasSePuedeDeshacerCualquierTrasladoDeLaImagen.lean) | Si una imagen subió en un múltiplo de la potencia de tres correspondiente al peso, el viajero se puede bajar en el múltiplo asociado de la potencia de dos sin salir de los naturales. | 4 |
| [R1595](cruces/CodexBAvocetasElEmpateSeTrasladaSinCambiarDeGanador.lean) | La comparación por pendientes se conserva al cambiar el origen en un múltiplo de dos elevado a d cuya imagen se desplaza en un múltiplo de tres elevado a k. | 3 |
| [R1596](cruces/CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo.lean) | Los rectángulos de fechas propias hasta D y del socio hasta K tienen un período común dos elevado a D por tres elevado a K desde el borde aritmético. | 4 |
| [R1597](cruces/CodexBAvocetasLasEsquinasSeRepitenDesdeElBorde.lean) | Ser esquina es verificable por las respuestas de los subrectángulos. Por ello cada esquina de la ventana se conserva con el período del rectángulo. | 2 |

## Qué orígenes inician su progresión de copias

[Ver la explicación](CodexBAvocetasInicios.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1598](cruces/CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular.lean) | Con los dos extremos necesarios para una progresión, copiar las respuestas de un rectángulo que contiene la lista da la misma lista completa. | 2 |
| [R1599](cruces/CodexBAvocetasLoQueUnaListaDebeConservarAlSubir.lean) | Si la lista completa se repite desde n, todas las decisiones reales coinciden con las comparaciones de pendientes incluso debajo del borde. | 3 |
| [R1600](cruces/CodexBAvocetasUnaPruebaDeRepeticionEnElPropioOrigen.lean) | Conocida la lista de n, se decide si empieza una progresión de copias exactas sin construir ningún origen mayor, con los dos extremos y las comparaciones por pendientes. | 4 |
| [R1601](cruces/CodexBAvocetasCuantosRivalesExigeCompararPendientes.lean) | La búsqueda de una llegada mejor por pendiente en una fecha fija se reduce a viajeros hasta la imagen dividida por la pendiente del propio origen. | 3 |

## Del cuadrado a un intervalo con plazos sin límite

[Ver la explicación](CodexBAvocetasSaltoDelCuadrado.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1602](cruces/CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras.lean) | Para el socio de plazo cero, la comparación de pendientes equivale exactamente al primer cruce de Terras dentro del plazo. | 5 |
| [R1603](cruces/CodexBAvocetasComoAcortarLaEsperaDeUnSocioReal.lean) | Si todos los orígenes menores que n y mayores que uno descienden a tiempo, el reloj del socio se puede cortar uniformemente. | 3 |
| [R1604](cruces/CodexBAvocetasQuitarElPrefijoQuePierdePendiente.lean) | Quitar un prefijo de multiplicador menor que uno mejora estrictamente la pendiente de cualquier llegada que ya iguale o supere la del origen. | 2 |
| [R1605](cruces/CodexBAvocetasUnPlazoParaTodosLosRivalesPorPendiente.lean) | Si todos los orígenes hasta n más un tercio de H cruzan el nivel uno en el plazo, toda victoria por pendiente antes de H admite un socio en como máximo H pasos. | 2 |
| [R1606](cruces/CodexBAvocetasDelCuadradoALosDosRelojesSinLimite.lean) | El acuerdo en el cuadrado y algunos cruces de coeficiente hasta un límite finito garantizan el acuerdo para todos los pares de plazos. | 2 |
| [R1607](cruces/CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero.lean) | El acuerdo en un cuadrado para todos los orígenes se convierte en acuerdo a todos los plazos para un intervalo de orígenes. El borde permite volver a un cuadrado mayor. | 4 |

## Tres cortes de 36 bits para los dos relojes

[Ver la explicación](CodexBAvocetasDosRelojes36.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1608](cruces/CodexBAvocetasLosBordesQuePermitenPasarDeUnaAlturaAOtra.lean) | El núcleo calcula los bordes de las alturas 108, 180 y 552 mediante las dos fracciones consecutivas. | 4 |
| [R1609](cruces/CodexBAvocetasLosDosLadosDelSaltoEnTrescientosMilPasos.lean) | Se verifican en el núcleo los bordes del cuadrado a 301993 y 301994 y el borde que permite usar una cota de demora de 2456. | 3 |
| [R1610](cruces/CodexBAvocetasTresTramosDeFirmesBastanParaTrescientosMilPasos.lean) | Se explicitan los datos finitos necesarios y la cadena de saltos desde 108 hasta 301993 y todos los plazos del primer intervalo. | 6 |
| [R1611](cruces/CodexBAvocetasElPeriodoDesdeLaPrimeraColumnaPositiva.lean) | En el cuadrado la copia empieza en el origen dado. Para los orígenes del tramo se determina si se repite la lista completa. | 5 |

## El coste del sumando por bloques de paridades

[Ver la explicación](CodexBAvocetasCostePorBloques.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1612](cruces/CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.lean) | El coste en la entrada de todas las sumas de unos se expresa exactamente como una suma de pendientes inversas con los dos extremos. | 5 |
| [R1613](cruces/CodexBAvocetasLasDosDistanciasAlMayorInverso.lean) | Al comparar dos inversos con una misma separación basta la primera potencia de tres que supera o iguala a la de dos y la última que queda debajo o la iguala. | 3 |
| [R1614](cruces/CodexBAvocetasUnaRuedaParaLasDosDistancias.lean) | Una tabla finita de enteros acota los inversos por distancia orientada al máximo del bloque. La misma entrada admite las dos orientaciones posibles. | 4 |
| [R1615](cruces/CodexBAvocetasElCosteDeUnBloqueDePrefijos.lean) | Girar la tabla alrededor del inverso máximo da una cota de la suma válida para cualquier tramo de prefijos firmes. | 2 |
| [R1616](cruces/CodexBAvocetasReunirLosBloquesSinCobrarDosVecesElResto.lean) | Un bloque con menor coste medio sirve para todos los largos. Sólo se cobra la diferencia de las dos tasas en el resto más corto que el bloque. | 3 |
| [R1617](cruces/CodexBAvocetasUnaCotaParaCualquierLargoConTablasDeOchentaYCuatro.lean) | La primera cadena de bloques prueba una cota para todos los prefijos firmes con enteros de pequeña longitud. | 9 |
| [R1618](cruces/CodexBAvocetasMenosDeSetecientosCincuentaYNuevePorCadaCincoMil.lean) | Las dos últimas tablas reducen el coeficiente lineal del coste a 759/5000 con un término constante inferior a 3/2. | 3 |

## Qué exigiría una inversión de pendientes

[Ver la explicación](CodexBAvocetasVuelco.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1619](cruces/CodexBAvocetasElEncuentroQueInvierteLasDosPendientes.lean) | Un desacuerdo necesita una reunión en que el viajero de arriba tenga mayor pendiente y el de abajo no haya cruzado antes. | 3 |
| [R1620](cruces/CodexBAvocetasLocalizarUnVuelcoCuandoFallaElAcuerdo.lean) | Basta descartar los vuelcos a ambos lados de un origen para resolver todas las preguntas en el cuadrado de plazos de ese origen. | 2 |
| [R1621](cruces/CodexBAvocetasElPrecioDeLaSeparacionEntreLosDosOrigenes.lean) | La inversión exige pagar con el sumando del viajero inferior tanto la separación de los orígenes como la del par de pendientes. | 3 |
| [R1622](cruces/CodexBAvocetasElBordeReducidoDeLasDosPreguntas.lean) | Para pasar de un tramo al cuadrado basta el borde reducido. Se conserva el término de separación en la condición individual. | 5 |

## Una sola clase alcanza el máximo en cada largo

[Ver la explicación](CodexBAvocetasCosteExtremo.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1623](cruces/CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo.lean) | Los primeros exponentes de tres que alcanzan a cada potencia de dos se realizan simultáneamente por una sola palabra de paridades de cualquier largo. | 5 |
| [R1624](cruces/CodexBAvocetasElUltimoPasoQueHaceMayorElSumando.lean) | Para alcanzar el máximo con prefijos previos firmes se sigue el mínimo hasta la penúltima fecha y después se elige impar. | 6 |
| [R1625](cruces/CodexBAvocetasUnaUnicaClaseDeMaximosPorLargo.lean) | La igualdad de coste con la palabra extrema obliga a compartir todo el resto binario. Cualquier traslado por un múltiplo de la potencia lo conserva. | 4 |
| [R1626](cruces/CodexBAvocetasElPrecioDeCadaPrefijoPorEncimaDelMinimo.lean) | La distancia entre un peso excesivo y la trayectoria extrema cuesta al menos dos novenos en la suma de los inversos. | 4 |
| [R1627](cruces/CodexBAvocetasCuantosDesviosPermiteLaCercaniaAlMaximo.lean) | Cada fecha anterior a la penúltima con peso por encima del piso obliga a perder al menos un dieciochoavo del coste extremo. Se cuantifica aparte la última decisión. | 3 |
| [R1628](cruces/CodexBAvocetasUnaSeparacionFijaEntreElMaximoYLosDemas.lean) | Todo resto distinto de la clase extrema pierde al menos un veintisieteavo. Si sólo falla el peso de la penúltima fecha se usa que la última transición anterior era par. | 3 |

## Cuándo vuelve la segunda clase

[Ver la explicación](CodexBAvocetasSegundas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1629](cruces/CodexBAvocetasElCosteDeLasCuatroTerminaciones.lean) | Dos pasos al final de un mismo prefijo mínimo bastan para comparar los cuatro costes posibles en unidades del inverso de ese prefijo. | 7 |
| [R1630](cruces/CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco.lean) | El último cambio del peso mínimo decide si cabe una segunda forma. En las fechas sin cambio el inverso anterior está estrictamente entre un tercio y un medio. | 5 |
| [R1631](cruces/CodexBAvocetasLosDosRestosDeLaParteSuperior.lean) | A menos de un dieciochoavo del máximo, el prefijo previo a los dos últimos pasos queda fijado y el último es impar. Se distinguen una o dos clases. | 6 |
| [R1632](cruces/CodexBAvocetasUnaSolaSegundaClaseEnCadaPausa.lean) | La forma secundaria aparece en cada pausa y es una única clase de restos, distinta de la máxima. Su pérdida queda estrictamente entre un veintisieteavo y un dieciochoavo. | 5 |
| [R1633](cruces/CodexBAvocetasElRitmoDeLasSegundasClases.lean) | La cuenta de pausas es el largo menos el peso mínimo. De una segunda clase a la siguiente transcurren dos o tres pasos. | 7 |

## Cuántos restos quedan a menos de un octavo

[Ver la explicación](CodexBAvocetasOctavo.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1634](cruces/CodexBAvocetasDosPausasSeparadasPorDos.lean) | Una posición que admite un cambio de coste menor que un octavo se detecta en tres pasos. Las posiciones válidas se cuentan con sólo tres pesos. | 3 |
| [R1635](cruces/CodexBAvocetasUnaPalabraParaCadaListaDePesos.lean) | El acceso por los pesos de prefijo permite cambiar un paso final o intercambiar dos paridades sin rehacer las demás. | 3 |
| [R1636](cruces/CodexBAvocetasCambiarUnSoloPesoDeLaFormaExtrema.lean) | Para una doble pausa se puede cambiar sólo el peso de la fecha siguiente. Al llegar al fin del plazo el cambio reduce la última entrada impar. | 6 |
| [R1637](cruces/CodexBAvocetasLaPerdidaExactaDeUnCambio.lean) | Un intercambio de dos paridades vecinas o la sustitución de la última entrada impar pierde exactamente un tercio del inverso anterior. | 5 |
| [R1638](cruces/CodexBAvocetasElPrimerDesvioCuestaMasQueLosSiguientes.lean) | El primer peso excesivo sólo puede seguir a una pausa. Si ocurre antes de los dos últimos pasos, pierde más de un noveno por sí solo. | 4 |
| [R1639](cruces/CodexBAvocetasEnUnOctavoSoloCabeUnDesvioInterior.lean) | Si el primer exceso se presenta antes de la penúltima fecha, los demás pesos anteriores al paso final quedan en su mínimo. | 3 |
| [R1640](cruces/CodexBAvocetasSiLaPrimeraFaltaOcurreAntesDelFinal.lean) | Cuando el exceso comienza en una fecha interior, el único peso distinto y la pérdida identifican el intercambio y las dos pausas. | 3 |
| [R1641](cruces/CodexBAvocetasLosCasosConPrefijoComunHastaElPenultimoPar.lean) | Fijadas las primeras paridades mínimas, la última pareja determina la forma. Una terminación par cambia el último peso propio o el penúltimo. | 3 |
| [R1642](cruces/CodexBAvocetasLaListaExactaDeClasesAMenosDeUnOctavo.lean) | En la nueva franja sólo entran la máxima, la segunda de las pausas y una clase por cada posición con dos pausas a distancia dos. | 1 |
| [R1643](cruces/CodexBAvocetasLasDosFormasNoSeConfundenConLosCambios.lean) | La clase máxima y la secundaria son disjuntas de cada intercambio. La fecha del intercambio se recupera del peso alterado. | 5 |
| [R1644](cruces/CodexBAvocetasUnaClasePorCadaPausaDoble.lean) | Las entradas de un período que provienen de cambios están en biyección con las posiciones de pausa doble. | 4 |
| [R1645](cruces/CodexBAvocetasTresPesosCuentanTodaLaFranja.lean) | Las clases binarias a distancia estrictamente menor que un octavo del coste máximo se cuentan con tres pesos y el indicador de la pausa final. | 2 |

## El precio de evitar una visita repetida

[Ver la explicación](CodexBAvocetasPalomarDeLosPesos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1646](cruces/CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado.lean) | El acuerdo de los dos relojes excluye los ciclos por encima de uno de longitud cubierta. Antes del primer cruce las visitas de cualquier tramo de esa longitud son distintas. | 3 |
| [R1647](cruces/CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo.lean) | En una fecha de peso mínimo el valor de la trayectoria queda por debajo de tres veces el origen más la longitud y uno. | 4 |
| [R1648](cruces/CodexBAvocetasComoSeOrdenanDosTrozosDePesoMinimo.lean) | El inverso al empezar un tramo seguido de fechas de peso mínimo ordena simultáneamente los pesos de todos sus prefijos. | 4 |
| [R1649](cruces/CodexBAvocetasUnNumeroEntreCeroYElLargoParaTodaLaVentana.lean) | La suma de los déficits respecto a los pesos mínimos locales etiqueta la palabra de paridades. Dos ventanas con etiqueta igual tienen la misma palabra. | 3 |
| [R1650](cruces/CodexBAvocetasCuantasFechasSeguidasPuedenTenerPesoMinimo.lean) | En dos veces el largo más dos fechas mínimas habría dos visitas con la misma palabra. Si el valor cabe en los bits de la palabra, repetirían la visita. | 3 |
| [R1651](cruces/CodexBAvocetasElPrecioDeDosSitiosVecinos.lean) | Una fecha excesiva cobra dos novenos en ella y otros dos en la misma o en la anterior. Se reserva una casilla más por bloque. | 2 |
| [R1652](cruces/CodexBAvocetasLaPerdidaObligatoriaPorCadaBloqueCompleto.lean) | Cada bloque completo de dos veces el largo más tres fechas anteriores a la penúltima pierde un noveno de unidad de entrada. | 3 |
| [R1653](cruces/CodexBAvocetasLaTasaQueImponeElTamanoDelOrigen.lean) | Se descuenta un noveno por bloque de la cota uniforme. La expresión final usa sólo enteros y vale en todo el intervalo de largos cubierto. | 4 |
| [R1654](cruces/CodexBAvocetasElBordeQueAprovechaLaFaltaDeCiclosCortos.lean) | A partir de un cuadrado pequeño ya verificado, las ventanas de peso mínimo reducen el borde del cuadrado grande. | 3 |

## Comparar potencias de miles de millones de cifras

[Ver la explicación](CodexBAvocetasIntervalosGrandes.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1655](cruces/CodexBAvocetasUnIntervaloParaUnaRazonDePotenciasEnormes.lean) | Elevar una razón al cuadrado y multiplicarla por una razón pequeña permite mantener dos cotas con redondeo entero dirigido. | 2 |
| [R1656](cruces/CodexBAvocetasLeerLosExponentesBitABit.lean) | Se certifican potencias de dos y tres a partir del número de bits de los exponentes. Las operaciones del certificado no construyen esas potencias. | 2 |
| [R1657](cruces/CodexBAvocetasCuatroDatosPequenosDecidenElCoeficiente.lean) | Dos lecturas con sesenta y cuatro cifras binarias de exponente y cincuenta cifras decimales de escala bastan en las parejas del mapa. | 3 |

## Tres bordes y dos escalas de comprobación

[Ver la explicación](CodexBAvocetasSaltosDelMapa.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1658](cruces/CodexBAvocetasCalibracionYCoeficientesDelMapaDeCuarentaYCuatro.lean) | La lectura por intervalos coincide con las potencias directas en el salto de trescientos mil y certifica los coeficientes a varios millones. | 8 |
| [R1659](cruces/CodexBAvocetasTresCortesYCuatroBordesParaCuarentaYCuatroBits.lean) | Se calculan las últimas alturas cubiertas y las siguientes con la cota de tercios, el coste por bloques y el descuento que impide las repeticiones. | 4 |
| [R1660](cruces/CodexBAvocetasDelCensoDeCuarentaYCuatroALosDosRelojes.lean) | Se precisa qué corte del mapa de cuarenta y cuatro bits basta como entrada y los alcances de cada una de las tres cotas. | 4 |
| [R1661](cruces/CodexBAvocetasLosCoeficientesParaDiezMilMillonesDePasos.lean) | La comprobación de intervalos se aplica a los dos lados del salto de diez mil millones. Los exponentes superan la capacidad de una evaluación directa ordinaria. | 6 |
| [R1662](cruces/CodexBAvocetasLoQueDariaUnRegistroExternoDeDemora.lean) | La demora hasta uno es una premisa externa explícita sobre el atajo. Se deduce el alcance para todos los plazos y para todos los orígenes. | 3 |

## Dos conjuntos describen cada excepción

[Ver la explicación](CodexBAvocetasDosConjuntos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1663](cruces/CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra.lean) | Si los pesos nunca bajan de una guía, un exceso paga una ficha en un avance y dos en una pausa de la guía. | 6 |
| [R1664](cruces/CodexBAvocetasElSaldoYElPresupuestoDeLasAperturas.lean) | El número de aperturas es igual al de cierres más el saldo. Alcanzan las fichas para pagar apertura, rango y saldo. | 8 |
| [R1665](cruces/CodexBAvocetasComoIndicarLosCierresInclusoSiQuedaSaldo.lean) | Los cierres se indican por orden entre los avances de la guía con saldo pendiente. Tras el último avance hay un sitio distinto por cada unidad de saldo. | 6 |
| [R1666](cruces/CodexBAvocetasDosConjuntosDeIgualTamanoIdentificanElResto.lean) | Las aperturas y los rangos de los cierres con los sitios de saldo distinguen todas las palabras admitidas en un período binario. | 3 |
| [R1667](cruces/CodexBAvocetasCuantasPalabrasPuedenGastarComoMaximoK.lean) | Para P pausas de la guía el número de palabras con gasto hasta K se acota por una suma de productos de dos binomiales. | 3 |
| [R1668](cruces/CodexBAvocetasLoQueCuestaUnaFichaEnUnidadesDelOrigen.lean) | Cada exceso cuesta más de dos novenos en la diferencia de inversos y más de cuatro si la guía se detuvo. | 5 |
| [R1669](cruces/CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores.lean) | Hasta dos pasos antes del final las fichas pagadas son a lo sumo dieciocho veces la pérdida total. Si se pagó alguna, la cota es estricta. | 4 |
| [R1670](cruces/CodexBAvocetasCuantasClasesHayAUnaDistanciaFijaDelMaximo.lean) | Para cualquier distancia prefijada las clases próximas al máximo se cuentan con una cota polinómica en el largo. | 2 |

## Ventanas con excepciones y dos plazos de ocho millones

[Ver la explicación](CodexBAvocetasVentanasConExcepciones.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1671](cruces/CodexBAvocetasLaCuentaQueSeTransportaAlMoverLosDosOrigenes.lean) | Al comenzar una ventana en un empate de peso las fichas de la ventana se calculan con las dos órbitas locales. Sólo hace falta el lugar de la guía. | 3 |
| [R1672](cruces/CodexBAvocetasLasVentanasQueEmpiezanEnUnEmpateDePeso.lean) | Una marca de la guía agrupa todas las ventanas que comparten su lista local de pesos mínimos. La penalización del primer paso selecciona inicios en empate. | 4 |
| [R1673](cruces/CodexBAvocetasUnLimitePorCadaLugarDeLaGuia.lean) | Al agrupar las ventanas de poco gasto por el lugar de su guía, las visitas distintas caben entre las palabras con dos conjuntos como código. | 3 |
| [R1674](cruces/CodexBAvocetasContarLasVentanasParaCadaPagoPosible.lean) | La suma de todos los topes de recuento mide cuánto puede faltar al cobro de una cantidad fija por ventana. | 3 |
| [R1675](cruces/CodexBAvocetasCuantoPuedenPagarEnTotalLasVentanasQueSeSolapan.lean) | Al sumar todos los pagos locales una ficha del origen se usa a lo sumo L veces en el interior y G veces en el inicio. | 3 |
| [R1676](cruces/CodexBAvocetasLaTasaQueDejaElRecuentoDeLasExcepciones.lean) | Los gastos forzosos por ventana reducen la tasa del sumando en G/(18·(L+G)). | 3 |
| [R1677](cruces/CodexBAvocetasElSaltoPorInduccionEnElLadoDelCuadrado.lean) | En cada paso basta excluir las repeticiones ya cubiertas por la inducción. El tramo y los parámetros del recuento se mantienen fijos. | 3 |
| [R1678](cruces/CodexBAvocetasLasOnceTarifasQuePermitenCruzarOchoMillones.lean) | Con ventanas de 46 pasos y cobro de 11 fichas, el tramo de 44 bits basta para un lado superior a ocho millones. | 5 |
| [R1679](cruces/CodexBAvocetasDeLosDosConjuntosALaPeriodicidadEnDosRelojes.lean) | La base de 36 bits y un cruce completo de 44 bits bastan para 8 006 262 pasos en cada reloj. | 2 |

## Los últimos once del mapa de 44 bits

[Ver la explicación](CodexBAvocetasFinal44.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1680](cruces/CodexBAvocetasLeerElPrimerCruceYLaVisitaEnUnSoloRecorrido.lean) | El verificador recorre al mismo tiempo la órbita, el peso y la firmeza de todos los prefijos anteriores a la visita. | 4 |
| [R1681](cruces/CodexBAvocetasLosDosCrucesFinalesDelMapaDeCuarentaYCuatro.lean) | El núcleo comprueba los pesos y los destinos del primer cruce para los dos últimos supervivientes, además de su reunión en los pasos catorce y ocho. | 4 |
| [R1682](cruces/CodexBAvocetasLosOnceTestigosDeLaFilaQuinientosOchentaYCuatro.lean) | Se comprueban las once entradas, su rango, los primeros cruces y que cada una desciende en esa fecha. | 3 |
| [R1683](cruces/CodexBAvocetasUnaSolaCuentaExternaParaElTramoDeCuarentaYCuatroBits.lean) | Si la fila de 584 tiene a lo sumo once entradas, el último cruce es 688 y las once bajas son las primeras de sus respectivas órbitas. | 7 |

## Cuándo dos ramas pueden cruzar juntas

[Ver la explicación](CodexBAvocetasCrucesEnLaCola.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1684](cruces/CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun.lean) | La entrada a la cola se describe por la fecha, el peso y el destino. Las fechas del primer cruce se pueden estudiar sólo con mínimos enteros. | 6 |
| [R1685](cruces/CodexBAvocetasElPrimerCruceConjuntoExigeUnPesoExacto.lean) | El orden de las pendientes se conserva en cada prefijo común. Si los dos cruzan a la vez en la cola, la rama de menor pendiente llega con el peso mínimo de la fecha anterior. | 4 |
| [R1686](cruces/CodexBAvocetasConstruirLaColaQueEsperaHastaLaFechaElegida.lean) | Un tramo de unos seguido de ceros realiza cualquier fecha permitida por los dos mínimos. La última letra tiene que ser cero. | 4 |
| [R1687](cruces/CodexBAvocetasMoverElDestinoSinRomperLaReunion.lean) | Al variar un solo parámetro en dos progresiones las ramas llegan al mismo destino. Ese destino recorre exactamente una vez todos los residuos de cualquier largo binario. | 4 |
| [R1688](cruces/CodexBAvocetasUnaProgresionEnteraPorCadaFechaDeCrucePosible.lean) | Toda fecha permitida por la regla de los dos mínimos se realiza en una progresión de parámetros de paso binario y sólo esas fechas se realizan. | 4 |
| [R1689](cruces/CodexBAvocetasDeCruzarLaPendienteABajarRealmente.lean) | El primer cruce es el primer descenso si el origen alcanza el tamaño indicado. También lo es sin condición de tamaño dentro de un cuadrado de acuerdo. | 3 |
| [R1690](cruces/CodexBAvocetasProgresionesConDosPrimerosDescensosEnElMismoDestino.lean) | Toda fecha permitida da una progresión con los dos cruces y una cola explícita donde son además primeros descensos en el mismo valor. | 2 |
| [R1691](cruces/CodexBAvocetasElUmbralExactoDeLaFaseParaCruzarEnPareja.lean) | La razón entre las pendientes debe ser menor que dos. Por debajo de dos la condición exacta se lee en una sola fase del peso mínimo. | 3 |
| [R1692](cruces/CodexBAvocetasConUnaRazonDeHastaCuatroTerciosBastanTresFechas.lean) | Las pausas del peso mínimo producen fechas posibles con huecos de a lo sumo tres si la pendiente más alta no supera cuatro tercios de la otra. | 3 |

## Qué se repite en la última pareja de 44 bits

[Ver la explicación](CodexBAvocetasPareja44.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1693](cruces/CodexBAvocetasLaProgresionQueContieneLaUltimaPareja.lean) | Las dos últimas entradas del mapa de 44 bits son la copia 804 438 989 de dos progresiones que se reúnen a los catorce y ocho pasos. | 8 |
| [R1694](cruces/CodexBAvocetasDosPesosDecidenElCalendarioDeLosDosUltimosFirmes.lean) | La fecha de la rama corta es nueve más el índice. A partir del índice dos es posible precisamente cuando el peso mínimo gana cinco en siete pasos. | 5 |
| [R1695](cruces/CodexBAvocetasCatorcePesosBastanParaContarUnIntervaloDeFechas.lean) | Para índices desde dos el paso de siete gana cuatro o cinco grados de peso. La segunda opción da las fechas y se cuenta sólo con los siete pesos de cada extremo. | 3 |

## Tres plazos para un intervalo de fases

[Ver la explicación](CodexBAvocetasRetornos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1696](cruces/CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos.lean) | El cociente entre dos fases es una potencia de dos dividida por una de tres. Se normaliza en el intervalo abierto en un tercio y cerrado en uno. | 5 |
| [R1697](cruces/CodexBAvocetasUnaSolaNormalizacionEnCadaFecha.lean) | Cualquier producto que permanezca en el intervalo de fases da ya la fase exacta de la fecha siguiente. Dos fechas distintas nunca tienen la misma fase. | 4 |
| [R1698](cruces/CodexBAvocetasLaIdentidadQueControlaElTamanoDeLosDosPasos.lean) | El determinante da P elevado a la fecha opuesta por Q elevado a la otra igual a tres. En cada actualización el producto de las dos nuevas razones es la mayor de las antiguas. | 4 |
| [R1699](cruces/CodexBAvocetasSiUnaFraccionEsGrandeLosDosDenominadoresSonPequenos.lean) | Si uno de los dos factores alcanza un umbral fijo mayor que uno, la identidad del determinante y el salto de una unidad limitan las dos fechas. | 5 |
| [R1700](cruces/CodexBAvocetasUnParFinitoDeFraccionesParaCualquierIntervalo.lean) | Cada amplitud racional de fases mayor que uno y a lo sumo tres admite dos fracciones con sus factores estrictamente dentro y el producto en la frontera o fuera. | 3 |
| [R1701](cruces/CodexBAvocetasLaFormaDeUnMovimientoAntesDeLaSumaDeLasFechas.lean) | Antes de la suma de los dos plazos, una razón ascendente contiene el primer factor y una descendente contiene el segundo al invertirla. | 3 |
| [R1702](cruces/CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno.lean) | Para dos visitas al mismo intervalo, el cociente de sus fases es estrictamente menor que la amplitud, también al intercambiar las visitas. | 3 |
| [R1703](cruces/CodexBAvocetasQuePuedePasarAntesDeDarLosDosPasos.lean) | Si hay otra visita antes de la suma de los dos plazos, uno de ellos ya cabe en el intervalo y no supera la espera observada. | 3 |
| [R1704](cruces/CodexBAvocetasLasTresFormasDeVolverAlIntervalo.lean) | Si la fase puede subir, vuelve al primer plazo. Si puede bajar, vuelve al segundo. En el intervalo entre ambas posibilidades vuelve al combinar los dos. | 5 |
| [R1705](cruces/CodexBAvocetasElPrimerRegresoSeEligeEntreTresPlazos.lean) | La fase actual decide el primer retorno entre los dos plazos y su suma. Una misma pareja de fracciones sirve para todas las visitas al intervalo. | 4 |
| [R1706](cruces/CodexBAvocetasTodaFranjaDeFasesRecibeUnaVisita.lean) | Desde la fase uno, repetir el factor descendente hasta alcanzar el extremo superior deja la fase estrictamente por encima del inferior. | 2 |
| [R1707](cruces/CodexBAvocetasSiempreSePuedeRetrocederUnoDeLosTresPlazos.lean) | Si el índice de la visita alcanza la suma de los dos plazos, se puede retroceder uno de ellos o su suma y encontrar una visita anterior. | 2 |
| [R1708](cruces/CodexBAvocetasUnPlazoFijoParaCualquierPosicionInicial.lean) | Cada bloque consecutivo de largo igual a la suma de las dos fechas contiene al menos un índice en el intervalo, sin excluir el bloque inicial. | 3 |

## La frontera exacta para dos primeros cruces

[Ver la explicación](CodexBAvocetasRazonDos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1709](cruces/CodexBAvocetasMenosDelDobleEsNecesarioYSuficiente.lean) | Con pendientes ordenadas, tener razón menor que dos equivale a que las fechas realizables vuelvan en bloques de largo fijo. | 3 |
| [R1710](cruces/CodexBAvocetasCuandoLaFechaDelPrimerCruceVuelveConTresPlazos.lean) | Para dos ramas ordenadas, la posibilidad de un solo cruce conjunto en las progresiones equivale a una razón menor que dos. En tal caso sólo tres plazos pueden separar dos fechas posibles consecutivas. | 3 |

## El menor plazo que cubre todas las ventanas

[Ver la explicación](CodexBAvocetasTechoDelRetorno.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1711](cruces/CodexBAvocetasLasTresFranjasQueDeterminanLaEspera.lean) | El intervalo de partida se corta en dos franjas no vacías y una central posiblemente vacía. Los dos puntos de corte son racionales. | 3 |
| [R1712](cruces/CodexBAvocetasCadaEsperaQueSeDaVuelveEnBloquesAcotados.lean) | Los dos plazos básicos vuelven con huecos acotados. Si la franja central tiene longitud positiva, su suma vuelve también con huecos acotados. | 4 |
| [R1713](cruces/CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza.lean) | La mayor espera se alcanza tantas veces como se quiera. Sólo es la suma si la amplitud es estrictamente menor que el producto de los factores. | 3 |
| [R1714](cruces/CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque.lean) | El período de espera máximo es el menor largo que garantiza visita en cada bloque, incluso al contar desde el primer índice. | 3 |

## Las excepciones que vuelven en ocho u once pasos

[Ver la explicación](CodexBAvocetasOchoYOnce.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1715](cruces/CodexBAvocetasLosUnicosDosRetornosDeUnaExcepcionDeUnOctavo.lean) | Los puntos donde cabe el cambio de la franja de un octavo forman una visita a la banda inferior. Hay dos retardos posibles, ocho y once. | 5 |
| [R1716](cruces/CodexBAvocetasCadaOnceSitiosHayUnaExcepcionYElPlazoEsOptimo.lean) | Cualquier bloque de once posiciones incluye una oportunidad de cambio de un octavo. Hay esperas de once y de ocho tan tarde como se quiera. | 3 |

## El plazo mínimo de la pareja

[Ver la explicación](CodexBAvocetasTechoDeLaPareja.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1717](cruces/CodexBAvocetasElPlazoMinimoDeLasFechasPosiblesParaDosRamas.lean) | El mayor de los huecos de fase es el menor largo de bloque que garantiza una fecha de cruce posible una vez alcanzado el peso del segundo prefijo. | 2 |
| [R1718](cruces/CodexBAvocetasElSiguienteCrucePosibleDeLaParejaDeCuarentaYCuatro.lean) | Para la pareja final, dos comparaciones de potencias eligen la espera de uno, dos o tres. Se alcanza el máximo tres. | 4 |

## Varios cambios independientes de la palabra máxima

[Ver la explicación](CodexBAvocetasVariosCambios.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1719](cruces/CodexBAvocetasCambiarCualquierConjuntoDePausasInteriores.lean) | Cualquier subconjunto de las pausas interiores se puede adelantar a la vez sin perder la validez de la palabra. | 3 |
| [R1720](cruces/CodexBAvocetasDosListasDeCambiosDanRestosDistintos.lean) | Cada conjunto admisible da un único resto de prefijos firmes y se recupera a partir de sus pesos. | 4 |
| [R1721](cruces/CodexBAvocetasElPrecioDeVariosCambiosEsLaSumaDeSusPrecios.lean) | Las pérdidas de los cambios interiores se suman sin términos de interacción y sin modificar el peso al final. | 3 |
| [R1722](cruces/CodexBAvocetasEnCadaPosicionDeFaseBajaSePuedeHacerUnCambio.lean) | Una fase a lo sumo igual a un medio da una pausa y acota la pérdida de cada uno de los cambios elegidos. | 3 |
| [R1723](cruces/CodexBAvocetasCadaBloqueCompletoAportaUnaPosicionDistinta.lean) | Si el plazo óptimo es B, los primeros d sitios dan al menos el cociente entero de d entre B posiciones de precio bajo. | 2 |

## El grado exacto de cada franja de pérdida

[Ver la explicación](CodexBAvocetasGrado.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1724](cruces/CodexBAvocetasDosCortesConLaMismaCotaSuperior.lean) | Se incluyen las pérdidas estrictamente menores o a lo sumo iguales al umbral. El mismo techo sirve para ambas convenciones. | 2 |
| [R1725](cruces/CodexBAvocetasUnRestoDistintoPorCadaSubconjuntoDePrecioBajo.lean) | Todos los subconjuntos de s pausas de precio individual acotado por β entre tres aportan restos distintos a la franja abierta. | 3 |
| [R1726](cruces/CodexBAvocetasUnaFranjaQueHacePosiblesTodosLosGrados.lean) | Cuando s es estrictamente menor que nueve veces la pérdida, hay un umbral racional uniforme para hacer s cambios en posiciones independientes. | 2 |
| [R1727](cruces/CodexBAvocetasCompararLosDosRecuentosConLaMismaPotencia.lean) | Las combinaciones de posiciones y la cota de los dos conjuntos tienen la misma potencia principal con constantes explícitas. | 2 |
| [R1728](cruces/CodexBAvocetasElGradoExactoDeCadaFranjaDePerdidaFija.lean) | Para s < 9ω ≤ s+1 tanto la franja abierta como la cerrada de anchura ω tienen orden exacto de grado s. | 3 |

## Cuándo vuelve el comienzo entero de la guía

[Ver la explicación](CodexBAvocetasCopiasGuia.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1729](cruces/CodexBAvocetasCuandoSeRepiteTodoElPrincipioDeLaPalabraMinima.lean) | Un tramo copia el principio de la guía si y solo si su fase inicial es la mayor de todo el tramo. | 3 |
| [R1730](cruces/CodexBAvocetasElSiguientePasoQueCambiaLaFraccionInferior.lean) | Para cada largo positivo se llega al siguiente cambio de lado inferior tras un número finito de pasos de la mediante. | 3 |
| [R1731](cruces/CodexBAvocetasLaFranjaParaCopiarUnPrefijo.lean) | El inverso del producto de las dos razones proporciona el corte de la franja. Su plazo óptimo coincide con el nuevo denominador inferior. | 3 |
| [R1732](cruces/CodexBAvocetasUnSoloIndicePermiteDescartarLaCopia.lean) | La fase superior al corte fuerza la copia y una fase menor o igual se delata al pasar la diferencia de los denominadores. | 4 |
| [R1733](cruces/CodexBAvocetasElMenorPlazoParaEncontrarElPrefijoCompleto.lean) | Cada a posiciones reaparece el prefijo entero de largo d, y ninguna longitud de ventana menor que a garantiza otra copia. | 4 |
| [R1734](cruces/CodexBAvocetasDosPlazosParaVolverACopiarTodaLaPalabra.lean) | El regreso del prefijo completo se decide con una comparación racional y las dos esperas se vuelven a producir a intervalos acotados. | 4 |

## Cuánto puede durar una excepción con origen pequeño

[Ver la explicación](CodexBAvocetasOrigenesPequenos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1735](cruces/CodexBAvocetasNingunaVueltaCortaPuedeEmpezarEnUnaCopiaSinExceso.lean) | Al copiar el principio de la guía desde una fecha sin exceso, cada prefijo local queda firme. La visita no puede regresar en ese tramo. | 4 |
| [R1736](cruces/CodexBAvocetasUnaVentanaDeMinimosNoPuedeDurarTanto.lean) | El retorno de la guía y una colisión de restos limitan la duración del peso mínimo sin necesitar acuerdo previo de los dos relojes. | 3 |
| [R1737](cruces/CodexBAvocetasCadaBloqueConUnExcesoInteriorPagaDosFichas.lean) | La posición excesiva y su vecina anterior pagan juntas al menos dos fichas. Cada bloque con una ventana completa las contiene. | 2 |
| [R1738](cruces/CodexBAvocetasElOrigenPequenoPagaPorCadaBloqueInicial.lean) | Un origen positivo suficientemente pequeño pierde estrictamente más de un noveno por cada bloque completo del tramo inicial, incluso si el largo total es mayor. | 3 |
| [R1739](cruces/CodexBAvocetasPlazosArbitrariamenteGrandesQueCuestanElDobleDelDenominador.lean) | Hay denominadores a arbitrariamente grandes en que se puede tomar L igual a a menos dos y el bloque tiene longitud exacta dos veces a. | 2 |
| [R1740](cruces/CodexBAvocetasOrigenesExponencialmenteGrandesEnUnaSucesionDeLargos.lean) | En profundidades binarias arbitrariamente grandes D, con 2D+8 sitios por cambio ya no queda ninguna clase próxima con origen positivo hasta dos elevado a D. | 3 |

## Dos bits bastan para acortar una vuelta

[Ver la explicación](CodexBAvocetasCiclosYDosBits.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1741](cruces/CodexBAvocetasLaDiferenciaEnteraAlVolverDespuesDeUnPrefijoComun.lean) | Dos puntos de igual período y peso con las primeras paridades iguales cargan toda la diferencia de cierre en los sufijos restantes. | 2 |
| [R1742](cruces/CodexBAvocetasCuantoDebeVariarElFinalDeDosPuntosPeriodicos.lean) | El margen entre las dos potencias no supera la diferencia entre los sumandos de los sufijos. Si esos finales son cortos se distinguen todos los restos. | 2 |
| [R1743](cruces/CodexBAvocetasDosUltimasParidadesNoBastanParaQueDifieranDosPuntosDelCiclo.lean) | Para un período de al menos tres, las primeras paridades hasta dos antes del cierre distinguen los puntos de igual peso. | 4 |
| [R1744](cruces/CodexBAvocetasGirarUnCicloConservaElPesoYPuedeAcortarElPeriodo.lean) | Los puntos de una vuelta conservan el peso de cierre. Dos posiciones con los mismos primeros bits hasta dos antes del final producen una vuelta más corta. | 4 |
| [R1745](cruces/CodexBAvocetasUnaVueltaDentroDeLaGuiaTerminaEnUno.lean) | Una repetición de paso k con los pesos de la guía hasta dos veces k menos tres se reduce a una vuelta de uno o dos pasos. | 3 |
| [R1746](cruces/CodexBAvocetasDosVecesLaLongitudBinariaSinHipotesisDeAcuerdo.lean) | Con un origen mayor que uno y visitas pequeñas la guía completa falla en cada ventana de dos veces L más dos posiciones. | 2 |

## Un techo explícito para cada franja y tamaño de origen

[Ver la explicación](CodexBAvocetasTechoDeLaFranja.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1747](cruces/CodexBAvocetasDesplazarUnaFichaHastaElCierreDelExceso.lean) | Se reserva una ficha hasta el fin de cada tramo con exceso. Toda arista con un extremo excesivo queda pagada. | 3 |
| [R1748](cruces/CodexBAvocetasLasParejasParesYLasImparesCobranPorSeparado.lean) | Dentro de cada bloque de dos veces L más dos aristas, las parejas de cada paridad cubren una ventana completa y cobran al menos una ficha. | 3 |
| [R1749](cruces/CodexBAvocetasElOrigenDeTodaClaseConPocosCambiosCreceExponencialmente.lean) | Sin suponer acuerdo en ningún cuadrado, todos los orígenes positivos mayores que uno pagan más de k novenos al superar el umbral de longitud para su tamaño. | 3 |

## Seis últimos largos verificados en el núcleo de Lean

[Ver la explicación](CodexBAvocetasSeisCierres.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1750](cruces/CodexBAvocetasLeerLaGuiaYLlevarElCosteConPotenciasEnteras.lean) | Un paso del atajo, una comparación y una multiplicación por tres actualizan las potencias y el gasto con enteros. | 3 |
| [R1751](cruces/CodexBAvocetasElBitSiguienteDeCadaRepresentante.lean) | Al añadir un bit al resto se actualiza su llegada sumando la potencia de tres correspondiente antes de dar el siguiente paso. | 1 |
| [R1752](cruces/CodexBAvocetasUnaDeLasDosRamasConservaAlEnteroEstudiado.lean) | El estado del origen real en el siguiente nivel se obtiene eligiendo el bit adecuado del resto actual. | 3 |
| [R1753](cruces/CodexBAvocetasUnaListaCalculableParaCadaAlturaYCadaPresupuesto.lean) | La exploración de los bits sólo prolonga orígenes firmes dentro de los límites de gasto y tamaño. Ningún candidato queda fuera. | 4 |
| [R1754](cruces/CodexBAvocetasUnPrefijoSoloControlaTodosLosLargosPosteriores.lean) | Si la pérdida es pequeña a cualquier largo posterior, al origen ya lo contiene la lista del largo fijado y del presupuesto indicado. | 2 |
| [R1755](cruces/CodexBAvocetasLosDosEnterosQueDanElMaximoDeCadaLargo.lean) | La guía da el sumando y la potencia sin buscar un origen. | 2 |
| [R1756](cruces/CodexBAvocetasComprobarLaPerdidaSinEnumerarLosOrigenesDeLaGuia.lean) | Un solo recorrido del origen y otro de la guía. | 3 |
| [R1757](cruces/CodexBAvocetasUnaPruebaFinitaDelUltimoLargo.lean) | Se comprueba el testigo, una banda de largos y la lista vacía final. | 2 |
| [R1758](cruces/CodexBAvocetasLosTresUltimosLargosA44Bits.lean) | El último largo para cada una de las tres franjas a 44 bits. | 4 |
| [R1759](cruces/CodexBAvocetasLosTresUltimosLargosA256Bits.lean) | El último largo para cada una de las tres franjas a 256 bits. | 4 |

## La familia entera vuelve a la vez

[Ver la explicación](CodexBAvocetasCopiarLaFamilia.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1760](cruces/CodexBAvocetasPonerElMismoPrincipioDelanteDeCadaPalabra.lean) | Al fijar el prefijo, se conserva todo el sufijo de paridades y se recupera su resto. | 5 |
| [R1761](cruces/CodexBAvocetasElCalendarioQueCopiaHastaElUltimoExceso.lean) | Los pesos mínimos vuelven exactamente cuando la guía completa vuelve. | 5 |
| [R1762](cruces/CodexBAvocetasLaFormulaAfinParaElPrecioDeUnSufijo.lean) | El coste de todo sufijo se multiplica por el inverso del prefijo. | 4 |
| [R1763](cruces/CodexBAvocetasLasCopiasReducenLaPerdidaDeTodaLaFamilia.lean) | Un inicio común preserva todos los excesos y ajusta todas las diferencias. | 4 |
| [R1764](cruces/CodexBAvocetasCadaListaDePerdidasVuelveConSusRepresentantesLejos.lean) | El mismo plazo óptimo rige para todos los restos a la vez. | 4 |

## El mejor comienzo para cualquier final

[Ver la explicación](CodexBAvocetasFinalPrescrito.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1765](cruces/CodexBAvocetasElPesoNecesarioParaTerminarConParidadesDadas.lean) | Al prescribir el final todos los requisitos sobre el peso previo se resumen en un máximo. | 6 |
| [R1766](cruces/CodexBAvocetasElUnicoPerfilDePesosMasBajosConFinalDado.lean) | Se deja para el final el tramo necesario de unos. | 5 |
| [R1767](cruces/CodexBAvocetasLaVisitaAnteriorPagaLaDiferenciaDeUnPeso.lean) | Si el final empieza en par, el penúltimo inverso del principio ya paga la última diferencia. | 4 |
| [R1768](cruces/CodexBAvocetasComoPaganLosUltimosDosInversosDelPrincipio.lean) | El efecto del corte se puede comparar aun si el sufijo empieza en par. | 5 |
| [R1769](cruces/CodexBAvocetasElMejorPrincipioParaCualquierFinal.lean) | Un único perfil da el mayor sumando cuando se prescriben al menos dos paridades finales. | 4 |
| [R1770](cruces/CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto.lean) | Un solo origen basta cuando se fijan las últimas paridades y el largo total. | 4 |
| [R1771](cruces/CodexBAvocetasCuantoPrincipioSePuedeReemplazarPorLaGuia.lean) | Con un tramo ajustable independiente del largo, cualquier final tiene un óptimo de principio fijo. | 4 |

## Una lista finita de todas las tablas de finales

[Ver la explicación](CodexBAvocetasTablasDeFinales.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1772](cruces/CodexBAvocetasQueHayQueLeerDelPrincipioCuandoYaSeConoceElFinal.lean) | Bastan los pesos que la guía gana dentro del último tramo. | 3 |
| [R1773](cruces/CodexBAvocetasUnaSolaEscalaParaTodasLasPerdidasDelFinal.lean) | El coste relativo de cada palabra queda fijo dentro de una misma guía local. | 3 |
| [R1774](cruces/CodexBAvocetasUnaPreguntaFinitaSobreTodosLosPrincipios.lean) | El mismo repertorio finito de finales sirve para todo largo posterior. | 1 |
| [R1775](cruces/CodexBAvocetasUnCorteRacionalPorCadaPesoQueSeVaALeer.lean) | Se escribe la guía local con comparaciones de la fase inicial. | 4 |
| [R1776](cruces/CodexBAvocetasLaParticionDeUnIntervaloPorUnConjuntoFinito.lean) | En cada celda se puede usar su extremo derecho y se puede volver con plazo acotado. | 4 |
| [R1777](cruces/CodexBAvocetasLosMismosCortesParaTodosLosFinales.lean) | Una única colección finita de fracciones funciona para todo el conjunto de finales. | 3 |
| [R1778](cruces/CodexBAvocetasTodaLaTablaDeRespuestasEsConstanteEntreCortes.lean) | Al cambiar de fase se conservan a la vez los finales posibles e imposibles. | 3 |
| [R1779](cruces/CodexBAvocetasLasTablasDeTodosLosLargosSeLeenEnUnaListaFinita.lean) | La lista exacta de tablas posibles se obtiene sin censo de los principios. | 3 |
| [R1780](cruces/CodexBAvocetasUnMismoTopeDeEsperaParaTodosLosMapasDeFinales.lean) | Hay un único plazo finito dentro del que se ven todos los mapas posibles, incluyendo sus ausencias. | 3 |
| [R1781](cruces/CodexBAvocetasTodosLosAciertosDelPrincipioReaparecenJuntos.lean) | Hasta los finales permitidos antes de la franja regular reaparecen con espera acotada. | 3 |
| [R1782](cruces/CodexBAvocetasUnTestFinitoParaCualquierListaDeFinalesPedidos.lean) | Se permite exigir todos los finales a la vez o estudiar condiciones que incluyan ausencias. | 3 |

## Cuántos bits libres necesita un final arbitrariamente largo

[Ver la explicación](CodexBAvocetasMargenDeLosFinales.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1783](cruces/CodexBAvocetasElGastoAcumuladoEnTodoIntervaloSinEmpate.lean) | Tras las dos primeras fichas, cada paso sin empate cuesta una o dos más. | 4 |
| [R1784](cruces/CodexBAvocetasLaDistanciaParaEncontrarUnEmpateSoloDependeDelPresupuesto.lean) | Todo intervalo interior suficientemente largo tiene una coincidencia de peso con la guía. | 3 |
| [R1785](cruces/CodexBAvocetasSustituirTodoElPasadoHastaUnEmpate.lean) | Al rehacer hasta el empate, se conservan los bits que le siguen y todos los costes posteriores mejoran en la misma cantidad. | 3 |
| [R1786](cruces/CodexBAvocetasUnSoloCambioDePrincipioSirveParaTodosLosPlazosSiguientes.lean) | Se pueden preservar a la vez las condiciones de todos los finales a partir del corte. | 3 |
| [R1787](cruces/CodexBAvocetasUnaMemoriaDeAjusteQueNoCreceConElFinal.lean) | Para un presupuesto fijo el número de bits libres antes de mirar el final se puede fijar de una vez. | 3 |

## Las tablas también se repiten en bloques

[Ver la explicación](CodexBAvocetasBloquesDeTablas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1788](cruces/CodexBAvocetasMoverTodosLosCortesAUnaFechaAnterior.lean) | Para adelantar j posiciones la pregunta basta una división por corte y un corte en la vuelta. | 3 |
| [R1789](cruces/CodexBAvocetasCualquierListaDeFechasPideSoloUnNumeroLinealDeCortes.lean) | Un número lineal de cortes basta para ver patrones de mapas de todas las longitudes. | 2 |
| [R1790](cruces/CodexBAvocetasUnaListaExactaDeBloquesQueContieneTambienLasAusencias.lean) | Cualquier bloque de mapas vuelve en tramos de longitud acotada y se obtiene una lista exacta. | 4 |
| [R1791](cruces/CodexBAvocetasElMenorPlazoParaVerUnaPropiedadDeLaTabla.lean) | Una cobertura por intervalos decide cada plazo, y todo fallo se repite arbitrariamente lejos. | 5 |
| [R1792](cruces/CodexBAvocetasLaLeyDeLosMapasYLaDeCualquierGrupoDeObservaciones.lean) | Coberturas simultáneas de presupuestos distintos se comprueban sobre un mismo conjunto de cortes. | 2 |

## Todos los desvíos hasta dos novenos

[Ver la explicación](CodexBAvocetasDosNovenos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1793](cruces/CodexBAvocetasMedirUnaPerdidaPorElInteriorYPorElUltimoPaso.lean) | En la franja de dos novenos la suma de los cobros no supera ocho. | 3 |
| [R1794](cruces/CodexBAvocetasLosTresPreciosDelUltimoPaso.lean) | El último peso y la última paridad determinan la parte final del gasto. | 6 |
| [R1795](cruces/CodexBAvocetasLaFaseDeLasTresPosicionesSiguientes.lean) | Tras una pausa la guía avanza y el tercer paso decide de qué lado de tres octavos se partió. | 6 |
| [R1796](cruces/CodexBAvocetasUnSoloTramoDeExcesoEnElInterior.lean) | El segundo desvío interior, si existe, sigue inmediatamente al primero. | 4 |
| [R1797](cruces/CodexBAvocetasLosDosPerfilesInterioresAdmisibles.lean) | Una o dos posiciones interiores suben una unidad y las demás se conservan. | 3 |
| [R1798](cruces/CodexBAvocetasLasTerminacionesSinExcesosInteriores.lean) | Si el peso anterior es el mínimo se permiten diez y once, junto a cero uno en las pausas. | 3 |
| [R1799](cruces/CodexBAvocetasCuandoPuedeAcabarEnParDespuesDeUnSoloDesvio.lean) | El último paso par sólo cabe al tocar la última pareja y con fase a lo sumo dos quintos. | 3 |
| [R1800](cruces/CodexBAvocetasLosDosQuintosDecidenElSegundoDesvio.lean) | Justo entre tres octavos y dos quintos se puede retrasar una posición la recuperación. | 3 |

## Siete tablas bastan para todos los largos

[Ver la explicación](CodexBAvocetasSieteTablas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1801](cruces/CodexBAvocetasDosPuntosQueNuncaSeAlcanzanEntreSi.lean) | Las órbitas de los extremos 1 y 4/5 son disjuntas y no vuelven al inicio. | 5 |
| [R1802](cruces/CodexBAvocetasDosCortesNuevosEnCadaPaso.lean) | Cada paso de la partición de fases añade dos extremos genuinos. | 8 |
| [R1803](cruces/CodexBAvocetasUnaLetraSeparaLosDosCortesQueSeAnaden.lean) | Los tres símbolos separan los dos cortes nuevos y el resto se lee un paso después. | 5 |
| [R1804](cruces/CodexBAvocetasLasLetrasIdentificanCadaCeldaDeLaParticion.lean) | Una palabra de h letras describe una celda entera. Cada celda aparece con espera acotada. | 5 |
| [R1805](cruces/CodexBAvocetasLaCuentaDeLasPalabrasDesdeCualquierFecha.lean) | Una observación que distingue exactamente las claves de largo h toma 2h+1 valores desde cualquier fecha. | 3 |
| [R1806](cruces/CodexBAvocetasUnaPausaYLaClaveDelTramoSiguiente.lean) | Para empezar al ras basta la primera pausa y después las letras de toda la clave. | 5 |
| [R1807](cruces/CodexBAvocetasTransportarLosPesosEntreDosGuias.lean) | Los pesos relativos, las paridades y los restos se transportan entre dos guías con la misma lectura. | 5 |
| [R1808](cruces/CodexBAvocetasDesplazarElUnicoTramoDeExceso.lean) | Las tres formas del perfil interior se trasladan al mismo desplazamiento de la nueva guía. | 5 |
| [R1809](cruces/CodexBAvocetasLaLecturaConservaLaPerdidaAdmisible.lean) | Bajo la misma lectura, una cola que empieza al ras se copia preservando la admisión a dos novenos. | 2 |
| [R1810](cruces/CodexBAvocetasLaUnicaExcepcionQueVieneDelPasoAnterior.lean) | Si no hay empate en las dos fechas iniciales, el cambio largo anterior es forzoso y se reconoce por dos avances. | 4 |
| [R1811](cruces/CodexBAvocetasLaClaveBastaParaCopiarTodaLaTabla.lean) | Cada clave de h letras determina todos los restos de largo h a dos novenos, incluso cuando el exceso viene del paso anterior. | 2 |
| [R1812](cruces/CodexBAvocetasLeerEnElNucleoLaTablaDeTresPasos.lean) | Para el largo tres bastan treinta y dos candidatos. Se comprueban tanto las admisiones como las exclusiones. | 2 |
| [R1813](cruces/CodexBAvocetasSieteEjemplosQueSeparanLasSietePalabras.lean) | Las siete tablas de tres pasos se distinguen y no queda ningún código sin muestra. | 5 |
| [R1814](cruces/CodexBAvocetasUnInicioParEnLasDosPrimerasSituaciones.lean) | Si hay una pausa en cualquiera de las dos fechas, el final puede empezar por un par. | 3 |
| [R1815](cruces/CodexBAvocetasConstruirElDesvioQueComienzaAntes.lean) | La banda de dos quintos permite cambiar 011 por 110 y volver a la guía en las posiciones siguientes. | 2 |
| [R1816](cruces/CodexBAvocetasLaPresenciaDeUnRestoParLeeElCorteDeCuatroQuintos.lean) | Para cualquier largo de al menos dos pasos, la existencia de un resto par indica exactamente qué lado de cuatro quintos se ocupa. | 3 |
| [R1817](cruces/CodexBAvocetasQuitarElPrimerBitSinPerderNingunaOpcion.lean) | Aplicar el atajo a cada resto y reducir el módulo produce exactamente la siguiente tabla un paso más corta. | 3 |
| [R1818](cruces/CodexBAvocetasCadaTablaPermiteRecuperarSuClave.lean) | La clave equivale a la tabla para todo largo desde tres. La cuenta exacta es dos veces el largo más uno. | 5 |
| [R1819](cruces/CodexBAvocetasElNumeroExactoDeBloquesDeCualquierLargo.lean) | Un bloque de H tablas se distingue igual que una sola tabla de h+H-1 pasos. Bastan ventanas de tres. | 5 |
| [R1820](cruces/CodexBAvocetasTodaLaListaVuelvePeroSinPeriodoComun.lean) | Todos los bloques regresan con plazo común, pero ningún periodo positivo gobierna la sucesión de tablas a partir de una fecha. | 4 |

## El plazo mínimo para ver todos los bloques

[Ver la explicación](CodexBAvocetasPlazosDeLasSiete.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1821](cruces/CodexBAvocetasCompararCadaCorteSoloConLosDosPrimeros.lean) | Si cada extremo se separa de los dos iniciales por el factor indicado, cualquier pareja de extremos se separa por ese mismo factor. | 4 |
| [R1822](cruces/CodexBAvocetasElPlazoParaVisitarTodasLasCeldas.lean) | La separación común garantiza una visita en cada ventana al código de cualquier fecha pedida. | 3 |
| [R1823](cruces/CodexBAvocetasLaParejaQueImpideReducirElPlazo.lean) | Dos extremos cualesquiera dan una cota inferior. Si alcanzan la separación común, el plazo es exacto incluso tras omitir un inicio arbitrario. | 3 |
| [R1824](cruces/CodexBAvocetasUnaPruebaDeLosPlazosParaUnIntervaloDeLargos.lean) | Para un intervalo de largos se certifican los dos extremos y se transporta la misma respuesta a todos los intermedios. | 5 |
| [R1825](cruces/CodexBAvocetasPlazosExactosDeDosASetentaYUnPasos.lean) | Cuatro intervalos de largos certificados por cálculo racional en el núcleo. | 4 |
| [R1826](cruces/CodexBAvocetasPlazosEntreSetentaYDosYMilCincuentaYTresPasos.lean) | Los siguientes tres saltos ya requieren comparar potencias con decenas de miles de bits. | 3 |
| [R1827](cruces/CodexBAvocetasElPlazoDeVeinticincoMilSetecientosOchentaYUnPasos.lean) | Desde 1054 hasta 1610 el plazo es 25781. También vale para los bloques que cubren esos largos. | 2 |
| [R1828](cruces/CodexBAvocetasUnaRecetaExactaParaElPlazoDeCadaLargo.lean) | El menor cociente contra uno de los bordes fijos da un certificado del plazo exacto a cualquier largo. | 2 |
| [R1829](cruces/CodexBAvocetasElPlazoExactoDeCualquierBloqueDeTablas.lean) | Se reduce el plazo exacto para todos los bloques al de una tabla de mayor largo, con certificado de minimalidad. | 3 |

## La pérdida de un prefijo controla el acuerdo de los dos relojes

[Ver la explicación](CodexBAvocetasAcuerdoDeLaFranja.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1830](cruces/CodexBAvocetasPasarDelCosteDelPrefijoALosDosRelojes.lean) | Un presupuesto cumplido por un solo prefijo certifica el acuerdo de todos los rectángulos de un cuadrado para ese origen y los mayores. | 4 |
| [R1831](cruces/CodexBAvocetasUnPlazoExponencialYUnaFranjaQueTambienPuedeCrecer.lean) | Supuesto Rhin, el acuerdo cubre hasta dos elevado a m desde k por (30m+4) pasos interiores a pérdida k/9. | 5 |
| [R1832](cruces/CodexBAvocetasDosNovenosHastaElMismoLargoOUnPlazoMayor.lean) | A partir de 52 pasos se llega a 301993 sin censos externos. Con Rhin se cubre además el largo entero, sin límite superior. | 6 |
| [R1833](cruces/CodexBAvocetasNingunaInversionEnLaPrimeraCaja.lean) | El control de posibles inversiones sólo mira rivales a distancia d/3 y plazos por debajo del borde. | 2 |
| [R1834](cruces/CodexBAvocetasTodosLosOrigenesQuedanCubiertosHastaDocePasos.lean) | Se excluyen las inversiones de pendientes hasta doce pasos y se certifican dos bordes contiguos. | 4 |
| [R1835](cruces/CodexBAvocetasDosControlesFinitosParaLosOrigenesCortos.lean) | Se controlan todos los largos de 13 a 51 con dos filtros de prefijos, sin presupuestos de cálculo externos. | 4 |
| [R1836](cruces/CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen.lean) | Acuerdo y periodicidad de encuentros reales en la franja, sin hipótesis hasta 301993 y con Rhin para todos los largos. | 7 |

## Una prueba por cada doce pasos del primer rival

[Ver la explicación](CodexBAvocetasPrimerRival.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1837](cruces/CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno.lean) | Antes de llegar por primera vez al destino, el rival no repite visitas y desde su primer paso queda por encima del umbral. | 7 |
| [R1838](cruces/CodexBAvocetasOrdenarLasVisitasParaAcotarElCoste.lean) | Al multiplicar las correcciones de valores distintos no menores que x, cada valor añade a lo sumo un tercio al producto inicial x. | 3 |
| [R1839](cruces/CodexBAvocetasUnTercioPorCadaVisitaImparDelPrimerRival.lean) | El coste del primer rival está acotado por un tercio de su peso sin suponer firmeza de sus prefijos. | 4 |
| [R1840](cruces/CodexBAvocetasUnSoloPesoParaElRivalMasRapido.lean) | Con un reloj que no supera el origen, el peso del primer rival se lee con un logaritmo entero del destino. | 3 |
| [R1841](cruces/CodexBAvocetasUnIndicePorCadaDocePasosDelPrimerSocio.lean) | Desde cualquier destino, el primer reloj de un rival inferior sólo exige probar k dividido por doce más un origen. | 3 |
| [R1842](cruces/CodexBAvocetasDecidirTodasLasEsquinasConLasListasCortas.lean) | Para cada destino basta conservar el rival de menor fecha. Las listas cortas deciden todos los rectángulos y las esquinas. | 3 |

## Una cota sublineal por los primeros bits

[Ver la explicación](CodexBAvocetasBitsDelPrimerRival.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1843](cruces/CodexBAvocetasCadaPrefijoDelRivalLlegaPrimero.lean) | Cada prefijo del primer rival también es primero. El peso de cada prefijo corto lo incluye entre las firmas difíciles. | 4 |
| [R1844](cruces/CodexBAvocetasUnaSolaPosicionPorCadaFirmaDelRival.lean) | Los residuos de los primeros bits bastan para reconstruir el origen del primer rival a partir del extremo superior. | 3 |
| [R1845](cruces/CodexBAvocetasElNumeroSublinealDeRivales.lean) | El número de candidatos de la intersección se acota tanto por la lista de doce pasos como por una potencia menor que uno del radio. | 4 |
| [R1846](cruces/CodexBAvocetasLosDosRelojesConLosPrimerosBits.lean) | Para cualquier par de plazos se preservan todas las respuestas y todas las esquinas consultando sólo los rivales del sondeo. | 3 |

## Reducir el período de los dos relojes

[Ver la explicación](CodexBAvocetasPeriodoCorto.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1847](cruces/CodexBAvocetasElPrimerRivalDeLaComparacion.lean) | Si se gana la comparación por primera vez a una hora positiva, la pendiente del rival es a lo sumo tres medios de la del origen. | 4 |
| [R1848](cruces/CodexBAvocetasSoloCuentanLosTritosDelRetraso.lean) | Con un retraso máximo g del socio basta reservar el logaritmo entero en base tres de tres medios por dos elevado a g. | 4 |
| [R1849](cruces/CodexBAvocetasCopiarSoloElPrimerTestigoDeLaComparacion.lean) | En una fecha propia fija y con plazos dados, los tritos que puede gastar un primer testigo bastan para copiar también la ausencia. | 4 |
| [R1850](cruces/CodexBAvocetasElPeriodoReducidoDeLosDosRelojes.lean) | El período de cada rectángulo y de todas sus esquinas se reduce a dos elevado a D por tres elevado a los tritos del plazo rival. | 5 |
| [R1851](cruces/CodexBAvocetasElAcuerdoEnUnDestinoPrescrito.lean) | La comparación decide la llegada a un destino de fecha propia fija si el prefijo es firme o el rival dispone de al menos esa fecha menos uno. | 4 |
| [R1852](cruces/CodexBAvocetasCuandoDesaparecenTodosLosTritos.lean) | Si el rival no dispone de más horas, basta un período binario bajo el acuerdo local. Se incluyen el reloj igual y el adelanto estricto. | 4 |
| [R1853](cruces/CodexBAvocetasUnPeriodoEntreLaMitadYLosTresMedios.lean) | Para los dos plazos la magnitud del período suficiente siempre está entre la mitad y los tres medios de dos elevado a la suma de ambos. | 4 |
| [R1854](cruces/CodexBAvocetasElPeriodoCortoEnLasVentanasDeAcuerdo.lean) | El período reducido sirve para toda ventana de acuerdo, en particular para dos novenos y bajo las premisas de los ocho millones de pasos. | 4 |

## Un calendario para los dos lados del reloj

[Ver la explicación](CodexBAvocetasHorasActivas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1855](cruces/CodexBAvocetasElRelojDeLasDiferenciasAdmisibles.lean) | La fecha activa es la que coloca la primera potencia de tres suficiente a menos de tres medios de la potencia de dos, incluido el extremo. | 5 |
| [R1856](cruces/CodexBAvocetasSiElRivalLlegaDespuesLaDiferenciaEstaActiva.lean) | Cuando la hora rival es mayor, la diferencia pertenece al calendario activo y el peso aumenta en la cantidad exacta que predice la guía. | 2 |
| [R1857](cruces/CodexBAvocetasSiLlegaAntesSeLeeLaDiferenciaMasUno.lean) | Para una llegada rival positiva anterior a la propia, la diferencia más uno está activa y la fecha de diferencia tiene fase a lo sumo un medio. | 2 |
| [R1858](cruces/CodexBAvocetasUnSoloCalendarioParaLasDosFechasDeUnaEsquina.lean) | Si hay acuerdo en el rectángulo, cada esquina fuera de los ejes usa el mismo calendario, según la diferencia o la diferencia más uno. | 4 |
| [R1859](cruces/CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir.lean) | Las diferencias activas después del uno son exactamente las pausas de la guía desplazadas un paso. Ningún hueco positivo admite ambas orientaciones. | 5 |
| [R1860](cruces/CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos.lean) | La última diferencia activa del presupuesto fija la reserva de tritos. Para hallarla basta mirar a lo sumo tres posiciones. | 6 |
| [R1861](cruces/CodexBAvocetasQuitarElUltimoTritoCuandoLaHoraNoEsPosible.lean) | El período común se ajusta a la última fecha activa sin perder ninguna esquina ni la prueba en fechas fijas. | 5 |

## Una base para todas las primeras horas

[Ver la explicación](CodexBAvocetasDestinoSinRival.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1862](cruces/CodexBAvocetasElPrimerRivalDelPropioDestino.lean) | Para llegar a la fecha cero se compara con uno. Un origen mayor que K por dos elevado a K permite decidir por pendientes todos sus plazos hasta K. | 5 |
| [R1863](cruces/CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva.lean) | Una preimagen de i pasos con el peso adecuado fabrica una llegada en i más uno al cambiar el siguiente trito del destino. | 4 |
| [R1864](cruces/CodexBAvocetasElMismoDestinoCertificaTodasLasHorasActivas.lean) | Un destino sin rival y una rama inversa por cada hora activa bastan para estrenar todas las horas activas al variar sólo el trito correspondiente. | 4 |
| [R1865](cruces/CodexBAvocetasUnCambioEnElUltimoDigitoObligaAlPeriodo.lean) | Si una respuesta tiene período potencia de un primo y cambia al tocar sólo el último dígito, esa potencia divide cualquier período eventual. | 5 |
| [R1866](cruces/CodexBAvocetasElPeriodoMinimoParaLaFechaPropiaCero.lean) | Un destino que cumple la prueba de la rama inversa fija el menor período eventual de cada pregunta en la fecha propia cero hasta ese horizonte. | 5 |

## Necesidad de los bits y los tritos del período común

[Ver la explicación](CodexBAvocetasPeriodoMinimoComun.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1867](cruces/CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores.lean) | En cualquier par de presupuestos hay un período común eventual. Una base sin rival hasta el plazo del socio certifica toda su parte ternaria. | 4 |
| [R1868](cruces/CodexBAvocetasCuandoLaUltimaFechaPuedeSerUnDescenso.lean) | Si la guía suma un impar en la fecha D, dos orígenes hermanos discrepan sobre la existencia de un descenso hasta D y obligan a conservar todos los bits. | 4 |
| [R1869](cruces/CodexBAvocetasUsarSoloLosMultiplosDeTresParaExigirUnBit.lean) | Cualquier perfil posible se realiza en un múltiplo de tres. Dos perfiles con igual prefijo que discrepen a un paso del socio obligan a conservar el último bit. | 5 |
| [R1870](cruces/CodexBAvocetasGanarConUnSoloPasoDesdeUnMenor.lean) | Un rival de un paso no puede llegar pronto a una ruta de pendiente superior a tres medios. Sí puede hacerlo en un destino dos módulo tres por debajo de esa pendiente. | 4 |
| [R1871](cruces/CodexBAvocetasDosTerminacionesParaExigirElUltimoBit.lean) | Un prefijo con todos los impares al principio admite las terminaciones cien y ciento uno. La primera produce un destino dos módulo tres. | 3 |
| [R1872](cruces/CodexBAvocetasDistinguirUnBitConUnSoloPasoDelRival.lean) | Si la guía acaba en pausa desde seis pasos, dos múltiplos de tres con el mismo prefijo discrepan para el plazo rival uno. Todo período común necesita los D bits. | 5 |
| [R1873](cruces/CodexBAvocetasElPeriodoMinimoDeLosDosRelojes.lean) | Salvo el tercer plazo propio y con al menos un paso del rival, una sola base hasta H determina el período mínimo común para cualquier plazo propio y todo plazo rival hasta H. | 3 |

## El tercer bit y la fórmula completa

[Ver la explicación](CodexBAvocetasTercerBit.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1874](cruces/CodexBAvocetasLasDosBasesQueSeSeparanAlPasoVeintidos.lean) | Los dos primeros bits y los catorce tritos coinciden. Con tres pasos propios y veintidós del socio las respuestas difieren. | 4 |
| [R1875](cruces/CodexBAvocetasDesdeVeintidosSeNecesitaElTercerBit.lean) | Todo período eventual común con tres pasos propios y al menos veintidós pasos rivales es divisible por ocho. | 2 |
| [R1876](cruces/CodexBAvocetasLaRamaRivalEnLosUltimosTresImpares.lean) | Un control inverso de tres impares demuestra que no se llega a dos veces menos uno módulo veintisiete con sólo cinco pares junto a esos impares. | 2 |
| [R1877](cruces/CodexBAvocetasSeNecesitanSietePasosParesParaEntrarPorElOtroLado.lean) | Para alcanzar un entero congruente con menos uno módulo veintisiete desde un último paso par, tres impares exigen siete pares. Una pendiente de veintisiete octavos los excluye hasta veintiuno. | 3 |
| [R1878](cruces/CodexBAvocetasUnaUltimaParidadComunSePuedeQuitar.lean) | Si los dos viajeros dan el último paso desde la misma paridad, la comparación y el desempate ya se resolvían una hora antes en ambos relojes. | 3 |
| [R1879](cruces/CodexBAvocetasHastaVeintiunoElTercerPasoNoSumaNada.lean) | A plazo rival no mayor que veintiuno, la comparación por pendientes da en tres pasos propios la misma respuesta que en dos, sin hipótesis sobre el origen. | 3 |
| [R1880](cruces/CodexBAvocetasUnPasoFinalQueNoCambiaElDescenso.lean) | Si el rival tiene plazo cero y la guía hace pausa al final, el último paso propio no puede aportar una respuesta distinta. | 5 |
| [R1881](cruces/CodexBAvocetasLaFormulaCompletaDelPeriodoDeLosDosRelojes.lean) | Se fijan los bits necesarios para cualquier pareja de plazos. Si se dispone de la base inversa hasta K, la fórmula del período mínimo eventual común es exacta sin excepciones. | 3 |

## La rama inversa y los plazos que daría un primer atajo

[Ver la explicación](CodexBAvocetasRamaInversa.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1882](cruces/CodexBAvocetasLaGuiaLeidaHaciaAtras.lean) | Los pesos máximos que no superan a la potencia de dos se pueden realizar todos a la vez al leer una trayectoria desde el destino. | 5 |
| [R1883](cruces/CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas.lean) | El extremo de la trayectoria admite a su vez todas las ramas más cortas y cubre la segunda mitad del certificado de los tritos. | 5 |
| [R1884](cruces/CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte.lean) | Todos los extremos para el mismo largo comparten un resto ternario. Una sola respuesta por horizonte decide si todos certifican o todos admiten un rival por pendiente. | 4 |
| [R1885](cruces/CodexBAvocetasUnaSolaFronteraParaLaPruebaInversa.lean) | Si en la rama inversa canónica aparece un rival, vuelve para todos los largos posteriores. Mientras no aparezca, los períodos mínimos quedan fijados para todos los plazos propios. | 5 |
| [R1886](cruces/CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa.lean) | Cuando la fase de la fecha supera a las de las primeras L fechas, los últimos L pasos con pesos mínimos reproducen la rama inversa canónica. | 4 |
| [R1887](cruces/CodexBAvocetasUnAtajoDeLaRamaInversaObligaAUnEncuentro.lean) | Si la rama inversa admite un rival en H, cualquier ventana de H más uno con pesos mínimos que acabe sobre las primeras fases obliga a ganar por pendiente. | 3 |
| [R1888](cruces/CodexBAvocetasTodaLaRamaPuedeLeerseEnUnaVentanaAcotada.lean) | Para cada largo hay un límite uniforme de espera que deja la ventana completa tras el punto de partida y termina sobre todas las fases de ese largo. | 3 |
| [R1889](cruces/CodexBAvocetasUnBloqueLibreDePosicionesDefectuosas.lean) | Con pérdida de a lo sumo k novenos, de los primeros dos k más un bloques disjuntos queda al menos uno sin desperfectos de peso. | 3 |
| [R1890](cruces/CodexBAvocetasUnPlazoUniformeSiFallaElCertificado.lean) | Si la rama inversa admite un rival en H, todo presupuesto de pérdida tiene un largo y dos plazos uniformes que garantizan encuentros reales. | 2 |

## Un adelanto equivale a un atajo

[Ver la explicación](CodexBAvocetasUnSoloAdelanto.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1891](cruces/CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita.lean) | O se certifican simultáneamente todos los períodos mínimos o un mismo reloj del rival sirve para cualquier pérdida acotada con largo suficiente. | 3 |
| [R1892](cruces/CodexBAvocetasLlevarUnaReunionHastaLaProximaFaseRecord.lean) | Una reunión por comparación en una fecha anterior se prolonga sin cambiar la diferencia de los relojes. Hay fechas récord arbitrariamente altas. | 4 |
| [R1893](cruces/CodexBAvocetasUnAdelantoDeLaGuiaValeParaTodasSusCopias.lean) | La pregunta de si alguien gana antes por pendiente tiene la misma respuesta en todas las copias de la guía. Si gana, adelanta dos pasos o más. | 4 |
| [R1894](cruces/CodexBAvocetasElAtajoEquivaleAGanarAntesEnLaGuia.lean) | La primera llegada por pendiente en la rama inversa existe exactamente cuando algún prefijo mínimo admite un rival con reloj estrictamente menor. | 4 |
| [R1895](cruces/CodexBAvocetasUnPrimerRivalDeLaGuiaNoPuedeEmpatarElReloj.lean) | La guía no se puede vencer por desempate del origen a reloj igual. Todos los prefijos del rival más temprano son firmes. | 3 |
| [R1896](cruces/CodexBAvocetasTodaLaGuiaOUnSoloAtajo.lean) | Sin atajo todas las copias suficientemente altas de la guía carecen de reunión en su fecha con un reloj rival a lo sumo igual. Un solo adelanto invierte el resultado. | 4 |

## Dos controles de la rama inversa a 65 536

[Ver la explicación](CodexBAvocetasCribaDeLaRama.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1897](cruces/CodexBAvocetasElPesoEnTodosLosCortesDelPrimerRival.lean) | En una primera llegada por pendiente al propio origen, todo sufijo propio de largo positivo se mantiene estrictamente por debajo del peso mínimo. | 4 |
| [R1898](cruces/CodexBAvocetasUnaPruebaPorBitsDeLaAusenciaDeAtajo.lean) | Sobre un extremo suficientemente alto, para detectar un atajo basta recorrer las horas activas y los candidatos que cumplen todas las cotas de peso. | 4 |

## Los récords y la guía sin adelanto

[Ver la explicación](CodexBAvocetasGuiaSinAdelanto.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1899](cruces/CodexBAvocetasElExtremoDeLaDerechaEsUnaFaseRecord.lean) | Dos fracciones consecutivas que encierran la razón de logaritmos certifican una fase estrictamente más alta que todas las fases positivas anteriores. | 4 |
| [R1900](cruces/CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos.lean) | Toda trayectoria de peso mínimo en cada prefijo satisface el umbral de dos novenos. La condición local de orden vale hasta 301993, y sin límite bajo Rhin. | 5 |
| [R1901](cruces/CodexBAvocetasUnSoloCertificadoImpideTodosLosAdelantosHastaUnRecord.lean) | Un extremo sin rival hasta D menos dos, con D una fecha récord, impide los adelantos y los empates ganadores en todas las guías de largo hasta D. | 3 |
| [R1902](cruces/CodexBAvocetasLaGuiaSinRivalTempranoHastaCincuentaMilQuinientosOcho.lean) | Un certificado inverso de 50506 pasos basta para excluir cualquier socio con reloj a lo sumo igual al propio en toda guía hasta 50508. Se certifica también el salto a 176251. | 6 |

## El atajo equivale a una distancia cuatro módulo seis

[Ver la explicación](CodexBAvocetasCuatroModuloSeis.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1903](cruces/CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil.lean) | La fase de la rama inversa tras dos pasos está entre uno incluido y tres medios excluido. Cada peso queda fijado por la fase. | 4 |
| [R1904](cruces/CodexBAvocetasDosPasosFijanElRestoDeLaGuia.lean) | Antes del perfil de largo L hay un paso impar y uno par. Su resultado tiene resto uno módulo tres. | 3 |
| [R1905](cruces/CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales.lean) | Una primera llegada pierde el primer paso impar. Queda una reunión de igual reloj y peso en la que todos los pesos parciales del rival son al menos los del perfil. | 4 |
| [R1906](cruces/CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis.lean) | La suma de las diferencias de inversas es cuatro veces la distancia. El rival tras el primer paso está más arriba y su separación es cuatro módulo seis. | 5 |
| [R1907](cruces/CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino.lean) | Hasta H basta excluir las distancias cuatro módulo seis con ocho veces la distancia a lo sumo tres veces (H menos uno). La prueba vale en todas las fases. | 3 |
| [R1908](cruces/CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio.lean) | El extremo derecho está excluido. Un perfil de cualquier fase del intervalo se reproduce en largos arbitrariamente altos de la rama inversa. | 5 |
| [R1909](cruces/CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto.lean) | A igual peso final y mismo largo, la reunión de dos orígenes separados por j depende sólo de sus bits bajos y se prolonga a cualquier fecha mayor. | 4 |
| [R1910](cruces/CodexBAvocetasUnaSolaDistanciaAdmisibleDecideTodosLosHorizontesGrandes.lean) | La existencia de un atajo equivale a una reunión de igual peso y reloj en la franja de fases con separación cuatro módulo seis. | 3 |

## Un problema finito a cada distancia

[Ver la explicación](CodexBAvocetasUnaDistancia.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1911](cruces/CodexBAvocetasElSaldoDelEncuentroBajaEnCadaDesvio.lean) | La suma acumulada de diferencias es creciente en sentido débil hasta el encuentro. Cada posición con pesos distintos gasta más de dos novenos. | 4 |
| [R1912](cruces/CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso.lean) | En todo prefijo que puede cerrar, el rival alcanza al menos la visita multiplicada por tres a la diferencia de pesos, más media unidad por cada unidad de exceso del factor. | 4 |
| [R1913](cruces/CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia.lean) | Mientras los pesos empatan la distancia es menor que tres veces la inicial. Si el empate dura B pasos esa distancia es múltiplo de dos elevado a B. | 4 |
| [R1914](cruces/CodexBAvocetasCadaBloqueSinReunionConsumeMasDeDosNovenos.lean) | Se acota el largo hasta la primera reunión a peso igual con una expresión que sólo depende de la distancia de entrada. | 4 |
| [R1915](cruces/CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos.lean) | Para una distancia fija se puede elegir la primera reunión, el origen en un bloque binario y la fase entre las inversas de sus visitas. | 5 |

## La comparación real mediante los sufijos

[Ver la explicación](CodexBAvocetasUnaUnidad.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1916](cruces/CodexBAvocetasUnaSolaUnidadEnLasDosParidades.lean) | Con la variable dos veces la visita más uno, cada paso añade la misma unidad antes de dividir por dos. Se comparan dos llegadas por el peso de todos sus sufijos propios. | 6 |
| [R1917](cruces/CodexBAvocetasSiNingunSufijoPesaMasGanaElRelojCompleto.lean) | Si un menor llega y no ha usado más impares en ningún sufijo propio, su pendiente es estrictamente mayor que la del origen. La comparación incluye el reloj cero. | 3 |
| [R1918](cruces/CodexBAvocetasSiLosPrefijosNoTriplicanHayUnRivalDePendienteMayor.lean) | Sin cota sobre los relojes ni el origen, con plazo rival a lo sumo el propio, una reunión desde un menor fuerza una llegada de pendiente mayor si los prefijos propios no llegan a triplicar. | 4 |
| [R1919](cruces/CodexBAvocetasLaGuiaNoNecesitaUnBordeParaExcluirAlRival.lean) | La ausencia de atajo equivale a la ausencia de encuentros reales desde un menor con reloj a lo sumo igual para toda guía, sin condición de altura ni de separación de potencias. | 4 |

## Un plazo rival para todas las guías

[Ver la explicación](CodexBAvocetasRelojDelRival.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1920](cruces/CodexBAvocetasLaFaseQueQuedaDespuesDeUnaPausa.lean) | Si el rival usa L+1 pasos, la visita de la guía que inicia el tramo de L pasos tiene resto uno módulo tres y pertenece a la franja. | 5 |
| [R1921](cruces/CodexBAvocetasTodoPrimerAdelantoSeRecortaDespuesDelPasoImpar.lean) | Frente a la guía, todo sufijo propio del primer rival tiene a lo sumo el peso del sufijo correspondiente. Al quitar el primer paso quedan pesos finales iguales. | 5 |
| [R1922](cruces/CodexBAvocetasLosPasosDelRivalDanElLargoExactoDeLaPruebaPorDistancia.lean) | Un encuentro real de una guía en fecha d obliga a una reunión de igual peso y distancia cuatro módulo seis con menos pasos que el rival si éste no tarda más que d. | 4 |
| [R1923](cruces/CodexBAvocetasSinAcotarElLargoDeLaGuia.lean) | La misma lista finita de distancias excluye al rival en todas las guías de cualquier largo, siempre que el reloj rival no supere el propio y esté bajo el horizonte derivado de la lista. | 5 |
| [R1924](cruces/CodexBAvocetasTodoPerfilAdmisibleVuelveEnLaGuiaDirecta.lean) | Cada tramo de la franja se realiza después de una pausa en la guía de peso mínimo, con separación acotada entre las fechas posibles. | 2 |
| [R1925](cruces/CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado.lean) | Para saber si existe un adelanto de reloj a lo sumo H en cualquier guía basta mirar perfiles de largo menor que H. Toda respuesta afirmativa se reproduce con huecos acotados entre largos. | 3 |

## Dos millones de distancias, 32 000 011 pasos rivales

[Ver la explicación](CodexBAvocetasFasesPorDistancia.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1926](cruces/CodexBAvocetasTreintaYDosMillonesDePasosDelRival.lean) | Descartar los dos millones de distancias hasta 11999998 implica la protección de todas las guías frente a 32000011 pasos rivales y el período mínimo común hasta ese horizonte. | 3 |

## Restar el bloque del retraso

[Ver la explicación](CodexBAvocetasRestarElBloque.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1927](cruces/CodexBAvocetasElPrimerRivalTardioSeMideAlAcabarElRetraso.lean) | El principio de comparación de sufijos también acota las visitas de un primer rival con reloj más largo. Al terminar la ventaja inicial de pasos, está al menos en el origen multiplicado por el exceso de peso. | 4 |
| [R1928](cruces/CodexBAvocetasRestarElBloqueTernarioDelOrigen.lean) | Si el origen es divisible por tres elevado al peso mínimo del retraso, al rival se le resta un bloque binario. El resto es un natural positivo que conserva las paridades de todos los pasos extra. | 4 |
| [R1929](cruces/CodexBAvocetasUnCuartoDelLargoPropioBastaParaElResto.lean) | En una guía y para un primer rival tardío, el resto positivo tras restar el bloque binario es a lo sumo un cuarto del largo propio. El retraso no entra en esta cota. | 4 |

## Una progresión sin reuniones en todo el rectángulo

[Ver la explicación](CodexBAvocetasDosSentidos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1930](cruces/CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil.lean) | Si tras su primer paso el rival tiene el mismo peso final que un perfil alineado con el destino y el reloj propios, ningún peso parcial puede quedar por debajo del perfil. | 4 |
| [R1931](cruces/CodexBAvocetasProlongarLaRamaInversaConLaGuiaDirecta.lean) | La rama inversa hasta n y la guía hacia delante desde n forman un solo perfil. Si el retraso es activo, tras los dos primeros pasos se conserva la franja correcta. | 4 |
| [R1932](cruces/CodexBAvocetasElRelojMasLargoTambienDejaUnaDistanciaCuatroModuloSeis.lean) | Ante una guía con la rama inversa a su espalda, el primer rival deja un perfil de largo exactamente su reloj menos uno, aun cuando llegue con más pasos que el origen. | 3 |
| [R1933](cruces/CodexBAvocetasLaMismaPruebaProtegeElRectanguloDeLosDosRelojes.lean) | Se excluyen todos los encuentros desde menores con plazo rival H y cualquier plazo propio a lo largo de la guía prolongada hacia atrás, si el origen supera el borde de H y no hay caso de distancia con ese reloj. | 4 |
| [R1934](cruces/CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna.lean) | Se da una progresión completa que tiene el perfil mínimo hasta D y la rama inversa hasta L. Existe un solo representante en el bloque inicial de su módulo. | 4 |
| [R1935](cruces/CodexBAvocetasUnRectanguloVacioEnTodaLaProgresionDesdeCiertaAltura.lean) | Descartar las distancias deja toda una progresión sin reuniones en el rectángulo de los dos relojes. El primer término desde el que se aplica sólo necesita superar el borde del reloj rival. | 3 |

## Una decisión finita para los plazos uniformes con reloj rival fijo

[Ver la explicación](CodexBAvocetasPlazosUniformes.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1936](cruces/CodexBAvocetasParaUsarUnaDistanciaBastaUnaVentanaLimpia.lean) | Para aprovechar una reunión de largo L basta coincidir con el peso mínimo en L más tres posiciones consecutivas. Antes de la ventana no se impone un patrón. | 4 |
| [R1937](cruces/CodexBAvocetasLaMismaDistanciaSirveEnCadaBloqueSinDesvios.lean) | En cualquier trayectoria hay una llegada por comparación con el mismo reloj rival si los pesos son mínimos en un bloque bastante largo. | 2 |
| [R1938](cruces/CodexBAvocetasSiUnaDistanciaFuncionaBastaElMismoRelojRivalParaTodoPresupuesto.lean) | Cada caso afirmativo hasta H da para cualquier pérdida fija una reunión real con el mismo plazo rival H, para todos los orígenes mayores que uno de largo suficiente. | 4 |
| [R1939](cruces/CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes.lean) | A reloj rival fijo coinciden la existencia de una llegada sin retraso en una guía y la existencia de plazos propios uniformes para cada pérdida fija. Basta la sola banda de dos novenos para la vuelta. | 4 |
| [R1940](cruces/CodexBAvocetasLaExcepcionSePuedeElegirConPerdidaCero.lean) | En cada largo de guía se consigue un máximo exacto con la misma rama inversa. Si falla el examen, quedan orígenes arbitrariamente altos de pérdida cero sin reunión dentro de ambos plazos. | 4 |
| [R1941](cruces/CodexBAvocetasUnSoloLargoCubiertoEnLosMaximosSuficiente.lean) | Para un reloj rival H fijo, cubrir todos los máximos de una sola altura, con plazo propio esa altura y una posible cota inferior de origen, equivale a dar plazos uniformes para cada presupuesto. | 4 |
| [R1942](cruces/CodexBAvocetasUnaSolaCitaEnLaClaseDificilSeriaSuficiente.lean) | Los plazos uniformes con reloj rival H equivalen a una sola reunión de la clase con perfil por ambos lados, por encima del borde del rival. También equivalen a cubrir todos los máximos de un largo. | 3 |
| [R1943](cruces/CodexBAvocetasLaPreguntaDePlazoFijoEsUnaListaFinita.lean) | Para todo H se reducen los plazos uniformes a un examen finito, sin límite de tamaño del origen ni de la trayectoria en la pregunta original. | 2 |

## 4 096 distancias y 65 547 pasos en el núcleo

[Ver la explicación](CodexBAvocetasLectorEntero.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1944](cruces/CodexBAvocetasLaFaseNormalizadaSeParteEnDos.lean) | Al normalizar la fase por la inversa corriente, la lectura de un bit sólo compara con dos. La actualización es una multiplicación por tres o por uno y una división por dos. | 4 |
| [R1945](cruces/CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas.lean) | La potencia que recoge el exceso de peso y la diferencia después de descontarla son naturales durante toda reunión admisible. Basta su paridad para identificar el siguiente bit rival. | 5 |
| [R1946](cruces/CodexBAvocetasLaTransicionEnteraDeLasDosVisitas.lean) | Se actualizan la potencia y la diferencia con sólo el bit de la guía. Las dos divisiones son exactas a lo largo de todo caso admisible. | 3 |
| [R1947](cruces/CodexBAvocetasElIntervaloSeActualizaConTresEnteros.lean) | Se conserva un intervalo semiabierto que contiene la fase normalizada. Los dos hijos se obtienen con un denominador común y sin operaciones de coma flotante. | 2 |
| [R1948](cruces/CodexBAvocetasUnLectorEnteroQueSoloAfirmaElDescarte.lean) | Todo encuentro admisible impide que el lector certifique el descarte, con cualquier profundidad de exploración. Llegar al final del presupuesto de pasos no certifica nada. | 2 |
| [R1949](cruces/CodexBAvocetasUnSoloCertificadoParaCadaListaDeDistancias.lean) | Un lector iniciado con el intervalo entero de fases certifica distancias individuales o series completas a cualquier largo. | 3 |
| [R1950](cruces/CodexBAvocetasCuatroMilNoventaYSeisDistanciasEnElNucleo.lean) | El núcleo certifica las primeras 4096 distancias y distingue entre acabar la lectura un paso antes y certificarla en el último paso necesario. | 4 |
| [R1951](cruces/CodexBAvocetasElPrimerRectanguloVacioConCoordenadasCertificadasPorElNucleo.lean) | Sin premisas externas, cualquier largo deja excepciones de pérdida cero hasta 65547 pasos rivales. El período común es el mínimo para todo plazo propio y plazo rival hasta ese límite. | 5 |

## Un solo origen y el último instante del rival

[Ver la explicación](CodexBAvocetasUnSoloOrigen.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1952](cruces/CodexBAvocetasEnElMayorInversoEmpiezaLaGuiaDirecta.lean) | La fase se puede colocar en una visita concreta. Su peso es el entero inferior y la posición siguiente da una hora activa para el retraso del rival. | 3 |
| [R1953](cruces/CodexBAvocetasUnaDistanciaProduceUnEncuentroEnElUltimoPasoDelRival.lean) | La fase de un caso positivo fija el retraso y sitúa el encuentro en el reloj rival H exacto en cualquier representante suficientemente alto de la guía por ambos lados. | 3 |
| [R1954](cruces/CodexBAvocetasUnaSolaColumnaUnRelojExactoYUnOrigenLibreDeEleccion.lean) | Cualquier columna con guía de largo H menos uno y rama inversa de largo H más uno, por encima del borde, decide los plazos uniformes. Sólo se pregunta por el último instante rival. | 4 |

## Una matriz de visitas de un solo largo

[Ver la explicación](CodexBAvocetasMatrizDeUnReloj.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1955](cruces/CodexBAvocetasUnaSolaTrayectoriaDeLargoDobleParaTodasLasFases.lean) | Los perfiles del lector se extraen de una sola trayectoria de dos veces el largo. En el centro acaba la rama inversa y empieza la guía de peso mínimo. | 3 |
| [R1956](cruces/CodexBAvocetasAritmeticaDeUnSoloRelojEnLaTrayectoriaDoble.lean) | Una reunión con igual peso e igual reloj a distancia uno módulo tres en cualquier fila admisible es suficiente. Para decidir la existencia basta comprobar distancias cuatro módulo seis hasta tres octavos del largo. | 3 |
| [R1957](cruces/CodexBAvocetasUnaMatrizDeIgualdadesDecideTodosLosPresupuestos.lean) | Cada casilla sólo compara la visita final y el peso. Las dos entradas se leen en el bloque binario de largo M y en su traslación por la distancia. No se inspeccionan desigualdades intermedias. | 3 |
| [R1958](cruces/CodexBAvocetasEscribirUnaPalabraDePesosConUnBitPorPaso.lean) | Se construye el origen en el bloque binario inicial sin enumerar las clases. En cada paso se corrige, si hace falta, un solo bit nuevo. | 3 |
| [R1959](cruces/CodexBAvocetasUnOrigenExplicitoParaLaTrayectoriaDoble.lean) | Una sola suma de dos pesos prescritos determina el origen de la trayectoria doble en el bloque de dos veces M bits. | 4 |
| [R1960](cruces/CodexBAvocetasUnTableroBooleanoParaLaExistenciaDePlazosUniformes.lean) | Para cada H positivo se decide la existencia de plazos propios uniformes mediante H filas y a lo sumo tres octavos de H más una columnas. Cada casilla compara un único instante. | 2 |

## La excepción a distancia seis

[Ver la explicación](CodexBAvocetasDistanciaSeis.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1961](cruces/CodexBAvocetasCopiarYProlongarLaReunionConTodosSusPesos.lean) | La condición de pesos parciales se conserva al trasladar una pareja al mismo resto binario. Desde la llegada común se conserva en todos los pasos siguientes. | 4 |
| [R1962](cruces/CodexBAvocetasLaReunionASeisEmpiezaEnTreintaYTres.lean) | La pareja de control a distancia seis se reúne en 33 pasos con 21 impares. Esta palabra realiza todo el intervalo desde 1024 sobre 729 incluido hasta 262144 sobre 177147 excluido. | 5 |
| [R1963](cruces/CodexBAvocetasSoloUnaBandaParaLaReunionASeis.lean) | En toda la franja del reloj, la reunión a distancia seis con pesos ordenados se da exactamente en una sola banda de fases y para todo largo a partir de 33. | 5 |
| [R1964](cruces/CodexBAvocetasDosRotacionesEnLaBandaDeSeis.lean) | Dos visitas a la banda de seis con separación positiva a lo sumo 27 sólo pueden distar 19 o 27. El cociente estricto de los extremos descarta la separación de ocho. | 4 |
| [R1965](cruces/CodexBAvocetasElCorteQueEligeEntreDiecinueveYVeintisiete.lean) | En cada visita a la banda de seis se conoce la fecha exacta de la primera siguiente por un solo corte en 729 sobre 512. | 4 |
| [R1966](cruces/CodexBAvocetasElPrimerRetornoASeisYTodasSusEsperas.lean) | La primera fila con la excepción de seis es la décima desde cero. Cualquier ventana de 27 filas contiene una excepción y existen 26 filas consecutivas sin ella. | 6 |
| [R1967](cruces/CodexBAvocetasLaExcepcionSeRepiteYNoAportaElPasoImpar.lean) | Las filas activas a distancia seis con pesos ordenados aparecen desde el largo 33 con esperas de 19 y 27. El socio de la fila inversa carece de la entrada impar necesaria para un adelanto. | 4 |

## Reuniones efectivas en la guía directa

[Ver la explicación](CodexBAvocetasSeisEnLaGuia.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1968](cruces/CodexBAvocetasElMismoEncuentroEnLaDireccionDelTiempo.lean) | Mirando hacia delante la primera visita es la novena. Las separaciones vuelven a ser 19 y 27. El plazo 27 es óptimo. | 5 |
| [R1969](cruces/CodexBAvocetasCadaGuiaTieneReunionesRealesADistanciaSeis.lean) | Si la guía contiene un turno y 33 pasos más, la visita de ese turno se reúne con su vecina seis unidades mayor. La fecha es la primera posible a igual reloj. Basta una guía de 42 pasos para el primer caso. | 4 |
| [R1970](cruces/CodexBAvocetasUnaReunionRealEnCadaBloqueDeLaGuia.lean) | Las guías de 42 pasos tienen su primer turno en la visita nueve. En cualquier bloque de 27 visitas con los 33 pasos de margen hay al menos un encuentro, sin entrada impar para la vecina. | 3 |

## Las columnas vuelven juntas con sus primeras fechas

[Ver la explicación](CodexBAvocetasVuelvenJuntas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1971](cruces/CodexBAvocetasUnTopeComunParaTodasLasPrimerasReunionesOrdenadas.lean) | Para cada bloque finito de distancias hay una sola longitud que basta para todos los encuentros ordenados de la franja, simultáneamente para todas las fases. | 3 |
| [R1972](cruces/CodexBAvocetasUnMismoPrefijoConservaTambienTodosLosFracasos.lean) | Dos orígenes de la franja con el mismo resto de K bits y largos al menos K dan las mismas respuestas hasta J, con las primeras fechas exactas. El límite K puede ser cualquier tope válido. | 4 |
| [R1973](cruces/CodexBAvocetasTodoElCatalogoCabeEnUnaTrayectoriaDeDosVecesElTope.lean) | En cualquier largo a partir del tope, todos los perfiles de reuniones de un bloque de distancias están representados por las filas activas de una única tabla. Cada fila se prolonga en todas las tablas mayores. | 3 |
| [R1974](cruces/CodexBAvocetasUnaSolaEsperaParaTodasLasFilasDelCatalogo.lean) | Se puede elegir una sola longitud de bloque para reproducir cualquier prefijo de K bits del catálogo, tanto en la guía directa como en las filas inversas. | 3 |
| [R1975](cruces/CodexBAvocetasLaCopiaRetornaEnTodaTablaYEnTodaGuiaSuficientementeLargas.lean) | Se transfiere un mismo resto a dos ventanas, una para las filas de cualquier tabla y otra para las visitas de cualquier guía directa. Las posiciones se eligen antes que los orígenes. | 2 |
| [R1976](cruces/CodexBAvocetasCadaBloqueDeColumnasSeRepiteConSusAciertosYSusFallos.lean) | Para cualquier distancia máxima J existe una espera que sirve a la vez para cualquier lista de reuniones ordenadas de esas columnas, sus tiempos exactos y sus ausencias. La espera no depende del largo, la fase ni el origen. | 2 |

## Dos listas y dos mínimos para 4096 vecinos

[Ver la explicación](CodexBAvocetasDosMinimos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1977](cruces/CodexBAvocetasDescartarTodosLosVecinosMenosElDeDistanciaSeis.lean) | El lector recorre todos los desplazamientos positivos hasta un tope. El único salto deliberado es el de la columna seis. | 2 |
| [R1978](cruces/CodexBAvocetasUnaUnicaExcepcionEntreLosPrimerosCuatroMilNoventaYSeisVecinos.lean) | En las primeras 4096 distancias, para todas las fases y todos los largos, sólo aparece la reunión ordenada a seis. El menor tope común es 33. | 4 |
| [R1979](cruces/CodexBAvocetasTambienVuelvenLasFilasSinNingunaReunionOrdenada.lean) | Entre dos apariciones de la columna seis vuelven filas activas fuera de la banda. Para ambos sentidos basta un intervalo explícito con plazos cinco y tres. | 3 |
| [R1980](cruces/CodexBAvocetasSoloDosListasDePrimerasFechasYAmbasVuelvenEnVeintisiete.lean) | Para 4096 columnas hay dos listas posibles a partir del largo 33. Corresponden a estar dentro o fuera de la banda de la columna seis. Ambas aparecen en 27 índices en cualquier sentido. | 3 |
| [R1981](cruces/CodexBAvocetasTreintaYTresPasosYVeintisietePosicionesSonLosDosMinimos.lean) | Para todas las listas de los primeros 4096 vecinos la longitud común de lectura es 33 y la espera común de repetición es 27. Ambos valores son óptimos. | 3 |

## Retroceder sin límite de distancia

[Ver la explicación](CodexBAvocetasExcesoSinDistancia.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1982](cruces/CodexBAvocetasElExcesoDeImparesYLaDistanciaAntesDelPrimerEncuentro.lean) | Al mirar hacia atrás desde la primera reunión ordenada, la distancia corregida siempre es positiva antes del final. El límite sobre el exceso de impares se expresa por una potencia de tres. | 3 |
| [R1983](cruces/CodexBAvocetasUnSoloCorteParaRetrocederEnLaFaseNormalizada.lean) | Al deshacer el bit a se multiplica la fase actual por dos y se divide por tres elevado a ese bit. La intersección con el intervalo inicial conserva todos los bordes. | 1 |
| [R1984](cruces/CodexBAvocetasLosCincoEnterosQueVuelvenDesdeLaReunion.lean) | La trayectoria real determina un estado final único del lector. Al deshacer los dos bits de una fecha se recuperan exactamente la potencia, la distancia y un intervalo para la fase. | 3 |
| [R1985](cruces/CodexBAvocetasElFiltroDeLosDosBitsSigueLaParejaReal.lean) | Una rama admisible tiene intervalo no vacío, cocientes exactos, distancia estrictamente positiva y potencia a lo sumo tres elevado al techo de exceso. | 1 |
| [R1986](cruces/CodexBAvocetasUnLectorDeSufijosQueExcluyeDistanciasSinTope.lean) | El lector inverso sólo certifica cuando se han agotado todas las ramas y no se ha visto una distancia inicial positiva distinta de seis. Llegar al límite de pasos no certifica nada. | 2 |
| [R1987](cruces/CodexBAvocetasOSeReunenASeisOAlgunExcesoSuperaElTecho.lean) | Un lector inverso finito que termina resuelve todas las fases, todas las distancias y todos los largos bajo un límite de exceso de impares. | 2 |

## Dos límites en una misma pareja

[Ver la explicación](CodexBAvocetasCumbres.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1988](cruces/CodexBAvocetasUnaCotaParaElTamanoDeLaExcursionDelVecino.lean) | Si sólo queda seis hasta un exceso H, toda otra reunión ordenada obliga a una visita que rebasa la de la guía por un factor mayor que tres elevado a la suma de H y uno. | 3 |
| [R1989](cruces/CodexBAvocetasElNucleoCierraTodasLasDistanciasHastaSeisImparesDeExceso.lean) | Un cálculo desde la última visita elimina todos los vecinos salvo el seis, sin cota de distancia ni de largo, cuando la diferencia de pesos nunca sobrepasa seis. | 2 |
| [R1990](cruces/CodexBAvocetasDosCondicionesSimultaneasParaUnPlazoUniforme.lean) | La distancia inicial y la mayor excursión de un mismo par han de rebasar simultáneamente las barreras de la lectura directa y de la inversa. | 3 |

## La separación está en la órbita del mismo rival

[Ver la explicación](CodexBAvocetasMismoRival.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1991](cruces/CodexBAvocetasUnSufijoDelMismoRivalTieneMasImpares.lean) | Se fija el rival que llega. Si estaba por debajo de la visita alineada, hay un primer sufijo leído hacia atrás en el que lleva un impar más. El bit que provoca el cruce es par en la guía. | 4 |
| [R1992](cruces/CodexBAvocetasElCruceConservaTodasLasDesigualdadesDePeso.lean) | En los dos sufijos que siguen a la disparidad de bits coinciden los pesos y los destinos. La definición del primer cruce obliga a todas las desigualdades parciales. | 3 |
| [R1993](cruces/CodexBAvocetasCualquierPausaInteriorAbreElIntervaloAdecuado.lean) | Una banda de fases hasta tres abarca tanto la guía directa como su prolongación por la izquierda. Tras una pausa queda siempre una fase de la franja habitual. | 5 |
| [R1994](cruces/CodexBAvocetasLaDistanciaSeEncuentraEnLaTrayectoriaDelPropioRival.lean) | Cada rival que llega desde abajo contiene en su propio recorrido una pareja ordenada de la franja a distancia cuatro módulo seis. La alineación se conserva. | 3 |
| [R1995](cruces/CodexBAvocetasElCentroEsUnMinimoDeLaGuiaProlongada.lean) | Desde el centro la guía directa nunca baja del origen. En la rama inversa lo mismo vale para cada visitante anterior cuando el origen supera el borde del tramo hacia atrás. | 4 |
| [R1996](cruces/CodexBAvocetasUnRivalConCualquieraDeLosDosRelojesSePuedeAlinear.lean) | Antes de usar un recuento se obtiene una trayectoria alineada con cada rival concreto. Si el rival tarda a lo sumo lo mismo no se exige el perfil inverso ni una altura mínima. | 3 |

## Altura y duración de la excursión del rival real

[Ver la explicación](CodexBAvocetasAlturaYDuracion.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R1997](cruces/CodexBAvocetasDosAlturasEnLaTrayectoriaDelMismoRival.lean) | En el recorrido del rival concreto aparece la separación dictada por el barrido directo y más tarde la altura dictada por la lectura inversa. Todas las visitas desde el primer corte son al menos el origen. | 2 |
| [R1998](cruces/CodexBAvocetasUnaExcursionNecesariaParaCadaEncuentroDesdeAbajo.lean) | El límite se aplica a cualquier encuentro temprano de cualquier guía. En la guía prolongada con altura suficiente se aplica a todos los encuentros con el reloj del rival dentro de su plazo. | 3 |
| [R1999](cruces/CodexBAvocetasMillonesDeVisitasPorEncimaDelTripleDelOrigen.lean) | La suma de diferencias sólo cobra en las fechas donde el vecino tiene al menos un impar de ventaja. Cada una obliga a una visita estrictamente mayor que el triple del origen. | 4 |
| [R2000](cruces/CodexBAvocetasLaAlturaYLaDuracionDeLaExcursionQueHariaFalta.lean) | Sobre el mismo rival que parte de abajo, el núcleo exige 65547 visitas por encima del triple y al menos una por encima de 2187 veces el origen. Los recuentos externos elevan las dos cotas. | 3 |

## Girar un bloque para poner el máximo al principio

[Ver la explicación](CodexBAvocetasGirarBloques.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2001](cruces/CodexBAvocetasElMayorInversoSePuedePonerAlPrincipioDelBloque.lean) | Si se rota un bloque para poner al principio su mayor inverso, el cociente respecto al máximo queda acotado posición por posición por la guía de peso mínimo para ciertos largos. | 3 |
| [R2002](cruces/CodexBAvocetasCadaPosicionSeCargaAUnTerminoDistintoDeLaGuia.lean) | La suma de las inversas de cualquier bloque, incluso si queda incompleto, se acota por su máximo multiplicado por una sola suma de fases. | 2 |
| [R2003](cruces/CodexBAvocetasLaSumaDeLasInversasPorBloquesCompletosOParciales.lean) | Con N bloques de hasta B pasos, la identidad de las reuniones ordenadas obliga a ocho veces la distancia a ser a lo sumo tres veces N por la suma de fases de B. | 4 |
| [R2004](cruces/CodexBAvocetasLasFasesDeTodoUnBloqueConDosEnteros.lean) | Para certificar longitudes se conservan la potencia de tres corriente y la suma de fases a ese denominador. Un segundo examen compara potencias opuestas en cada corte. | 4 |
| [R2005](cruces/CodexBAvocetasUnCertificadoEnteroParaAcotarElRelojPorBloques.lean) | Basta comprobar los cortes de B y una desigualdad de enteros para transferir los descartes de distancias a un horizonte de N por B más uno. | 2 |
| [R2006](cruces/CodexBAvocetasCuatrocientosOchentaYCincoTerminosParaLosDosHorizontes.lean) | Un bloque de 485 pasos sirve para 222 repeticiones con la lista del núcleo y para 108550 con la lista de los programas. | 3 |
| [R2007](cruces/CodexBAvocetasCadaDescarteActualizaCuatroResultadosDelLaboratorio.lean) | De la misma prueba se deducen ausencia de plazos uniformes, protección de las guías, excepciones máximas en cada largo y período común mínimo. | 1 |
| [R2008](cruces/CodexBAvocetasCientoSieteMilPasosYMasDeCincuentaYDosMillones.lean) | La misma lista de distancias del núcleo permite 107671 pasos rivales. Con la lista externa se llega a 52646751. La actualización sólo cambia el argumento sobre la suma. | 4 |

## La mayor suma de toda la franja

[Ver la explicación](CodexBAvocetasMayorSuma.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2009](cruces/CodexBAvocetasElMayorInversoDeCadaFechaSeLeeUnaFechaDespues.lean) | La menor cuenta de impares de la franja a fecha i es el entero inferior de la fecha siguiente. Así se acota la inversa por tres medios de la fase siguiente. | 4 |
| [R2010](cruces/CodexBAvocetasUnaSolaPalabraAlcanzaTodosLosMaximosDeLaFranja.lean) | Todos los máximos parciales de la franja se realizan a la vez. La mayor suma sin descontar al rival es exactamente tres medios de la suma de las fases uno a L. | 5 |
| [R2011](cruces/CodexBAvocetasUnaSumaExactaEnLugarDeUnaCotaPorBloque.lean) | El examen del plazo rival H utiliza sólo la suma de las H primeras fases. El tamaño del último bloque deja de influir en el resultado. | 3 |

## Dos sumas largas y sus fronteras exactas

[Ver la explicación](CodexBAvocetasSumasLargas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2012](cruces/CodexBAvocetasDosManerasDeUnirFasesYUnaSolaParaSumarlas.lean) | Si la mínima fase del segundo tramo multiplicada por la fase de enlace supera un tercio, se pueden sumar los dos tramos sin normalizaciones interiores. Sólo el punto final puede requerir un factor tres. | 4 |
| [R2013](cruces/CodexBAvocetasAritmeticaDeIntervalosParaMultiplicarLosDosTramos.lean) | Una unidad fija de treinta decimales permite comparar los productos con un tercio y acotar cada multiplicación por dos enteros vecinos. Todas las afirmaciones se expresan en racionales. | 9 |
| [R2014](cruces/CodexBAvocetasLosDatosQueSeConservanAlUnirDosSumasDeFases.lean) | Cada tramo lleva dos extremos para la fase final y para la suma, además de una cota inferior de las fases interiores. Dos comparaciones enteras indican cuándo se puede unir y cómo queda la fase final. | 2 |
| [R2015](cruces/CodexBAvocetasLaSumaUnidaConservaTodosLosIntervalos.lean) | Una ficha de un solo paso inicia la verificación. Cada unión admitida conserva las cotas de toda la suma y de las fases del interior. | 3 |
| [R2016](cruces/CodexBAvocetasUnaListaDeUnionesVerificaUnaSumaLarga.lean) | El programa de verificación empieza con el tramo unitario y sólo admite concatenaciones demostradas. Cada instrucción da dos índices en la lista de tramos ya calculados. | 2 |
| [R2017](cruces/CodexBAvocetasUnaComparacionConElUltimoTerminoYLaSiguienteFecha.lean) | Dos desigualdades enteras certifican que la suma todavía está por debajo del umbral y al añadir un paso ya lo alcanza. La monotonía decide a qué lado queda cualquier plazo. | 2 |
| [R2018](cruces/CodexBAvocetasCincuentaYTresUnionesYCientoVeintidosParaLasDosFronteras.lean) | Se certifican los últimos plazos que pasan la comparación con las dos sumas de fases. Cada lista usa la posición cero para el tramo más reciente. | 2 |
| [R2019](cruces/CodexBAvocetasLaFronteraExactaDeLaSumaYLaProteccionDeLosRelojes.lean) | El ajuste de la suma da 108013 pasos sin premisas externas y 52733407 con los dos millones de distancias. La frontera es la de esta desigualdad, sin afirmar que sea el plazo máximo real. | 4 |

## La última bajada del exceso

[Ver la explicación](CodexBAvocetasUltimaBajada.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2020](cruces/CodexBAvocetasElLectorInversoTambienAcotaLasColasDelEncuentro.lean) | El paso inverso sólo necesita el tope de exceso en la fecha que reconstruye. La verificación desde el estado final vale incluso si se sobrepasó el tope en fechas más tempranas. | 2 |
| [R2021](cruces/CodexBAvocetasLaUltimaVezQueElVecinoSuperaUnExcesoFijo.lean) | Si el lector termina con F pasos, el último exceso mayor que H aparece a F pasos o menos de la primera reunión. Se mantiene libre toda la trayectoria anterior. | 2 |
| [R2022](cruces/CodexBAvocetasLaUltimaBajadaDeExcesoDeterminaLasDosParidades.lean) | El último cruce del techo es de H más uno a H. El referente da un paso impar y el rival uno par. Quedan a lo sumo F pasos hasta la primera visita común. | 2 |
| [R2023](cruces/CodexBAvocetasLaCuentaQueFaltaDesdeElUltimoCruce.lean) | Lo que queda del saldo después del último cruce se mide con menos de dos inversos de la posición de cruce por cada paso restante. | 3 |
| [R2024](cruces/CodexBAvocetasUnNumeroFinitoDeDesplazamientosAlCruzarElUltimoTecho.lean) | En la última caída de H más uno a H la altura del vecino es 3 elevado a H más uno veces la altura de la guía más un desplazamiento en una lista finita, aunque la distancia inicial y el largo sigan libres. | 3 |

## Una lista finita de finales común a todos los plazos

[Ver la explicación](CodexBAvocetasFinalesFinitos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2025](cruces/CodexBAvocetasLosDatosDeUnFinalDeLargoAcotado.lean) | El último cruce deja un tramo corto y un desplazamiento acotado. La reunión es la primera del tramo, el rival se queda por debajo del tope después de su primer paso y las visitas finales coinciden. | 2 |
| [R2026](cruces/CodexBAvocetasCadaFinalDelCatalogoSeDecideEnUnRestoBinario.lean) | Para medir el tramo restante r basta con el resto binario de la guía en r bits. La diferencia de pesos prescrita compensa el factor en la ordenada del rival. | 3 |
| [R2027](cruces/CodexBAvocetasSoloSeNecesitanFasesDeLosPropiosUltimosPasos.lean) | El perfil tras el último cruce se reconoce con una de sus propias inversas. Basta ensayar las posiciones desde cero hasta el largo restante sobre un único resto. | 4 |
| [R2028](cruces/CodexBAvocetasUnaListaFinitaDeFinalesParaTodasLasReunionesOrdenadas.lean) | Los largos r, desplazamientos D y restos z están acotados independientemente de la distancia inicial y del largo total. Llegar a una de las fichas con el exceso correcto basta para la igualdad final. | 3 |
| [R2029](cruces/CodexBAvocetasAlcanzarUnFinalDeLaListaEquivaleALosPlazosUniformes.lean) | Con un tiempo anterior al tramo final libre dentro de la matriz, la existencia de una llegada a la misma lista finita de finales caracteriza exactamente la respuesta del plazo rival. | 3 |
| [R2030](cruces/CodexBAvocetasLaListaComunNoTieneMasDeCientoTreintaYUnPasos.lean) | Para todos los plazos basta usar la misma lista finita. Los largos van de diez a ciento treinta y uno. Los desplazamientos son impares entre 1093 y 143793. | 5 |

## El final de una cita real y su posición

[Ver la explicación](CodexBAvocetasFichaDelRival.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2031](cruces/CodexBAvocetasLosPasosComunesTrasUnaReunionAlineada.lean) | La igualdad alcanzada en el último tramo se conserva hasta el final de los dos relojes. Se cuentan los pasos desde el destino. | 3 |
| [R2032](cruces/CodexBAvocetasElMismoRivalPasaPorUnaFichaDeLaLista.lean) | Si los dos recorridos ya compartían pasos al llegar, se apartan esos pasos. Inmediatamente antes de la parte común hay un final de la lista, en el recorrido del rival dado. | 1 |
| [R2033](cruces/CodexBAvocetasAntesDeUnaPrimeraCitaElRivalEntraEnLaListaComun.lean) | Si las dos visitas inmediatamente anteriores son distintas, la ficha acaba exactamente en la fecha de la cita. Si la salida propia es demasiado cercana se mantiene la referencia alineada. | 2 |
| [R2034](cruces/CodexBAvocetasElDesplazamientoDeUnRivalRealNuncaEsMultiploDeTres.lean) | Un tramo que sube usa algún paso impar. Desde entonces la visita no puede ser múltiplo de tres. El mismo descarte vale al entrar en la matriz con ventaja de peso. | 3 |
| [R2035](cruces/CodexBAvocetasLaUltimaExcursionAntesDeUnaCitaSinColaComun.lean) | La entrada en la ficha ocurre de diez a ciento treinta y un pasos antes de una cita sin cola común. Cuando hay bastante recorrido propio se sabe qué punto de la guía multiplica. | 2 |

## El filtro ternario y el recuento de finales

[Ver la explicación](CodexBAvocetasRecuentoFinales.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2036](cruces/CodexBAvocetasLaListaSePuedeRecortarAntesDeBuscarLasEntradas.lean) | Las fichas cuyo desplazamiento es múltiplo de tres se descartan simultáneamente para todos los plazos y todas las posiciones anteriores al final. | 1 |

## Una apertura del lector construye una reunión real

[Ver la explicación](CodexBAvocetasCaminoInverso.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2037](cruces/CodexBAvocetasTodaFaseDeLaFranjaTieneUnOrigenParaCualquierLargo.lean) | La fase elegida puede ser cualquier racional del intervalo inicial, también una frontera izquierda del lector inverso. | 2 |
| [R2038](cruces/CodexBAvocetasLosExtremosDelIntervaloQueSeLeeAlReves.lean) | Se lee desde la reunión sin cota sobre la potencia. Cada paso conserva un intervalo racional no vacío con extremo izquierdo incluido. | 3 |
| [R2039](cruces/CodexBAvocetasElCaminoInversoFijaTambienElPasoDirectoDeLaGuia.lean) | Cualquier fase del intervalo de la rama lee exactamente el bit elegido por el recorrido inverso y su imagen regresa al intervalo del padre. | 2 |
| [R2040](cruces/CodexBAvocetasLaDivisionExactaDelLectorDeterminaElBitDelVecino.lean) | Las ecuaciones de cada paso reconstruyen la paridad del rival y la relación de sus dos imágenes. La potencia sigue midiendo el exceso de impares sin truncar ninguna resta. | 2 |
| [R2041](cruces/CodexBAvocetasUnaRamaAceptadaRespetaLosPesosYLasVisitas.lean) | El estado se contrasta con las dos visitas a la misma fecha. El exceso aparece como un producto de enteros y el orden de los pesos es consecuencia de esa igualdad. | 3 |
| [R2042](cruces/CodexBAvocetasLaLecturaInversaTambienCertificaEnSentidoDirecto.lean) | Se recorre en orden directo cualquier rama construida desde la reunión. El estado de cada paso está determinado por las visitas y toda igualdad anterior queda excluida. | 3 |
| [R2043](cruces/CodexBAvocetasUnaDistanciaAdmisibleAlFinalDelRetrocesoProduceUnaPrimeraReunion.lean) | El extremo inferior del intervalo basta para producir una pareja efectiva. No se acepta una fase ficticia ni una visita común más tardía. | 2 |
| [R2044](cruces/CodexBAvocetasCadaTramoAlineadoDaUnCaminoDelLector.lean) | A partir de cualquier posición se recuperan todas las anteriores hasta el punto indicado. La llegada al estado de apertura reproduce la distancia original. | 4 |
| [R2045](cruces/CodexBAvocetasUnCaminoDesdeLaRaizEquivaleALosPlazos.lean) | Un solo recorrido inverso de menos pasos que el plazo, con el extremo inicial admitido y la distancia cuatro módulo seis, decide la misma pregunta que las dos trayectorias. | 3 |

## La misma lista inicia todas las búsquedas

[Ver la explicación](CodexBAvocetasDesdeElCruce.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2046](cruces/CodexBAvocetasElRetrocesoHastaElUltimoCruceSoloUsaPotenciasAcotadas.lean) | El lector puede retroceder con límite de potencia hasta el instante siguiente al último cruce y desde allí dar el paso impar frente al par. | 2 |
| [R2047](cruces/CodexBAvocetasLosPuntosDePartidaParaSeguirRetrocediendo.lean) | El último cruce deja un estado con potencia fija y desplazamiento no divisible por tres. Los pasos del resto de la búsqueda se inician en ese estado. | 2 |
| [R2048](cruces/CodexBAvocetasLaMismaListaIniciaTodasLasBusquedasSinOrigenElegido.lean) | Los plazos se deciden continuando la lectura desde una lista de estados de los últimos pasos. Para preguntar si hay algún plazo basta dejar libre la duración de esa continuación. | 4 |

## Las 8 777 entradas contadas en el núcleo

[Ver la explicación](CodexBAvocetasCuentaDelLector.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2049](cruces/CodexBAvocetasLaPruebaLocalQueEmiteUnPuntoDeLaLista.lean) | En la última bajada sólo se antepone el bit impar frente al par. Los otros pares de bits quedan para el retroceso dentro del techo. | 3 |
| [R2050](cruces/CodexBAvocetasUnListadoFinitoEnLugarDeLosCaminosHastaElCruce.lean) | Cada punto emitido en el último cruce aparece en una lista que se calcula con cuatro decisiones por visita. El parámetro de recursión es el número de pasos aún disponibles. | 3 |
| [R2051](cruces/CodexBAvocetasTodosLosElementosDeLaListaSonPuntosValidos.lean) | La prueba finita del estado al salir del techo acepta exactamente los puntos que aparecen en la lista, sin ninguna condición sobre el tiempo anterior al cruce. | 3 |
| [R2052](cruces/CodexBAvocetasUnaSumaParaContarLosPuntosSinConstruirLaLista.lean) | La cuenta suma las ramas aceptadas y sigue cada una de las cuatro transiciones que sobreviven. Se calcula en el núcleo sin tener que imprimir miles de elementos. | 1 |
| [R2053](cruces/CodexBAvocetasOchoMilSetecientasSetentaYSieteEntradasParaTodosLosPlazos.lean) | El núcleo cuenta los elementos de la lista común. La parte todavía libre es el camino desde uno de esos estados hasta una apertura. | 2 |

## El desplazamiento y el instante dentro del rival

[Ver la explicación](CodexBAvocetasVisitaDelCruce.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2054](cruces/CodexBAvocetasComprobarUnaCondicionEnTodosLosPuntosSinImprimirlos.lean) | Se verifica una condición booleana sobre el estado de cada entrada por el mismo recorrido finito del recuento. | 3 |
| [R2055](cruces/CodexBAvocetasLosLimitesDeLosDesplazamientosDeLasEntradas.lean) | Cada desplazamiento de la lista común está entre 3767 y 80989. La comprobación usa el árbol acotado del lector inverso. | 2 |
| [R2056](cruces/CodexBAvocetasLaDuracionPendienteDesdeCualquieraDeLosPuntos.lean) | Se transfiere una respuesta negativa sobre plazos a cada estado inicial de la búsqueda inversa, descontando exactamente su largo. | 3 |
| [R2057](cruces/CodexBAvocetasElEstadoDeLaListaYLaVisitaEnElMismoCorte.lean) | En la última caída del exceso el desplazamiento de la ficha es exactamente el del estado guardado. También se conserva su límite inferior en la reunión efectiva. | 1 |
| [R2058](cruces/CodexBAvocetasLaCitaEntraEnLaListaDespuesDeLosDosHorizontesReducidos.lean) | En una primera cita el tiempo hasta el último cruce en la propia órbita rival es estrictamente mayor que el horizonte protegido menos el largo del final. | 2 |
| [R2059](cruces/CodexBAvocetasElTiempoYLaAlturaDeLaUltimaVisitaGrande.lean) | En una primera cita el rival alcanza una visita de la forma indicada después de 107883 pasos o más. Con el censo de distancias hacen falta al menos 52733277 pasos. | 3 |

## La primera distancia impar determina el comienzo

[Ver la explicación](CodexBAvocetasPrimerDesacuerdo.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2060](cruces/CodexBAvocetasElPrimerBitDistintoSeLeeEnLaDistancia.lean) | La primera discrepancia de las dos paridades sucede en la valoración binaria de la distancia. Llegan a ese paso con pesos iguales y una separación que ya es impar. | 3 |
| [R2061](cruces/CodexBAvocetasLaFaseYElPesoDeLaPrimeraDivergencia.lean) | Al separarse la guía hace un paso par y su fase normalizada vale al menos dos. Eso obliga al multiplicador de la parte impar a estar en un intervalo corto de potencias de tres. | 2 |
| [R2062](cruces/CodexBAvocetasElExponenteTernarioQuedaFijadoPorLaFechaDeDivergencia.lean) | El peso al separarse es el mínimo que mantiene la guía. Sólo se puede discrepar en fechas para las que tres veces la potencia mínima excede cuatro veces la potencia binaria. | 2 |
| [R2063](cruces/CodexBAvocetasLaDistanciaEnLaPrimeraDiscrepanciaIdentificaElComienzo.lean) | La potencia de tres se recupera exactamente del desplazamiento. La potencia de dos puede tener a lo sumo dos exponentes consecutivos y sólo uno produce distancia cuatro módulo seis. | 5 |
| [R2064](cruces/CodexBAvocetasLaAperturaSePuedeBuscarEnElPrimerDesacuerdo.lean) | La parte de paridades iguales desaparece de la búsqueda. Se recupera con su largo único al encontrar un estado de potencia uno con la fase y el desplazamiento pedidos. | 1 |
| [R2065](cruces/CodexBAvocetasRecuperarLaReunionEnteraDesdeElPrimerDesacuerdo.lean) | La prueba del desplazamiento al separarse es suficiente. Se construye la fase, se restaura el prefijo compartido de paridades y se recorre el resto hacia delante. | 3 |

## El corte de fase y el caso de distancia nueve

[Ver la explicación](CodexBAvocetasClaveDelDesacuerdo.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2066](cruces/CodexBAvocetasLasCondicionesDeFaseAlSepararseSonTresComparacionesEnteras.lean) | El intervalo del lector y el del desacuerdo se recortan sin recorrer fases. Los extremos izquierdos se incluyen y los derechos se excluyen. | 2 |
| [R2067](cruces/CodexBAvocetasLaSeparacionNueveNecesitariaPasarDeNueveCuartos.lean) | Cada desplazamiento de desacuerdo admite a lo sumo una reconstrucción. Si es nueve hace falta el largo dos y una fase de por lo menos nueve cuartos. | 4 |

## Los ocho empates de la fase completa

[Ver la explicación](CodexBAvocetasOchoEmpates.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2068](cruces/CodexBAvocetasLosOchoEmpatesAlRetrocederMasAllaDeLaFranja.lean) | Se guarda cada fase normalizada completa, sin recortarla a la franja inicial. La lectura desde un ejemplo de naturales produce un estado real del árbol con potencia acotada. | 2 |
| [R2069](cruces/CodexBAvocetasElEstadoDeNueveEsRealYFallaLaCondicionDeApertura.lean) | Las ocho filas del control se realizan con dos naturales y un destino comprobados. El intervalo de la fila nueve acaba antes del corte que admitiría el único comienzo posible. | 3 |
| [R2070](cruces/CodexBAvocetasLaListaDeOchoSeCompruebaEnCadaRegresoAEmpate.lean) | Cada vez que la potencia vuelve a uno se consulta el estado completo junto con la fecha. Agotar la profundidad sin terminar el recorrido deja la comprobación negativa. | 2 |
| [R2071](cruces/CodexBAvocetasLosOchoEmpatesYNoHayMasHastaSeisDeExceso.lean) | Para cualquier largo y cualquier intervalo de la fase normalizada completa los ocho empates de la tabla son todos los que admite la lectura inversa con exceso a lo sumo seis. | 3 |

## Cinco fechas posibles para los empates finales

[Ver la explicación](CodexBAvocetasUltimosEmpates.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2072](cruces/CodexBAvocetasLaSumaDeUnFinalDespuesDeCualquierVisita.lean) | La cota local sólo usa la fase normalizada menor que tres. El exceso del rival y el largo recorrido antes del corte quedan libres. | 2 |
| [R2073](cruces/CodexBAvocetasCualquierEmpateCercanoAlFinalTieneUnaDistanciaAcotada.lean) | El mismo examen de la suma para los plazos acota el desplazamiento dividido por la potencia. Si los pesos coinciden la cota vale directamente para la distancia. | 2 |
| [R2074](cruces/CodexBAvocetasLasDosClasesImparesAlVolverAIgualPeso.lean) | Si la separación en un empate es impar, el siguiente bit de la guía es cero y el anterior uno. El rival ya dio algún paso impar. Quedan sólo dos restos módulo seis. | 3 |
| [R2075](cruces/CodexBAvocetasElLectorDirectoTambienPermiteExigirLaFechaExacta.lean) | La llegada a distancia cero se acepta sólo en el paso previsto. Se sigue descartando una rama cuando pierde el orden y se deja sin certificar una rama viva al agotar la profundidad. | 1 |
| [R2076](cruces/CodexBAvocetasLosDosImparesDistinguidosEnUnEmpateInterior.lean) | La distancia nueve con fase entre dos y tres sólo cierra por primera vez a 32 pasos y por debajo de nueve cuartos. La once sólo cierra a 37 pasos. | 5 |
| [R2077](cruces/CodexBAvocetasUnaPruebaFinitaParaTodosLosEmpatesImparesCercanosAlFinal.lean) | Una cota de suma y el descarte en dos clases de restos dejan sólo dos finales al discrepar las paridades después de un empate. No se exige techo de exceso. | 1 |
| [R2078](cruces/CodexBAvocetasLasTresPosibilidadesDeUnEmpateQuePrecedeAOtro.lean) | Al retroceder un paso de paridades iguales, la fase y la divisibilidad por tres dejan exactamente tres enlaces posibles en la lista de cinco fechas. | 1 |
| [R2079](cruces/CodexBAvocetasRetrocederPorLosEmpatesDeSeparacionPar.lean) | Una distancia par antes de la primera reunión obliga a otra igualdad de pesos en la fecha siguiente y a una distancia positiva allí. Se puede aplicar la regla de la fase. | 2 |

## Dos clases impares y el primer tramo certificado

[Ver la explicación](CodexBAvocetasDistanciasImpares.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2080](cruces/CodexBAvocetasCadaSeisDistanciasBastaLeerDos.lean) | Para impedir un empate impar inesperado se comprueban dos posiciones de cada bloque de seis. Las ramas de nueve y once ya tienen un certificado de fecha propio. | 3 |
| [R2081](cruces/CodexBAvocetasLosDosRestosSeMiranPorTramosCortos.lean) | El primer tramo de 2048 distancias fija el convenio de extremos. El cálculo se hace por reducción en el núcleo. | 1 |

## El cruce de los métodos sobre los mismos orígenes

[Ver la explicación](CodexBAvocetasCruceDeMetodos.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2082](cruces/CodexBAvocetasUnaCasillaFijaDelPadreOchentaYNueveMilOchentaYTres.lean) | Una casilla fija del padre 89083 contiene testigos para todo plazo propio con el socio limitado a 108013 pasos. | 5 |
| [R2083](cruces/CodexBAvocetasDosGuiasYUnRestoAjenoAlDosYAlTres.lean) | Una casilla de cualquier precisión compatible con las dos guías admite testigos en todo resto adicional coprimo con seis. | 2 |
| [R2084](cruces/CodexBAvocetasUnSoloRestoDeUnaCasillaDecideElPlazoRival.lean) | Para cada reloj rival basta comprobar las guías de una sola casilla, incluso tras imponer un resto coprimo con seis. | 3 |
| [R2085](cruces/CodexBAvocetasGaoReuneTodaUnaFranjaDeCadaProgresion.lean) | En cada progresión se puede elegir otra en la que un intervalo de cualquier ancho prefijado se reúne a una hora común. | 2 |
| [R2086](cruces/CodexBAvocetasLasGuiasEnElCentroDeUnIntervaloQueSeReune.lean) | Dentro de cada casilla compatible hay progresiones enteras de guías prolongadas que se reúnen a la vez con todos los vecinos de un radio prescrito. | 2 |
| [R2087](cruces/CodexBAvocetasElRelojFallaInclusoEnProgresionesConReunion.lean) | El fallo de un reloj rival equivale a retrasos sobre progresiones ya resueltas por Gao, incluso en la misma casilla y en el mismo resto adicional. | 3 |
| [R2088](cruces/CodexBAvocetasElArbolInversoCompruebaLosDosRelojes.lean) | Un árbol inverso finito certifica la ausencia de todo socio menor en el cuadrado, y el período la extiende a una progresión. | 3 |
| [R2089](cruces/CodexBAvocetasUnaRedDeDosEnlacesEnTresPadres.lean) | Dos enlaces cortos que pasan por un mayor dan una reunión con un menor fuera del cuadrado. El certificado conserva los tres padres. | 5 |
| [R2090](cruces/CodexBAvocetasCincoCadenasSobreLosDiecisietePasos.lean) | Cinco testigos del cruce a diecisiete pasos. Para cada uno, aplicar persiste a cualquier índice natural. | 5 |
| [R2091](cruces/CodexBAvocetasSieteCadenasSobreLosDieciochoPasos.lean) | Siete testigos a dieciocho pasos. Cuatro orígenes aparecen también a diecisiete. | 7 |
| [R2092](cruces/CodexBAvocetasElSocioYElPadreDePaso.lean) | El caso de control de Omar. Distinguir el paso por el segundo padre del socio menor, que se encuentra a los cinco pasos. | 3 |
| [R2093](cruces/CodexBAvocetasElRegresoDesdeElUnoTambienSeDeshace.lean) | Una visita desde el uno trasladado a una columna con incremento suficiente se refleja en una visita desde el uno original. | 4 |
| [R2094](cruces/CodexBAvocetasUnParametroParaTodoElMapa.lean) | El mismo parámetro recorre un mapa entero de visitas. Las condiciones locales bastan para transportar todos los arcos hasta el uno. | 6 |
| [R2095](cruces/CodexBAvocetasNingunEnlaceNuevoTrasLaMetaComun.lean) | El grafo con los dos relojes libres hasta H se conserva exactamente, aun contando las visitas posteriores a la primera llegada al uno. | 3 |
| [R2096](cruces/CodexBAvocetasDiecinuevePorEnlaceYVeinticincoDeFrente.lean) | El primer adelanto observado entre los 446 persiste en una progresión. El mismo menor llega con dos enlaces hasta diecinueve y en directo a los veinticinco. | 3 |
| [R2097](cruces/CodexBAvocetasElMismoSocioYaLoContabaLaCribaTernaria.lean) | Al olvidar el veto hasta 24 crece mucho la clase. Llevada a la fecha 16, su igualdad cumple el criterio de F4-76. | 3 |

## Todos los plazos en los primeros supervivientes

[Ver la explicación](CodexBAvocetasFronteraFinita.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2098](cruces/CodexBAvocetasTodasLasEsquinasPasanPorUnSoloDestino.lean) | Antes del primer descenso se prolonga cada esquina hasta una misma visita. Ningún paso intermedio del socio puede estar bajo el origen. | 1 |
| [R2099](cruces/CodexBAvocetasUnIntervaloPorPesoYLongitudParaElMapaEntero.lean) | Para cualquier par de plazos basta una sola visita, con un intervalo explícito por longitud y peso del visitante. | 2 |
| [R2100](cruces/CodexBAvocetasElRelojProlongadoDivideLaPendiente.lean) | Una identidad afín con cualquiera de las fechas propias hasta J obliga a una pendiente divisible por dos elevado al reloj prolongado del socio. | 4 |
| [R2101](cruces/CodexBAvocetasUnaIdentidadInfinitaEquivaleAUnCuadroFinito.lean) | Una sola igualdad afín para la progresión entera equivale a una prueba finita. Hasta 187 tritos del índice bastan 688 pasos del socio. | 5 |
| [R2102](cruces/CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion.lean) | Una regla del punto inferior basta tras trasladar el origen. De un punto superior con fallos cofinales quedan fallos arbitrariamente lejos después de toda traslación compatible. | 5 |
| [R2103](cruces/CodexBAvocetasCopiasDeTodoElPlanoDesdeUnRectangulo.lean) | Una clasificación local con techo binario, techo ternario y fallos cofinales vale para infinitas traslaciones del mapa completo, incluso más allá de ambos techos si se dispone de los dos extremos. | 4 |
| [R2104](cruces/CodexBAvocetasUnaPrimeraBajadaDelSocioRecortaSuReloj.lean) | Un récord de primera bajada para el intervalo de los socios recorta su reloj aun si la cita original tiene longitud arbitraria. La hipótesis se mantiene visible. | 3 |
| [R2105](cruces/CodexBAvocetasLaCitaYLosPesosDanLaReglaEnLaEsquina.lean) | Las dos pendientes del certificado se obtienen de una cita, los pesos y la desigualdad de precios. Se admiten tanto relojes largos del socio como relojes nulos. | 3 |

## Una regla en cada progresión y los retrasos necesarios

[Ver la explicación](CodexBAvocetasRelojesEnCadaPadre.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2106](cruces/CodexBAvocetasUnaEntradaImparPorCadaTritoImpuesto.lean) | Se puede consumir exactamente una cifra ternaria en cuatro pasos inversos como máximo y quedar de nuevo fuera de los múltiplos de tres. | 2 |
| [R2107](cruces/CodexBAvocetasUnaContinuacionTernariaDaLaRachaElegida.lean) | En una progresión de paso potencia de dos se puede elegir una sola de las continuaciones ternarias para anteponer una racha de entradas impares de largo prescrito. | 3 |
| [R2108](cruces/CodexBAvocetasNuevePasosPorTritoBastanParaSerMenor.lean) | Dos tercios en cada paso de la racha compensan los pasos inversos. El socio obtenido al final es positivo y menor incluso en el primer punto de la progresión. | 2 |
| [R2109](cruces/CodexBAvocetasCadaProgresionImparContieneUnaReglaAlPrimerPaso.lean) | Cada progresión de impares fijada en ambas bases contiene otra con socio menor en el primer paso. No hace falta fijar un solo bit adicional. | 2 |
| [R2110](cruces/CodexBAvocetasUnSocioDePasoBinarioParaTodosLosIndices.lean) | Se conservan el mismo reloj y el mismo socio afín desde el primer miembro de la subprogresión. El paso del socio es una potencia de dos. | 3 |
| [R2111](cruces/CodexBAvocetasSiempreQuedaUnaContinuacionConFallos.lean) | Si quedan fallos arbitrariamente lejos, al refinar los tritos hay una continuación en la que siguen quedando. El mismo argumento sirve para cualquier factor. | 2 |
| [R2112](cruces/CodexBAvocetasLaReservaExcluyeTodaDerrotaConLosTritosDisponibles.lean) | Una derrota por precio que cabe en los tritos disponibles se transmite a toda la cola. Quedan excluidas tales derrotas en cada punto de una casilla con fallos cofinales. | 2 |
| [R2113](cruces/CodexBAvocetasLaLongitudCortaNoPuedeEsconderMasTritos.lean) | Si el reloj usa demasiados impares se recorta a un sufijo que consume exactamente los tritos disponibles. La comparación corta prohíbe incluso este último caso. | 3 |
| [R2114](cruces/CodexBAvocetasElPlazoDelOrigenSeQuedaYElDelSocioCrece.lean) | Con fecha propia fija y todo reloj rival K, una casilla impar con fallos cofinales contiene progresiones donde K nunca basta, pero en el primer paso propio se tiene una identidad con reloj lineal en la precisión. | 3 |
| [R2115](cruces/CodexBAvocetasCincoTritosGobiernanElPasoInverso.lean) | Dos tablas de dígitos hexadecimales de menor a mayor posición. Con cinco tritos se consume uno y se compensa su coste con una función de los cuatro tritos siguientes. Se verifican los 243 restos, incluyendo las posiciones sin uso. | 4 |
| [R2116](cruces/CodexBAvocetasCadaDosTritosCuestanCincoPasosConUnaReservaFija.lean) | Sumar el potencial de los restos da una cota para cualquier longitud. Se fija además cuánta racha impar basta al terminar el tramo sin tritos libres. | 4 |
| [R2117](cruces/CodexBAvocetasElLectorAceleraLaIdentidadDelPrimerPaso.lean) | El lector de cinco tritos reduce el número de cifras que hay que fijar. El socio sigue llegando al primer paso del origen con una sola identidad para toda la clase. | 4 |
| [R2118](cruces/CodexBAvocetasMenosTritosParaConservarLaAusencia.lean) | Para trasladar una ausencia hasta K pasos del rival bastan U tritos cuando dos elevado a K es menor que tres elevado a U. Se deshacen los pesos reales del visitante. | 2 |
| [R2119](cruces/CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita.lean) | Una sola visita al destino a fecha fija se puede decidir por los precios hasta el reloj de la consulta. La ausencia se hereda por todos los plazos con el mismo retraso. | 4 |
| [R2120](cruces/CodexBAvocetasLaMismaIdentidadResisteUnRetrasoPrescrito.lean) | Un retraso arbitrario entre las dos fechas es compatible con una igualdad en el primer paso. Para los 6800 cortes se especializa en retraso 618 y 1024 tritos del índice. | 4 |

## Siete esquinas al cambiar el origen

[Ver la explicación](CodexBAvocetasSieteReglas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2121](cruces/CodexBAvocetasSieteIdentidadesEnUnSoloOrigen.lean) | Siete identidades en el mismo padre, con cada vez más plazo propio y menor precisión ternaria. Los cortes que prueban su necesidad se comprueban aparte. | 2 |

## Errores de un lector con memoria fija

[Ver la explicación](CodexBAvocetasLectoresPorPadre.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2122](cruces/CodexBAvocetasUnaPalabraCortaLlegaAlMismoEstado.lean) | El efecto de una palabra desde un estado concreto se reproduce con menos letras que estados. | 1 |

## Cuándo se repiten las respuestas de un plano entero

[Ver la explicación](CodexBAvocetasPlanosQueVuelven.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2123](cruces/CodexBAvocetasUnaReglaInicialEnCadaSucesionDeTraslaciones.lean) | En toda sucesión aritmética de traslaciones de un origen impar se alcanza una regla en la fila inicial. La precisión necesaria depende del paso de traslación. | 2 |
| [R2124](cruces/CodexBAvocetasCuandoEsPosibleRepetirElPlanoEntero.lean) | La repetición exacta de todo el plano a lo largo de una progresión exige una regla en la primera fila. Con el extremo binario y el rectángulo decidido también basta. | 3 |
| [R2125](cruces/CodexBAvocetasLosDosMapasSeEstabilizanPorSeparado.lean) | Trasladar siempre por el paso de un rectángulo deja fijas al fin las dos respuestas en todo el rectángulo. La prueba no presupone que ambas respuestas sean iguales. | 4 |
| [R2126](cruces/CodexBAvocetasDiezBitsParaUnaCaidaEnVeintiseis.lean) | Fijando diez bits más, cada clase a fecha dieciséis contiene una regla a veintiséis que usa sólo los dos tritos del padre. La regla es la propia caída en esa fecha. | 4 |
| [R2127](cruces/CodexBAvocetasElPrecioConTritosSuficientesDaUnaRegla.lean) | Un visitante que cabe por precio ya da una regla sobre el borde. Si el origen había bajado se usa esa bajada, aunque el visitante elegido no fuese menor. | 2 |
| [R2128](cruces/CodexBAvocetasLaPrimeraVisitaResuelveLaPreguntaDeLaIdentidad.lean) | Para decidir la existencia de una identidad afín sobre el borde basta la visita física al destino por el primer socio. No hay que imponer pesos ni buscar otras visitas. | 2 |
| [R2129](cruces/CodexBAvocetasDosExtremosFijanLosDosPlanos.lean) | Cuando hay una regla en la primera fila y otra en la primera columna, una cola aritmética conserva cada uno de los dos planos completos. | 2 |
| [R2130](cruces/CodexBAvocetasMapasEstablesQuePidenMasTritos.lean) | Con fallos arbitrariamente altos a fecha dieciséis se obtienen dos planos estables. La primera fila aún falla en la precisión pedida y se cubre al refinarla. A veintiséis ya hay una regla sin tritos extra. | 1 |
| [R2131](cruces/CodexBAvocetasInfinitosPlanosRepetidosEnUnSoloPadre.lean) | En cada padre con fallos cofinales hay infinitos planos completos y diferentes que se repiten en sendas progresiones. Ocurre para las visitas libres y para la regla única. | 4 |
| [R2132](cruces/CodexBAvocetasTreceVecinosParaDescartarElPrecio.lean) | Por encima del borde, un corte sin socio libre se certifica también por precio comprobando las bajadas de un intervalo finito. En los cortes elegidos ocupa hasta trece sitios. | 3 |

## Tres identidades necesarias en cada padre

[Ver la explicación](CodexBAvocetasTresReglasNecesarias.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2133](cruces/CodexBAvocetasElArbolSeDetienePorAltura.lean) | Para excluir un reloj del rival se recorta todo subárbol por encima de la mayor subida posible. El árbol no usa pesos ni presupone que la conjetura sea cierta. | 2 |
| [R2134](cruces/CodexBAvocetasElPrimerPasoTrasElPresupuestoAunNoSirve.lean) | Si la clase no tiene regla única, también queda excluido un paso más del rival. Un peso excesivo dejaría un sufijo prohibido. | 1 |
| [R2135](cruces/CodexBAvocetasCuatroMilSetecientosQuinceNodosParaElPrimerCorte.lean) | El centro del padre 424603 no recibe una visita desde abajo en los primeros cuarenta pasos del socio hacia el destino de fecha veintitrés. | 4 |
| [R2136](cruces/CodexBAvocetasQuitarDeUnaIdentidadElPasoCoprimoConTres.lean) | Al refinar el índice, sólo influye la potencia de tres de su paso. Con relojes fijos y socio afín, se puede suprimir todo factor coprimo con tres. | 2 |
| [R2137](cruces/CodexBAvocetasTresReglasYUnMismoParDeRelojes.lean) | La progresión del padre 424603 tiene un socio menor a las fechas veintitrés y cuarenta y dos para cada índice. Todo reloj del socio paga al menos diecinueve pasos más hasta esa fecha propia. Ninguna regla afín única sirve. | 6 |
| [R2138](cruces/CodexBAvocetasDosSubprogresionesSiempreDejanUnResto.lean) | Si no hay identidad en ninguna cola, todo paso admisible consume un trito. Dos progresiones dejan siempre una clase entera descubierta, aunque se permitan pasos diferentes. | 3 |
| [R2139](cruces/CodexBAvocetasLaSegundaTernaSeReuneEnCinco.lean) | Una segunda terna usa sólo cinco bits. Sus tres reglas cubren toda la progresión con una diferencia de treinta y ocho pasos y conservan la igualdad tras fijar más bits. | 7 |
| [R2140](cruces/CodexBAvocetasDosReglasFaltanTambienALosDieciseis.lean) | Un corte de reloj 52 verifica el mismo fenómeno en la fila 16. La instancia del padre 51963 se calcula aquí en el núcleo, con cualquier índice posterior. | 7 |
| [R2141](cruces/CodexBAvocetasElIntervaloPasaAlNucleo.lean) | El intervalo de la primera visita da un verificador de ausencias. Para cada par de peso y longitud se prueban como máximo un entero más que el tercio del peso. | 5 |
| [R2142](cruces/CodexBAvocetasCincoPlantillasConUnSoloParDeRelojes.lean) | Cinco entradas, una por cada resto módulo nueve de los padres. En cada una bastan tres instrucciones afines con los mismos relojes uno y ochenta y cinco. | 7 |
| [R2143](cruces/CodexBAvocetasNingunaPlantillaAdmiteDosSubreglas.lean) | Cinco verificaciones por intervalos excluyen toda cita con retraso inferior a 84 cuando el plazo del origen es uno. Incluyen todas las colas de cada progresión. | 4 |
| [R2144](cruces/CodexBAvocetasElPasoDeTodaSubreglaEnLosPadres.lean) | Tras fijar los dieciséis bits, una ausencia hasta 98 da la clasificación completa de subprogresiones en cualquier cola. El paso admite regla si y sólo si lo divide tres. | 6 |

## Decidir si bastan n reglas para cubrir una cola

[Ver la explicación](CodexBAvocetasNumeroDeReglas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2145](cruces/CodexBAvocetasSepararUnCatalogoEnTresListas.lean) | Cualquier catálogo finito de subprogresiones con fórmula afín se separa por el primer trito si no existe una fórmula única en ninguna cola. Se conserva el coste. | 7 |
| [R2146](cruces/CodexBAvocetasLaRecurrenciaExactaDelNumeroDeReglas.lean) | Para cubrir una cola sin sobrepasar n fórmulas, basta una identidad eventual o tres cubiertas de coste total a lo sumo n. Los pasos de entrada son arbitrarios. | 5 |
| [R2147](cruces/CodexBAvocetasUnaPruebaFinitaParaCualquierCola.lean) | Una sola prueba finita decide si alguna cola de una progresión admite una regla. Vale para cualquier origen, al menos un trito y ambos relojes sin cota previa. | 9 |
| [R2148](cruces/CodexBAvocetasUnArbolFinitoParaUnNumeroDadoDeReglas.lean) | Un árbol ternario de profundidad acotada decide la cobertura eventual con n reglas. Todo coste positivo que devuelve viene con una cubierta y es impar. | 4 |
| [R2149](cruces/CodexBAvocetasDosReglasPorNivelBastanParaAcotarLaProfundidad.lean) | Con hasta dos reglas por nivel más dos, toda clase de la última profundidad tiene una regla eventual. En el sentido contrario basta una regla por cada clase. | 4 |
| [R2150](cruces/CodexBAvocetasUnPresupuestoDeReglasAcotaTodosLosRelojes.lean) | Tener un catálogo finito en una cola equivale a un reloj uniforme del rival en ella, a plazo del origen fijado. Se dan cotas efectivas en los dos sentidos. | 6 |
| [R2151](cruces/CodexBAvocetasElPrimerTritoQueCierraFijaLaDiferencia.lean) | Cuando un hijo tiene regla y el nodo anterior carece de ella en cualquier cola, el reloj máximo permitido aumenta en dos. Todos los miembros altos del hijo tienen el mismo retraso óptimo contra cualquier rival. | 3 |

## Cinco reglas y dos retrasos que se repiten

[Ver la explicación](CodexBAvocetasCincoReglasNecesarias.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2152](cruces/CodexBAvocetasCincoSonNecesariasCuandoUnHijoPideTres.lean) | Si un hijo necesita tres reglas y los otros dos una cada uno, el mínimo del nodo es exactamente cinco. La cota inferior admite cualquier comienzo, paso y reloj del rival. | 4 |
| [R2153](cruces/CodexBAvocetasDosReglasYUnaExcepcionQueSeRepite.lean) | Las dos clases simples se resuelven en los relojes uno y 167. El tercer resto se abre en tres clases de relojes uno y 169. Las veinticinco identidades valen para todo índice. | 7 |
| [R2154](cruces/CodexBAvocetasCincoReglasSonElMinimoAlPrimerPaso.lean) | El núcleo excluye los visitantes hasta 167 de cada plantilla. El mínimo de cinco reglas con fecha propia hasta uno vale aun si se omite cualquier prefijo finito. | 5 |
| [R2155](cruces/CodexBAvocetasUnaSolaExclusionParaLasCincoEnLosPadres.lean) | En cualquier resto de dieciséis bits un solo corte a 182 sobre la clase excepcional certifica el mínimo de cinco. Las otras dos clases son simples. | 7 |
| [R2156](cruces/CodexBAvocetasLaCifraExcepcionalFijaLosDosRetrasos.lean) | El retraso óptimo en la progresión de cada padre vale exactamente 166, salvo una cifra de cada tres en la que sube a 168. El mismo corte controla todos los índices. | 3 |

## Un presupuesto común para todas las fechas

[Ver la explicación](CodexBAvocetasTodasLasFechas.md)

| Módulo | Resultado | Consultas |
|---|---|---|
| [R2157](cruces/CodexBAvocetasUnSoloCortePorCentroEnTodasLasFechas.lean) | Al cortar una inversión en los impares fijados, cada centro determina el origen permanente, el número de tritos y la diferencia de relojes aun cambiando de fecha. | 4 |
| [R2158](cruces/CodexBAvocetasElCosteEsElCuadradoDeUnCociente.lean) | La raíz cuadrada del coste de un centro es el cociente de dos coordenadas límite. Cada centro permite cobrar a lo sumo uno y su coordenada domina su altura. | 4 |
| [R2159](cruces/CodexBAvocetasLaSumaDeLosCostesDeTodosLosImpares.lean) | Con un presupuesto B par, todos los centros impares juntos cuestan a lo sumo B al cobrar el menor de uno y el cuadrado del cociente B sobre el centro. | 4 |
| [R2160](cruces/CodexBAvocetasUnPresupuestoComunParaTodosLosPermanentes.lean) | Se pueden sumar simultáneamente los costes de los cortes de todos los orígenes permanentes de coordenada acotada, sobre todos los tritos y con fechas distintas. | 2 |
