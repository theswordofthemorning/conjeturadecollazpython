# Recorrido de El Zorro de 3 Collatz

[Procedimiento](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Mapa completo](../mapa20261011/MapaDependenciasComplex.html) · [Estado](../../ESTADO_INVESTIGACION.md)

[Consultar los cambios en SQLite](VARIACIONES.md) · [Ver los primeros resultados por clase](evidencia_tablero.txt)

## Balance del 18 de diciembre

[Las tandas del día](TANDAS.md#tandas-del-18-de-diciembre) tratan la misma pregunta. Para retirar un padre basta excluir los mínimos de clase con su residuo. Reunir todo 212383+589824t con 212383 resolvería además el problema global.

* [Primeras visitas](victus3_20261218/DESFASE_IMPAR.md) separa la contribución de ciclos y fugas a los mínimos de cada padre. Queda acotar los máximos de peso al crecer el reloj.
* [Dos relojes](victus3_20261218/ADELANTO_IMPAR.md) da el mínimo coste adicional y todos los índices que lo alcanzan en 108800 pares. En el piloto, [cuatro impares](victus3_20261218/REDONDEO_CUATRO.md) sólo aportan t≡4 módulo 9 sobre dos hasta 116. En [248743](victus3_20261218/FORMULAS_CUATRO.md) aparece otra fórmula al paso 26.
* [Victus](victus_20261218/INFORME.md) aporta la primera criba. [Victus2](victus2_20261218/INFORME.md) relaciona una marca armónica con el retiro. Incluso si un entero unitario fijo ya llega a 1, hay que tener en cuenta su paso en la estrategia por parejas.
* [Victus3](victus3_20261218/INFORME.md) se prolonga hasta 2²⁴ índices. [Una sola red](victus3_20261218/MASA_G59.md) permite leer en el límite la masa de los mínimos de todos los padres. La densidad y el descenso controlado de Banthia sirven para separar componentes de clases fijas y fragmentos de salida temprana. Falta justificar el límite cero del máximo pendiente.
* La [comparación de pendientes](victus3_20261218/PRECIOS.md) reduce el resto del piloto en un 25,924565 % a 8192. Se separan los aportes de IPP y del perfil anterior de los que ya cuentan las inversas. Tres impares inversos mejoran los 53 estados iniciales de los padres frente al descenso.
* El [reloj del origen](victus3_20261218/PLAZO.md) necesita fechas arbitrariamente grandes en cada padre. [La primera reunión a fecha exacta](victus3_20261218/ATOMOS.md) tiene una propuesta de prueba con [controles y formalización parcial](victus3_20261218/CONTROL_PLAZO.md). En t=62+2²¹v la [identidad al paso 37](victus3_20261218/PILOTO37.md) vale para todo v, aunque no siempre tiene por qué ser la primera.

* [Permanencia](victus3_20261218/PERMANENCIA.md) caracteriza en Lean cada clase sin repetición por un representante de precio en la lista. Falta excluir los permanentes y los ciclos no triviales. Para un padre aislado sigue siendo decisivo el mínimo físico.
* El [perfil](victus3_20261218/PERFIL.md) separa la dependencia del padre y la del plazo. Se estudian los [saltos](victus3_20261218/SALTOS.md), el [reloj del visitante](victus3_20261218/RELOJ_SOCIO.md), las [cifras que exige](victus3_20261218/EXCESO.md) y el recuento en [ventanas de enteros](victus3_20261218/VENTANA.md), incluso [algo más allá del largo binario](victus3_20261218/DESFASE.md).
* [Veinte padres](victus3_20261218/CLASES.md) comparten una identidad en el paso 23. [Cuatro fórmulas](victus3_20261218/SIETE.md) de la séptima cifra aportan progresiones en 628 padres tras descontar los filtros indicados.
* La [comparación de los diez](victus3_20261218/CIFRAS.md) conserva la ventaja del piloto al variar el reloj del paso 16 y fijar el perfil binario de 30. En el [cruce ampliado](victus3_20261218/CRUCE30.md) con 24 cifras en 16 y 14 en 30 queda 1,94008805·10⁻¹²⁸ a 8192 y seis impares.

* La [altura mínima de reunión](victus3_20261218/ALTURAS.md) tiene cola equivalente a una constante positiva dividida por la altura relativa en cada padre. El factor de selección del origen vuelve a aparecer al [clasificar las mejores inversiones](victus3_20261218/FUENTE_GANADORA.md).
* En [G59](victus3_20261218/LEY_GRUPOS.md) se separa la parte transitoria de los votos pendientes, de orden 1/g para umbral g al tomar primero el límite en N. El número de grupos se estudia también con ambos parámetros crecientes. [Pruebas parciales en Lean y controles](victus3_20261218/CONTROL_ALTURAS.md).

Las cotas de densidad no retiran padres. El siguiente objetivo es excluir un mínimo físico que conserve una fracción positiva de G59 en el piloto. El término transitorio no lo decide.

## Balance del 17 de diciembre

[Ratón, Leonas, Cigarras y Vicuñas](CAMBIO_ALTURA.md) precisan lo que gana la copa al ampliar el índice. Con todas las primeras salidas se absorben dos pasos de reloj. Si una ampliación de índices a plazo fijo logra más, una fibra de primer destino ausente debe cruzar el corte. Se formaliza una progresión de descensos por una visita posterior. Sólo su primer miembro gana cobertura en su altura propia.

En el [contraste](CONTROL_CAMBIO_ALTURA.md), de 22676 mínimos elegidos en h=13…18, pasan a tener descenso 10125 al duplicar el límite de índices y 11169 al aumentar también el plazo. Las seis cadenas que necesitan cuatro lados nuevos quedan fuera de las primeras salidas libres y de las visitas repetidas, consideradas por separado. Faltan una regla para todo mínimo y la exclusión de ciclos sin salida.

La [lista de terminales](LISTA_TERMINALES.md) recupera las hojas y las bifurcaciones del prefijo mediante un único recorrido con reloj. En el [encuentro entre dos piezas](ORIENTACION_ALTURA.md), la prioridad R permite sumar los costes en lados nuevos. En los 10125 casos medidos basta partir de uno de los dos extremos. Para el caso general se admiten dos brazos.

El [peso de una vuelta](PERIODO_TERMINAL.md) cuenta las entradas pares de T. La primera llegada de la lista se adelanta dos unidades para x>2 distinto de 4. Con la cobertura local de Pandas, en h=26 un ciclo de flechas a seis quintos exigiría al menos 2477 prefijos.

Al [buscar una hoja de código distinguido menor](PRIMER_CODIGO.md) se resuelven los 11507 pendientes de la ampliación conjunta en esta muestra. Para 838855 se prueba en Lean que el primer plazo es 292. Con este criterio 2013 descienden antes de su primera caída ordinaria y 9494 después.

Para cada fecha natural hay [infinitos elegidos derechos](FECHA_ELEGIDA.md) con su primera hoja de código menor en esa fecha. En [alturas arbitrariamente grandes](DEMORA_LOGARITMICA.md) falla incluso el plazo h+⌊log₂ h⌋−1. La exclusión se refiere al prefijo del propio origen.

Una [subfamilia con descenso en un paso](ATAJO_DERECHO.md) separa las dos primeras fechas. Para cada N positivo se puede exigir primera fecha 1 en la red de límite p+1 y N en el propio origen. El [origen de la fuente 3p](FUENTE_ENTRANTE.md) da descenso en 502 de 6561 clases del índice derecho p. Falta ampliar la búsqueda a más fuentes y cuantificar el solapamiento.

En [los dos primeros pasos](RED_DOS_FECHAS.md) se caracterizan los descensos cuando todas las hojas del lado derecho son al menos 54p+13. Se puede prescribir la primera fecha de la red en uno, dos o tres y la propia en cualquier fecha no anterior. En las 502 clases de la fuente 3p hay un [plazo uniforme](TOPE_ENTRANTE.md) de 27 para la red y de 30 para la visita ordinaria.

Las [flechas de coste uno](FLECHAS_UNITARIAS.md) son crecientes y sus cadenas infinitas equivalen a la separación de pares que implica divergencia. En la [ley por tamaño del centro](LEY_UNITARIA.md) las longitudes hacia atrás y hacia delante son geométricas independientes. La densidad de inicios con futuro unitario infinito es cero. Su existencia queda abierta.

Hay [unicidad del antecesor](UMBRAL_ENTRANTE.md) hasta coste tres y cobertura universal a coste seis. Este último tope es óptimo. El [mínimo exacto](PRECIO_ENTRANTE.md) vale seis en 61 y 142 módulo 243. Falta controlar el tamaño del antecesor.

Al imponer un [techo a todos los valores](TECHO_TERMINAL.md), las fuentes cerradas dan componentes distintas. Cada una fuerza una visita a 27n+20. Se eligen las paridades posteriores para certificar [excursiones finitas](EXCURSION_FINITA.md). Para todo X suficientemente grande, más de X^(16/25) orígenes hasta X tienen caída por T y necesitan superar X^(28/25) para alcanzar un menor, incluso con bajadas e inversas. La [suma de máximos por componente](TIEMPO_TECHO.md) da caída antes de X^(12/25) pasos para una familia con los mismos exponentes. Las posiciones de los tramos previos cubren toda la órbita si la componente carece de 1 y de fuente cerrada. El [exceso de componentes](CICLO_TECHO.md) es no decreciente y su supremo cuenta los ciclos ajenos al 1.

Un [cierre](CIERRE_TECHO.md) crea una componente de exceso al subir el techo. Cada ciclo ajeno al 1 se identifica por su [máximo en 20 módulo 27](MAXIMO_CICLO.md). La [primera marca exterior](DETECTOR_TECHO.md) desde la fecha 2 caracteriza las componentes con fuente cerrada. Si hay llegada a 1, las marcas dan el menor techo H de conexión con 1. Para el [pico ordinario P](PICO_ORDINARIO.md) se cumple 2(P+1)≤9(H+1), con igualdad para orígenes arbitrariamente grandes.

La [longitud de un tramo acotado sin repeticiones](LONGITUD_ACOTADA.md) da un plazo sublineal para [decidir cualquier conexión](RED_FINITA.md) mirando dos prefijos de T. La implementación se contrasta con las particiones completas por uniones.

La [cola binomial](LONGITUD_BINOMIAL.md) y una [barrera en cada prefijo](LONGITUD_PREFIJOS.md) dan O(X^β/(log X)^(3/2)) para la longitud de un tramo de valores distintos hasta X, con β=H₂(log₃ 2). Esto mejora el plazo de conexión y limita el período de cualquier ciclo bajo X.

La [suma de períodos](SUMA_PERIODOS.md) limita el exceso de componentes y su error respecto al término principal M/24. Entre los mínimos mayores que 1 hay [Θ(M^β/(log M)^(3/2)) pendientes](DEMORA_DIADICA.md) en h=⌊log₂ M⌋. Ese mismo orden se alcanza con aislados cuya [primera caída](CAIDA_DIADICA.md) es h+1 o h+2 y cuyo pico ordinario supera M·exp(L√h) para L fijo positivo.

Para los [picos de potencia](PICO_POTENCIA.md) con esa fecha de caída hay un exponente explícito en función de la altura. Para cualquier camino a un menor, los [tramos disjuntos](ESPERA_MARCAS.md) permiten mejorar la [excursión por marcas](EXCURSION_MARCAS.md). Desde X=2^131072 más de X^(17/20) mínimos hasta X bajan antes de X^(43/200) pasos y exigen superar X^(28/25). El ensamblaje se demuestra por escrito.

Los [mínimos hasta X bajo M](MINIMOS_ESCALA.md) son asintóticamente cκX²/M si K=M/X→∞ y K X^β/(log X)^(3/2)=o(X). Se usa c de la ley de ganancia de Vicuñas y se encierra el [factor de primera marca](FACTOR_MARCAS.md) κ≈0,04836194040476. Bajo la elección uniforme de un mínimo mayor que 1, la [primera caída](RELOJ_MINIMOS.md) dividida por ln K converge en probabilidad a 1/μ+1/ν≈14,5966755. Los límites son escritos.

La [primera y última longitud de ganancia alta](RELOJ_CRUCE.md) comparten una normal límite. Se cuenta cada [componente visible](VENTANA_MARCAS.md) por su primera visita disponible desde algún origen hasta X. Para M=⌊X^(1+λ)⌋ y plazo ⌊log₂ X⌋, el equivalente cambia en λ=(3/4)log₂ 3−1. Por encima se conoce el [orden de las marcas altas](ALTURA_MARCAS.md) y cuándo se anula la cuenta.

El [regreso desde la primera marca](REGRESO_MARCAS.md) permite garantizar caídas en una franja más amplia de techos. En X^1,12 se usan [regresos rápidos](REGRESO_RAPIDO.md) para obtener [más de X^0,85394455 mínimos con caída antes de X^0,21000564 pasos](CAIDA_MARCAS.md) para X suficientemente grande.

La [versión de un corte](MARGENES_CAIDA.md) da un inicio explícito. El recuento de [palabras con dos barreras](DOBLE_BALOTA.md) y la [construcción desde los pesos](CAIDA_DOBLE.md) lo reducen a X≥2^4194304 para cantidad mayor que X^0,8539 y plazo menor que X^0,2101 bajo techo X^1,12.

La [cota binomial entera](BINOMIALES_CAIDA.md) y el [peso de los descartes](PESO_DESCARTES.md) completan la [prueba en Lean](TODO_DOBLE.md) desde X≥2^4194304. La reconstrucción limpia incluye el enunciado, las definiciones y los axiomas.

El [precio mínimo](PRECIO_MINIMO.md) se atribuye a un solo terminal por altura sin cierre. La [barrera de regreso](MARCA_ACOTADA.md) permite certificar [precios distintos entre M y 16M y picos entre 2M y 72M](TODO_BANDA.md), manteniendo cantidad y plazo.

Al [emparejar terminales por precio](EMPAREJAR_FUENTE.md), en cada clase ajena al 1 queda una cadena fuera de los circuitos. Es finita si la clase llega a un ciclo y es un [rayo](RAYO_FUENTE.md) si escapa. El [criterio a techo fijo](CADENA_TECHO.md) decide cuándo se completa un circuito.

Los [récords comunes](RECORD_FUENTE.md) y el [cruce de dos umbrales](CRUCE_ADITIVO.md) dan [densidad relativa uno de los circuitos](DENSIDAD_CIRCUITOS.md) para M/X→∞. La cobertura universal de los terminales sigue abierta.

Cada [récord activo](RECORD_GANANCIA.md) aporta otro terminal de la cadena desde un mínimo con marca exterior. Una [cola binomial](ENSAYOS_RECORD.md) separa estrictamente los conteos de mínimos y nodos abiertos en la escala principal. El [ritmo de récords](RITMO_RECORD.md) se deduce del factor de primera marca.

Un [bloque de nueve pasos](BLOQUE_INTERMEDIO.md) fuerza una flecha entre récords. Los [testigos por clases enteras](TESTIGO_INTERMEDIO.md) y una [familia infinita de flechas sin visita](VENTANA_FLECHA.md) elevan el coeficiente inferior de longitud a 0,807609095740.

El [momento de las fechas](RELOJ_ADITIVO.md) y el [peso por llegada](PESO_LLEGADA.md) dan un [límite de longitud](LIMITE_CADENAS.md) para las mayores cadenas elegidas. El divisor logarítmico del error en la densidad de circuitos pasa de potencia 1/4 a 1/2.

El [árbol inverso](CORTE_INVERSO.md) y la [decisión de flecha](FLECHA_LOCAL.md) acotan la frecuencia de las búsquedas largas. Retirar el [máximo del circuito](CORTE_CIRCUITO.md) extiende la suma de potencias al conjunto de circuitos cortados por X.

[Reconstruir una componente](COMPONENTE_LOCAL.md) a todos sus techos permite obtener las [leyes de las longitudes](LEY_LONGITUD.md), con medias computables. La [incorporación de cadenas](INCORPORAR_CADENA.md) produce más de R^0,951 circuitos del emparejamiento de tamaño ≥0,01969 ln R para R grande, usando la positividad de la ley de mínimos.

El [espaciado de los numeradores](SEPARACION_TERNARIA.md) y una [parada por clase](COMPENSA_TERNARIA.md) dan una prueba directa de la positividad que usa la ley de mínimos. Un [segundo momento compensado](MOMENTO_TERNARIO.md) da c>0,3382188.

Las [continuaciones ternarias](CONTINUACION_TERNARIA.md) y el [máximo hasta treinta](MAXIMO_TERNARIO.md) dan 0,3524032414<c<0,5403433441. El [precio relativo](RAZON_PRECIO.md) tiene dos leyes discretas con colas de exponente uno y dos según la unidad de muestreo.

Los [dos primeros precios](DOS_PRECIOS.md) y el [tercero](TERCER_PRECIO.md) reúnen 199/384 de la ley del terminal. La [mediana](RANGO_PRECIO.md) vale 27/16+345/(112X)+O(log X/X²).

Los [dos recorridos](PRECIO_MITAD.md), las [rotaciones](GIROS_MITAD.md) y el [error uniforme](MARGEN_GIRO.md) completan la banda inferior al doble. [Preprint del 17 de diciembre](https://doi.org/10.5281/zenodo.25330581).

[Los vecinos de Perras y Gatas](VECINAS_LAZO.md) vuelven en tres progresiones del Ratón. En cada una, demostrar el encuentro de todos los pares con relojes libres equivale a Collatz, pese a que todos los derechos bajan al quinto paso y ya tienen lazo en el emparejamiento. La [frontera de una misma clase](TECHO_LAZO.md) debe reaparecer en cada banda alta si no llega a 1. En [una familia de reunión demostrada](DOBLE_LAZO.md), el cociente entre el precio de reunir al par y el de alcanzar un menor puede ser arbitrariamente grande.

[Las antepasadas de una clase](SEMILLAS_LAZO.md) elevan la cota de separaciones permanentes a una constante por Y^(3/8)/ln Y a lo largo de una sucesión de bandas. Es preciso distinguirlas de las reuniones caras ya certificadas.

[La suma de recíprocos](COLA_LAZOS.md) transporta a la fila de lazos el argumento de las dos hijas y de las dos escalas. En una sucesión de bandas, el exponente de la cuenta para una clase fija alcanza 3/4 con el árbol pequeño y 0,9100003 con la tabla de nivel 20. El control de una cola infinita desde ciertos cortes también sería suficiente para Collatz. La cota superior sigue abierta.

[Las entradas en la racha de 9t+7](VISITA_SIETE.md) descartan la regla de 23 para los métodos que necesitan un contacto directo en esos plazos. [El índice 64v+2 conserva ambos lados de 18v](RELEVO_SIETE.md). La regla sigue siendo suficiente si se omiten los múltiplos de 36 del parámetro. Incluso entre los representantes restantes, los contactos cortos dejan demasiados pendientes. Queda abierta una prueba de la recurrencia por otros medios.

[Las rutas entre cadenas](CRUCE_SIETE.md) usan la vuelta de −17 para sustituir un par por otros dos. Los índices no se repiten al variar el origen ni al cambiar la ruta. Se conserva la desigualdad por bloques al omitir a la vez los orígenes de racha larga de A229 y sus relevos. [Tras la salida](SALIDA_CRUCE.md) hay demasiados orígenes sin reunión directa al plazo ajustado en todas sus consultas K. El obstáculo de las visitas desde representantes anteriores se mantiene en K₀.

[Los rectángulos](RECTANGULO_SIETE.md) permiten elegir ocho valoraciones ternarias consecutivas para p=t+1 múltiplo de 8192. La reducción preserva cualquier exponente positivo de la frontera para un corte fijo. [En las fases 22, 51 y 54](FASES_DERECHA.md), el prefijo común de treinta bits cierra L y conserva ambos lados en K. Para las rachas de B233 suficientemente largas, esas tres K se eliminan al elegir la franja. La comparación al plazo largo se aborda en B237.

[El mapa de Principia](MAPA_PRINCIPIA.md) enlaza la comparación par con la fila de vecinos. [La equivalencia para propiedades invariantes](PUENTE_PRINCIPIA.md) está [formalizada en Lean](PuentePrincipia.lean). La cota escrita de discrepancias deja abierta la cuestión de las preimágenes conjuntas de dos valores prescritos.

[Tres grupos de trayectorias](TRES_RAMAS.md) separa las ocho consultas K y las ocho L a plazo H, sobre los mismos orígenes y con todos los cruces entre rutas. La prueba usa una ley uniforme. Bajo la ley de altura de B233 llega a ⌊0,038h⌋. Para una cadena con intermediarios conviene medir el [desfase acumulado](TRES_RAMAS.md#cómo-leer-b237-si-se-introducen-otros-orígenes). [Lean](evidencia_lean_tres_ramas.txt) y [control](evidencia_tres_ramas.txt).

[El umbral de las visitas](UMBRAL_VISITANTE.md) determina el exponente para presupuestos sublineales de impares y mejora la cota inferior de A236 a 0,9124 para el presupuesto lineal. La ley de las preimágenes de la trayectoria condicionada se estudia en B239. [Lean](evidencia_lean_umbral_visitante.txt) y [control](evidencia_umbral_visitante.txt).

[El sufijo real](SUFIJO_VISITANTE.md) cierra el intervalo para r+1 y recupera el divisor √h al contar una sola capa de peso. La entrada por mitades y la construcción que excluye el presupuesto completo dan el mismo orden. Para prolongar los tres grupos hasta H quedaba controlar las discordancias de Y frente a Zₐ al fijar el peso de X. [Lean](evidencia_lean_sufijo_visitante.txt) y [control](evidencia_sufijo_visitante.txt).

[Los dos relojes de X](RELOJ_SESGADO.md) resuelven esa comparación. En cada par, el sesgo de sus discordancias se estima con una tabla de 8192 filas y la duración de las estancias en cada nivel. Se conserva la separación hasta H para d≤⌊h/5000⌋ con la exclusión de visitantes. [Lean parcial](evidencia_lean_reloj_sesgado.txt) y [cálculo entero](evidencia_reloj_sesgado.txt).

[Las fechas por origen](PLAZO_SESGADO.md) permiten llegar hasta d=⌊h/1250⌋ con una prolongación equiprobable. Para las rutas de A239 se ganan ⌊h/40000⌋ pasos de plazo común y del blanco de los visitantes. Queda abierta la separación permanente. [Lean parcial](evidencia_lean_plazo_sesgado.txt) y [márgenes](evidencia_plazo_sesgado.txt).

[El desfase necesario](PUENTE_DESFASE.md) combina el control de la altura con la rigidez de los relojes. En una subfamilia del mismo orden de B241 el par original sigue separado hasta ⌊1,093h⌋. Un intermediario con ≤⌊2,15h⌋ pasos entre contactos no conecta los extremos bajo los plazos de base. Con dos de plazos locales ≤H el máximo queda en el enlace central. [Lean parcial](evidencia_lean_puente_desfase.txt) y [control](evidencia_puente_desfase.txt).

[El coste en impares](PESO_PUENTE.md) usa la altura mínima para acotar cuántos t alcanzan el mismo sitio. En una subfamilia del mismo orden, la separación del par original llega a ⌊1,151h⌋. Con los plazos exteriores de base se excluyen cadenas de hasta once intermediarios de X a Y o Z cuando cada tramo tiene hasta r+1 impares, sin limitar el número de pares. [Lean parcial](evidencia_lean_peso_puente.txt) y [control](evidencia_peso_puente.txt).

[El reloj del compañero](RELOJ_RELEVO.md) suma los pasos con signo por el camino al sumidero. Al fijar la pregunta por una hoja menor, las hojas de W y Z deciden qué reloj hay que minimizar. En 742 de los 2691 descensos adicionales a H+5 sólo sirven compañeros de código inferior sin elegir. Seguir los contactos con hojas cuyo código es grande y cuya componente tiene mínimo menor.

[El mínimo del destino](MINIMO_DESTINO.md) permite bajar aunque la hoja nueva tenga código grande. A H+5 explica 10 525 descensos más que el código y deja 494 para entradas o combinaciones. El camino interior puede requerir un avance y un retroceso. [La familia de cuatro intermediarios](CUATRO_INTERMEDIOS.md) conserva la necesidad de un lado menor sin elegir si sólo avanza el mínimo. Hay ejemplos en toda franja desde h=121 al mantener los plazos fijos.

[Las distancias acotadas](RADIO_ENLACES.md) tienen frecuencias racionales a plazos fijos. [La demora del primer código](COLA_CODIGO.md) deja Θ(2^(βh)/h^(3/2)) elegidos derechos sin hoja menor al plazo h, con β=H₂(log₃2). También vale a h+C con C fijo. Pueden existir otros lectores menores. [Lean parcial](evidencia_lean_cola_codigo.txt) y [control](evidencia_cola_codigo.txt).

[El cierre para cualquier paso impar](CIERRE_UNIFORME.md) permite fijar el peso de la trayectoria central. Con [muchos intervalos](SEPARACION_CIERRE.md) cuesta O((1+C)^(3/2)) bits y se conserva el exponente β para C=o(h^(2/3)). [Lean parcial](evidencia_lean_separacion_cierre.txt) y [control de separación](evidencia_separacion_cierre.txt).

[A seis quintos](RELOJ_SEIS_QUINTOS.md) quedan al menos 2^(h/5) elegidos derechos sin código propio menor en cada altura grande, aun añadiendo un número fijo de fechas. [La franja tardía](FRANJA_TARDIA.md) permite fijar una entrada a fecha 1, 2 o 3 en el corte hasta p, o exigir aislamiento hasta ⌊h/100000⌋ en el corte completo. [Testigos](evidencia_franja_tardia.txt) y [Lean parcial](evidencia_lean_franja_tardia.txt).

[La órbita de 20](AISLAMIENTO_QUINTO.md) da aislamiento en toda la franja hasta ⌊h/5⌋ para al menos 2^(3h/100) elegidos desde h=100000. Al exigir además el fallo del código a seis quintos, [el plazo de aislamiento garantizado](PLAZOS_CONJUNTOS.md) es ⌊h/600⌋. Para el mero fallo del código se supera seis quintos. [Comprobaciones](evidencia_plazos_conjuntos.txt) y [Lean parcial](evidencia_lean_plazos_conjuntos.txt).

[La segunda hoja](SEGUNDA_HOJA.md) en dos rachas prescritas sólo aporta lectores anteriores. [Las siguientes](FECHA_RED.md) permiten fijar cada primera fecha de descenso de 178 a ⌊h/5⌋ desde h=200000. [Si se exige además demora propia a seis quintos](FECHA_CONJUNTA.md), se cuentan al menos 2^(h/5) testigos por fecha de 178 a ⌊h/700⌋ en toda altura suficientemente grande. [Índices comprobados](evidencia_fecha_conjunta.txt) y [Lean parcial](evidencia_lean_fecha_conjunta.txt).

[El intervalo completo](INTERVALO_RED.md) permite cada primera fecha de 1 a ⌊h/5⌋ con al menos 2^(3h/100) testigos por fecha desde h=200000. Si se exige además conservar el código propio hasta seis quintos más una constante, se alcanzan todas las fechas de 1 a ⌊h/700⌋ con al menos 2^(h/5) índices por fecha en toda altura grande. [Certificación de clases](evidencia_intervalo_red.txt) y [Lean parcial](evidencia_lean_intervalo_red.txt). Falta mejorar el plazo simultáneo o determinar cuántos elegidos quedan sin descenso en la red al plazo largo.

[La fecha cero](FECHA_CERO.md) queda excluida en la clase 3 módulo 8 y se consigue en la clase 5. Para cada primera fecha d entre 0 y ⌊h/700⌋ se obtienen al menos 2^(h/5) elegidos con demora propia a seis quintos en cada altura suficientemente grande. [Axiomas](evidencia_lean_fecha_cero.txt) y [contraste](evidencia_fecha_cero.txt).

La [reserva fija](RESERVA_FIJA.md) separa las entradas a la primera hoja con 89 cifras ternarias. Las que alcanzan la pendiente exigida se cubren por clases de peso total menor que un medio. Aún se deben pagar los redondeos. [Inversiones](evidencia_reserva_fija.txt) y [Lean parcial](evidencia_lean_reserva_fija.txt).

[Cuatro novenos](CUATRO_NOVENOS.md) controla los redondeos con las palabras sin (VD)P. En h≥200000 se alcanza cada primer descenso de 0 a ⌊4h/9⌋ con ≥2^(5h/9−162) testigos por fecha. También se garantiza aislamiento hasta ese plazo. Queda el salto a seis quintos. [Clases](evidencia_cuatro_novenos.txt) y [Lean parcial](evidencia_lean_cuatro_novenos.txt).

[Dos relojes entrantes](RELOJES_ENTRANTES.md) separa las coincidencias ordinarias según el signo de K−i. Una magnitud final uno sólo cuesta un sitio por desfase. [Control](evidencia_relojes_entrantes.txt).

[El peso de los visitantes](PESO_VISITANTES.md) excluye en bloque los encuentros de los otros lados hasta el reloj extendido. [Panel de 128 palabras](evidencia_peso_visitantes.txt).

[Aislamiento cerca de la altura](AISLAMIENTO_CASI_ALTURA.md) da el exponente de los dos conjuntos en la red acotada mientras H esté entre ⌈h^(24/25)⌉+8 y h−⌈h^(49/50)⌉. [Comparación local](evidencia_aislamiento_casi_altura.txt).

[Diez padres](DIEZ_PADRES.md) comparten la prueba en q. Se mejora el alcance en los diez sin retirar padres. [Perfiles, cruces y tiempos](evidencia_diez_padres.txt).

[Las 6800 bases](BASES_PADRES.md) llegan a 1 por [prueba en Lean](BasesPadres.lean). [Comparación de los dos mapas](evidencia_bases_padres.txt).

[Igualdad con la base](IDENTIDAD_BASE.md) fija un solo padre. [Lean](IdentidadBase.lean) prueba una familia infinita y la equivalencia del objetivo universal con Collatz. [Mínimos distintos](evidencia_identidad_base.txt).

[Red del padre 212383](RED_BASE.md). El mínimo plazo por lado para recuperar todas las identidades mediante cadenas es 59 desde X(t). [Cadena de 19 enlaces](enlaces_red_base_20261217.txt) y [control](evidencia_red_base.txt).

## Balance del 16 de diciembre

Ratón y Leonas con Cigarras y Vicuñas añaden 133 fichas, 546 afirmaciones demostradas, incluidas implicaciones condicionales, y 191 medidas. [La inducción por visitantes](CONOS_UNIFORMES.md) y [la tabla de nivel 20](TABLAS_CONOS.md) elevan el [exponente suficiente a 0,91](UMBRAL_CONOS.md). Falta demostrar la cota de excepciones. La cobertura de los padres no cambia.

En el [último cuarto](CONTINUACION_REAL.md), la reunión directa deja demasiados orígenes pendientes. El [doble descenso](FALLO_MENOR.md) resuelve el paso de inducción para 148 934 orígenes adicionales en h=20 y quedan 769 366 sobre 1 048 576. A tiempo h, el [prefijo impar](PREFIJO_IMPAR.md) da el exponente exacto de los pendientes de ambos filtros.

En el [prefijo alto](ENTRADA_EXTERNA.md) puede no existir un visitante suficientemente pequeño con hasta h/100 pasos propios. En x=1944u+551 la [consulta anterior](CONSULTA_ANTERIOR.md) permite exigir el descenso sólo a R(x). En h=20 añade 494 a la unión y quedan 768 872 sobre 1 048 576.

Las [consultas cortas](CONSULTAS_CORTAS.md) incorporan 1944u+767 y la clase 243v+137. El [triángulo](TRIANGULO.md) reduce al mayor de tres índices aun cuando ambos sitios sigan altos. Con la restricción ternaria quedan 739 504 en el mismo bloque. Para k múltiplo de 3^(m+1), [ningún extremo de una consulta menor](ENTRADA_MENOR.md) llega al sitio i de la racha impar en hasta i+m pasos. Persiste el exponente de los pendientes.

El [coste de acceso](COSTE_ACCESO.md) cubre cualquier orden de pasos directos e inversos. En cada franja con h≥7 algún índice exige más de ⌊(h−7)/2⌋ en un sentido. Con h directos y ⌊h/61⌋ inversos los pendientes tienen exponente inferior mayor que 0,9101.

La [entrada por 80](ENTRADA_OCHENTA.md) generaliza el testigo de veinte pasos. La [entrada por 8](PLAZO_OCHO.md) recupera al menos 2^(0,915h) casos con el acceso impedido hasta h directos y ⌊h/100⌋ inversos. El [mínimo sobre los múltiplos de 3ʳ](MINIMO_ENTRADA.md) se determina por el regreso a 2 con peso r+2 desde r=8. Una brecha lineal equivaldría a un tiempo logarítmico uniforme para quienes llegan a 2.

El [grafo de reuniones anteriores](GRAFO_ANTERIORES.md) deja 157 277 pendientes en h=H=20 y 108 514 en h=20, H=24. En 107 524 de estos últimos sólo y carece de contacto previo. La cobertura es condicional a las reuniones de índice menor.

Durante la [racha impar del segundo sitio](RACHA_DERECHA.md) con 9∣k todo visitante del grafo exige al menos once pasos de exceso. En h≥14 hay un pendiente incluso con ⌊h/2⌋+3 pasos por extremo. El [primer pendiente de h=20 a plazo 24](PLAZO_TREINTA_CUATRO.md) se enlaza a 34 y se conserva la fecha óptima en toda una progresión. El [cruce de fechas](FECHAS_GRAFO.md) identifica cinco casos donde el primer contacto del segundo lado precede a la decisión. Cada componente sin corte contiene exactamente tres prefijos. Los [cinco plazos mínimos](CINCO_CONTACTOS.md) son 29, 39, 26, 36 y 30.

La [inducción simultánea](INDUCCION_AISLADAS.md) exige la llegada de los dos extremos anteriores. A 24 en h=20 se ganan 120 casos y se pierden diez. Para plazos no decrecientes, cada ganancia exige una raíz anterior distinta sin ningún apoyo. Las 248 parejas sin apoyo en la franja tienen una primera salida a más tardar en 62. En 238 de ellas se requiere además probar la reunión.

La [criba del primer extremo](CRIBA_IZQUIERDA.md) caracteriza exactamente los k positivos que evitan extremos anteriores hasta el paso 20. Quedan 5385 restos binarios con ocho levantamientos cada uno en el período. Se reducen a siete clases necesarias. En h=20 los 880 pendientes de la inducción simultánea sin apoyo en x pertenecen a tres de ellas.

Con [tres pasos del visitante](VISITANTE_TRES.md) y veinte de x quedan exactamente 99 238 clases módulo 28 311 552. Al plazo [⌊6h/5⌋](TRES_CLASES_IZQUIERDA.md) para h≥20 bastan tres clases y k=39 768 215. Ese índice carece de ambos apoyos hasta 31 y tiene contacto izquierdo a 32. Sus dos extremos llegan a 1. La parte izquierda de la inducción queda restringida a las tres clases y al filtro corto. Quedan por tratar esos candidatos y los índices con apoyo sólo en x.

En la [racha inicial de y](RACHA_INTERIOR.md) una primera entrada con desfase fijo en los pasos uno o dos exige al menos 22 o 28 pasos más del visitante, respectivamente. A 24 pasos en h=20 toda coincidencia en la racha procede del inicio. El [primer corte propio de y](CORTE_DERECHA.md) se decide por peso hasta 31 pasos desde k=43. Entre los 107 524 pendientes con apoyo sólo en x se conservan 1 733 490 fechas posibles de reunión.

En [s+2](SALIDA_RACHA.md), el paso cero del visitante obliga a k≡19 módulo 32. Para una llegada por el otro predecesor el desfase mínimo es 11 o 17 según la rama. Los umbrales dejan 1 720 299 fechas posibles en el mismo grupo. La [consulta por dos metas](CONSULTA_SALIDA.md) decide s+2 a plazo 24 y se incorpora a la inducción para todo k positivo.

Para [s+3](UMBRAL_TERCERO.md) el visitante que cambia de predecesor necesita al menos max(s+20,2s+7) pasos. A plazo 24 hay 92 familias de parejas y 90 clases de k. En cuatro se alcanza antes el inicio de y. Las [86 restantes](PRIMERA_TERCERO.md) son exactamente las primeras llegadas en s+3. Tras decidir s+2 y s+3 restan 1 550 461 consultas de otras fechas en los 107 524 pendientes derechos.

Con las [huellas de los prefijos](HUELLAS_PREFIJO.md) se certifican reuniones mediante cadenas decrecientes. Si los valores aumentados en uno son menores que 2ᴸ, se garantizan ambos relojes hasta H+10L+3. La clase 12 módulo 16 tiene apoyo desde H=4. Al plazo ordinario hay exactamente dos excepciones para el contacto de y en esa clase.

La [inducción por huellas](INDUCCION_HUELLAS.md) deja 52 627 parejas pendientes de las 108 404 en h=20. Cada uno de los 52 674 lados que aún requieren apoyo alcanza un inicio menor en a lo sumo 268 pasos en esta franja. En 379 casos el destino vuelve a estar pendiente. Las cuatro cadenas de tres enlaces y los 47 dobles tienen [testigos certificados](DoblesHuella.lean). Falta asegurar una primera visita para todas las alturas.

En los lados sin apoyo, [cuatro fórmulas para H+4 y H+5](BORDE_HUELLAS.md) cubren 2 832 parejas más y dejan 49 795 en h=20. Dentro de una franja desde h=20, el [peso de un enlace](PESO_INTERIOR.md) queda fijado por la duración y los dos tipos de extremo hasta 400 pasos. Con duración mínima 28, el máximo es diez enlaces en 400 pasos. Se alcanza en altura 398 con seis tramos de 35 y cuatro de 46. Los lados del ejemplo ya tienen apoyo. En las franjas 20 y 21 a plazo 24 se observan a lo sumo dos enlaces interiores seguidos desde los lados pendientes.

Con H=⌊6h/5⌋ y mínimo H+4 por enlace, [nueve tramos interiores](NUEVE_ENLACES.md) en 400 pasos exigirían h entre 20 y 26 y sólo diecisiete duraciones. Dos programas excluyen ese caso en 266 338 304 lados. Desde h=27 basta la reducción en Lean. En h=26 hay una cadena certificada de siete enlaces y 400 pasos exactos, sin exigir falta de apoyo. El caso de ocho requiere otras duraciones.

[Siete es el máximo global](OCHO_ENLACES.md) con ese mínimo H+4 y hasta 400 pasos. Ocho exigiría al menos dos tramos entre los de 35 y 46 pasos. Para h≥36 es imposible por el plazo. En h=20…35 la cota inferior de índice y los planes por peso dejan 110 104 796 372 lados. Dos programas concuerdan en las 263 partes y excluyen ocho. El núcleo de Lean certifica la reducción. Falta determinar el máximo bajo falta de apoyo.

[Cuatro pasos tras la racha](ENTRADA_CUARTO.md) de y, los mínimos de j son 5, 13 y 25 según G módulo 16. Hasta j=24, una entrada en una pareja pendiente al plazo adaptativo ya da apoyo a y. En h=20, de 23 654 primeras coincidencias en s+4 sólo 838 quedan fuera de 12 módulo 16.

[Sincronía entre dos lados sin apoyo](SINCRONIA_DOBLE.md). Desde k=2²⁰, dentro de los prefijos y hasta 400 pasos por reloj, una reunión directa debe darse en la misma fecha y consumir dos impares más desde x. Una entrada en s+4 en una pareja pendiente con j≤min(H,400) fuerza apoyo en y. En h=21 con H=25 quedan 97 859 parejas por huellas y 93 767 tras añadir visitas hasta H+5.

[Mínimo de quince](QUINCE_DOBLE.md). Al plazo adaptativo, para k≥2²⁰ con los dos lados sin apoyo, la primera fecha posible de reunión directa es 15. Se exige k≡30 805 módulo 32 768 y se alcanza por primera vez en k=12 253 269. Lean certifica la cota y la progresión necesaria. El cálculo de las huellas y la comprobación de los 341 testigos anteriores son externos.

[Los 42 bits del primer encuentro en quince](LEVANTAMIENTO_QUINCE.md). Para K=12 253 269, todos los K+2ᵈv con v positivo quedan cubiertos al plazo adaptativo exactamente para d≥42. El propio K obtiene apoyo en ambos lados desde H=40. La pareja K+275·2⁴¹ queda sin apoyo en H=58 y tiene salida en el paso 135. Dos programas comprueban la ausencia de apoyo por inversión de las huellas.

[Dos continuaciones](PESO_UNIFORME.md). En la progresión 30 805 módulo 32 768, para 20≤d≤399 se decide en d+1 pasos si todos los desplazamientos positivos por múltiplos de 2ᵈ tienen visita o corte al plazo propio. Si no, existen fallos arbitrariamente grandes. Las clases sin garantía tienen exponente H₂(log₃ 2) por cotas de peso y rotaciones. En esta progresión ya hay reunión en 15.

[Residuo 50](CINCUENTA_PESO.md). Las huellas cubren todos los 98 236 501+2⁶³t para t positivo. En infinitos de ellos falla la regla de visita o corte, cuyo exponente mínimo en esa base es 71. Entre 20 y 26, en la progresión de quince, quedan seis de 4064 parejas sin apoyo. Todas obtienen apoyo al ampliar el plazo hasta 53.

[Mínimos por huellas](VENTANAS_HUELLA.md). Para las seis bases pendientes, en orden creciente, los exponentes mínimos de desplazamiento son 42, 48, 60, 63, 54 y 47. La quinta admite un visitante con dos pasos para el parámetro par y un extremo directo para el impar. Dos controles externos excluyen el bit anterior de cada base mediante ventanas para el mínimo del prefijo.

[Dos ventanas](RETORNO_VENTANAS.md). El mínimo del prefijo acota tanto el sufijo como el origen del visitante. El apoyo por huellas al plazo adaptativo se decide por índice en tiempo polinómico en su longitud binaria. La estimación es escrita. Lean verifica el criterio con dos relojes y las reglas para puntos pequeños.

[La frontera de 129 bits](PLAZOS_RETORNO.md). En B=604 731 407 530 069, la igualdad de dos finales impares da garantía uniforme para todos los desplazamientos positivos por 2¹²⁹. Los multiplicadores 603 y 851 a 128 bits descartan todos los exponentes menores por dos cálculos externos. El segundo testigo precisa 21 pasos adicionales para el primer apoyo.

[Orígenes por T](ORIGENES_RESIDUOS.md). Para llegar a un punto m coprimo con 3 desde algún lado de un índice l, se garantiza xₗ≤8m con nueve pasos. Se fijan los seis costes por residuo. La prueba usa dos órbitas de referencia y el presupuesto de pasos impares.

[Orígenes por huellas](ORIGENES_HUELLA.md). Con bajadas después del prefijo bastan siete pasos para el mismo factor 8. El 88 exige ese factor incluso con plazo ilimitado. Un cierre de 623 filas fija las fronteras de los plazos cortos. La concatenación desde m sólo admite bajadas y una salida opcional en esta segunda regla.

[Familia de 88](FAMILIA_OCHO.md). A cada plazo J se obtiene una progresión infinita que exige coste ocho. En J=24 y 25 el exponente ternario mínimo con el factor binario cuatro es 23 por dos recorridos externos.

[Terminales](TERMINALES_HUELLA.md). Los cruces de huellas se conservan al reducir los dos lados a sus terminales. La criba recursiva de fechas es necesaria sin premisas externas. El número de novedades en entradas uniformes es 3X/28+O(X^(2/3)) por prueba escrita. La recíproca universal de la criba usa la premisa de Rhin.

[Dos relojes de los pendientes](FECHAS_TERMINALES.md). Al ampliar ambos en cinco pasos quedan 36 992 y 69 104 en h=20 y 21. Las ampliaciones unilaterales por separado dejan sin cubrir 14 y 13 casos que sí cubre la ampliación conjunta.

[Inducción por caminos](RED_HUELLAS.md). Las etiquetas comunes permiten usar intermediarios mayores. Sin cota de índices se recupera la reunión de órbitas incluso a plazo cero.

[Distancias](DISTANCIAS_HUELLA.md). Con L=2ʰ⁺¹ quedan 41 719 y 77 960 parejas a plazo propio en h=20 y 21. A cinco pasos más quedan 29 273 y 54 642. Un descenso desde el índice 1 259 897 usa cuatro intermediarios mayores.

[Primera salida](VENTANA_RED.md). Para un lado que sobrevive y baja después del corte, una novedad exige una ventana de H−8 valores altos y ausencia de visita ordinaria en la fecha final. La condición admite 1589 y 2714 falsos positivos en las dos franjas a plazo propio.

[Una flecha por terminal](GRAFO_TERMINALES.md) conserva las componentes. La [primera salida](SALIDA_TERMINAL.md) identifica un sumidero común a todos los lados que salen de una misma componente. La recíproca usa llegada a 1 acreditada. El [control](CONTROL_SUMIDEROS.md) compara 268 458 consultas y separa los falsos positivos de la ventana alta.

Al estudiar [los aislados](AISLAMIENTO_RED.md) se obtiene un índice distinguido por terminal. La [inducción sobre códigos elegidos](INDUCCION_IMPARES.md) sólo exige índices impares además de la base, con 33 336 y 62 522 lados pendientes a plazo propio en h=20 y 21.

El [reloj propio](RELOJ_FUENTE.md) da la primera fecha de la bifurcación desde un origen distinguido. La [activación completa a seis quintos](PLAZO_FUENTE.md) falla en seis alturas y vale siempre desde h=13. El [primer regreso](BIYECCION_RETORNO.md) desde l≢2 módulo 4 enumera una sola vez cada 9j+2. Su inversa restringe los [apoyos perdidos](APOYO_OMITIDO.md).

La [identidad de etiquetas](ETIQUETAS_REGRESO.md) reinicia en el destino desde h=13. El [regreso total](REGRESO_TOTAL.md) tiene 3+2ν₃(4j+1) antecedentes por xⱼ. Comparten una [hoja en fecha cero](ORDEN_REGRESO.md). Los dos menores se caracterizan por residuos. Se comparan [cinco pasos adicionales](PLAZOS_EXTERIORES.md) por código en los regresos exteriores.

Las [entradas derechas](ANTECEDENTES_Y.md) se reconocen por seis ecuaciones inversas y los regresos entre lados derechos por [seis clases de origen](SEIS_CLASES_Y.md). Entre [apoyos perdidos](INTERNOS_Y.md) hay a lo sumo un sucesor y un predecesor. El [corte por tamaño](CADENAS_Y.md) admite 71 pares de tipos y permite longitudes arbitrarias. El [censo de caminos](CONTROL_DERECHAS.md) alcanza dos enlaces en los 18 escenarios comparados.

Los [giros de la rama interior](GIRO_Y.md) tienen una sola hoja y [relevo adelantado](RELEVO_Y.md). La [sustitución simultánea](RED_GIRO_Y.md) conserva componentes y permite [recortar posiciones alternas](PLAZO_PAR_Y.md) a seis quintos desde h=13. Fuera de ciclos, [dos etiquetas](CORTE_LOCAL_Y.md) deciden si basta un lado conservado. El [control de cortes](CONTROL_GIRO_Y.md) distingue suprimir un lado y suprimir un enlace tras la compresión.

La [escala por destino](ESCALA_TOTAL.md) y los [tres umbrales de seis quintos](PLAZO_TOTAL.md) permiten conservar un único prefijo por destino exterior en la [red de regresos](RED_INTERIOR.md). El [paso entre alturas](SALIDA_INTERIOR.md) exige encontrar un elegido menor. El [recorte por rutas](RECORTE_TOTAL_Y.md) explica los 159 casos pendientes de visita en el [control de los 18 escenarios](CONTROL_FIBRA_TOTAL.md).

La [masa de una componente](MASA_PERSISTENTE.md) da una condición de cierre que admite limitarse a mínimos antiguos. Para la inducción basta el [encuentro de dos prefijos](ENCUENTRO_MARCAS.md). La [visita a veinte](VISITA_VEINTISIETE.md) tiene una prueba por contracción y rachas. De los 41 429 [descensos a cinco fechas más](CONTROL_PERSISTENCIA.md), 40 445 llegan a la componente de 1. La [primera altura conjunta](CONTROL_ALTURAS.md) de los 8 388 608 lados de h=21 es 40. El último enlace exige aumentar los índices admitidos.

La cota de masa llega a [cada mitad nueva](MITAD_NUEVA.md) y a [progresiones fijas](PROGRESIONES_CONOS.md). En el último cuarto aparecen [terminales de grado uno](ENTRADA_NUEVA.md) a plazo cero. El [coste de un encuentro](COSTE_ENCUENTRO.md) distingue las fusiones. [Una sola flecha nueva](CONTROL_TRANSICION.md) basta en 37 326 de 41 011 bajadas de franja al sumar cinco fechas.

Cada componente tiene un [orden de incorporación](ORDEN_HUELLAS.md) y una [secuencia sin saltos](RITMO_HUELLAS.md). El [traslado](TRASLADO_BAJADAS.md) permite a [cualquier lado](PROLONGACION_TOTAL.md) alcanzar la siguiente marca pendiente. Con plazo fijo [41 265 descensos](CONTROL_PROLONGACIONES.md) admiten prolongar un lado y 164 requieren dos. En altura 21 hay un [tercero indispensable](TERCERO_EXTERIOR.md) sin elegido.

La [comparación de pares](PARES_RELATIVOS.md) clasifica [trazas con elección libre](ALTERNATIVA_TERMINAL.md). [Cerrar una componente](RANGO_RELATIVO.md) para algún plazo equivale a repetición. [Tres fechas y un punto común](SINCRONIA_HUELLAS.md) permiten conservar [dos lados para todos los plazos](DOS_REPRESENTANTES.md). [En catorce componentes](CONTROL_SINCRONIA.md) un lado solo no basta.

[Una vuelta a la fuente](RETORNO_FUENTE.md) caracteriza los ciclos ajenos a 1. [Cada terminal mayor que uno](DICCIONARIO_FUENTE.md) representa una visita a 20 módulo 27 desde la segunda fecha. [Priorizar R](PRIORIDAD_R.md) encuentra la primera. [La última hoja antigua](ULTIMA_HOJA.md) aparece dos fechas antes del encuentro salvo periodicidad. Los [intervalos](INTERVALO_VISITAS.md) se delimitan por [dos extremos](SELECTOR_FINAL.md). La [anticipación](LECTURA_CORTE.md) se mide en [419 655 lados](CONTROL_EXTREMOS.md). Los [estratos](ESTRATOS_VISITAS.md) distinguen el avance del extremo colectivo.

El [límite de previas](PLAZO_HOJAS.md) permite leer [una hoja](VENTANA_EXACTA.md) y [toda la huella](PREFIJO_EXACTO.md) por fechas aun con repeticiones. Los [contactos](RECONSTRUCCION_HOJAS.md) requieren [longitud lineal](LONGITUD_VENTANA.md) como cota superior. [Las marcas anidadas](MARCAS_ANIDADAS.md) alcanzan ese orden para enumerar hojas. [La partición completa](CONTROL_VENTANA.md) coincide en los 18 cortes y permite distinguir [la entrada a la base de la lectura de uno](ENTRADAS_BASE.md).

La [visita intermedia](VISITAS_SALIDA.md) limita la [primera salida](DEMORA_VISITAS.md). Si todos los lados están bloqueados hace falta una [entrada exterior](ENTRADA_FORZADA.md). El [tamaño mínimo](PISO_MINIMO.md) y la [primera separación](RAMAS_MINIMO.md) dan [máximos iniciales exactos](HOJAS_MINIMO.md). Se comprobaron [las demoras](CONTROL_BARRERA.md) y [los encuentros anticipados](CONTROL_ENTRADA.md).

El [contraste con la literatura](CONTRASTE_FASE_TRES.md) distingue los pares desplazados de Petojević y Tamura, que fallan en cada mínimo seleccionado, de los pesos de Weaver y Wren, que permiten acotar los mínimos nuevos con exponente H₂(log₃ 2)−1/240 bajo su estimación de concentración. [El 81,62 %](CONTROL_LITERATURA.md) de la mitad izquierda nueva fuera de la base tiene mínimo anterior. Bajo los insumos de Leen, al crecer ambos cortes la [ley de la masa](MASA_LIMITE.md) se concentra en los mínimos permanentes con el peso de su clase completa. Con Mazur cada clase tiene masa positiva. Falta excluir esa masa para una clase ajena a 1.

## Balance del 15 de diciembre

Se mantienen los **76 animales** del inventario. Las 68 fichas nuevas del Zorro añaden 175 afirmaciones a las ya registradas. Se cuentan una sola vez bajo la ficha que las documenta, aunque intervengan dos animales. El [balance de cada mejora](TANDAS.md#balance-de-cada-mejora) explica cómo comparar la fórmula y las conexiones de la copa.

| Frente | Qué mejoró | Qué conecta y qué queda pendiente |
|---|---|---|
| Gatas y Ratón · 1 ficha, 3 demostradas y 3 medidas | [Terna terminal](TERMINAL.md). En el tramo de 39 753 longitudes de la escala 2372 bastan tres sitios por palabra. | Se simplifica el certificado sobre longitudes. Falta excluir la aproximación de exponente 1907/593. La cuenta de longitudes no acredita familias nuevas de orígenes. |
| Ratón y Leonas con Cigarras · 67 fichas, 125 demostradas y 44 medidas | Con [tres sitios](TRES_SITIOS.md) y la [base de 30](ENLACES_POSTERIORES.md), 72,62625 % de reducción y 17,72 % garantizado en pie desde 30. Tras [s impares](SALIDAS_LARGAS.md) quedan Θ(1/√h) pendientes para 256≤h≤s/2 pasos extra. | La [clase estable](TRES_DESDE_ONCE.md) admite elegir la distancia de reunión. [Una ley común](LEY_COMUN.md) da una barrera de exponente 0,918 con un plazo de 7,9 % extra. |

Dos vías de cierre siguen abiertas. Una [fecha por origen](CIERRE_FECHAS.md) en los 6800 restos pendientes bastaría para la inducción. También bastaría [reunir 2q−1 con 4q−1](UNA_CLASE.md) para cada q positivo en una sola de las cuatro progresiones indicadas. Las equivalencias explican qué se ganaría al probar esas reuniones.

## Primera vuelta por el índice

Se clasificaron las 78 entradas de partida del [inventario versionado](../coherencia20260913/mapa_investigacion.json) según la pregunta que admiten. Son 76 animales, un alias y una subteoría. Este es el orden de lectura por dependencias. Las nueve ramas incluyen además los fundamentos del atajo y otras exploraciones sin nombre animal. La fase El Zorro de 3 Collatz tiene su propia entrada desde este recorrido.

| Entradas del índice | Qué mirar al volver | Estado del contraste |
|---|---|---|
| Camaleonas, Vicuñas, Ratón, Conejas | Abrir la siguiente cifra, permitir otro visitante y medir qué se puede reunir. | [Dos salidas](QUINTA_SALIDA.md) y [las tres cimas](TRES_CIMAS.md) |
| Gatas, Yeguas, Panteras, Jirafas, Leonas, Cabras | Fijar la fecha de encuentro, variar el peso y permitir o prohibir una división compartida. | [Retornos y fusión](REINICIOS.md) y [control previo al descenso](VIGENTES.md) |
| Ciervas, Comadrejas, Perras, Garzas, 3 Chanchitos, Komodo 3, Vacas, Osas, Ardillas, Nutrias, Libélulas | Descomponer los nuevos casos por entrada, primera visita y número de pasos mixtos. | Pendiente de cruzar los conteos con el primer descenso. |
| Ratas, Zorras, Palomas, Pumas, Langostas, Lobas, Ovejas | Cambiar la caja finita y guardar qué retornos salen de ella antes de volver. | [Cajas mínimas](CAJAS.md) y [última división](COLAS.md). En [distancia siete](SIETE.md) la restricción de llegada cambia la libertad de las ramas de la torre. |
| Tigresas, Arañas, Moscas, Hormigas, Abejas, Halconas, Golondrinas, Liebres, Urracas, Águilas, Lechuzas | Separar contracción, oportunidad de fusión y sesgo. Conservar por separado las variantes qx+r. | Pendiente. |
| Cebras, Tórtolas, Gaviotas, Queltehues, Focas, Suricatas, Castoras, Erizas, Víboras, Avispas, Efímeras, Pirañas, Tortugas, Loras, Ballenas, Truchas, Grullas, Lurrus | Cambiar escala a tiempo fijo y tiempo a escala fija. Registrar los fallos antes de condicionar por supervivencia. | [Erizas](../frente20260910/Erizas.md) fija el control negativo. Focas remite a Queltehues. Lurrus es subteoría. |
| Mangostas, Gacelas, Lagartijas, Martas, Tejonas, Hienas, Cigarras | Comparar el reloj de rachas y el físico con la misma ley. Aislar cuándo la conclusión sólo vale en densidad. | Pendiente. |
| Alpacas, Cóndoras, Pandas, Marmotas, Pingüinas, Flamencas, Luciérnagas | Variar el límite en altura y la condición de llegada, conservando las hipótesis externas. | Pendiente. |
| Ocelotas, Corzas, Chinchillas | Pedir descenso físico además de pendiente favorable. Volver a evaluar el mismo aspirante a excepción. | Pendiente. |
| Perdices, Jinetas | Qué prefijos aún admiten extensiones y qué posición puede conservar una órbita individual a todos los plazos. | [Duración según subpalabras](VIGENTES.md#cuánto-puede-durar-desde-un-n-dado) y [todos los órdenes con techo](TASA_SIETE.md). Queda comparar con el resto móvil de Camaleonas. |
| Tritonas, Murciélagas | Permitir relojes desiguales en las cinco filas y controlar qué marcas sobreviven al cambio. | [Intercambios](INTERCAMBIOS.md) y [árbol de la marca](HOJAS.md). Quedan las cinco filas de [la copa de Tritonas](../raton20261212/COPA_TRITONAS.md). |

## Mediciones del 13 al 15 de diciembre

1. Con la regla de descenso intacta, el tercer paso posterior a −5 dejó de dar aciertos extra y volvió a darlos en otro resto. La comparación a cinco pasos llevó a Vicuñas. Al acortar sus visitantes se obtuvo control de tamaño. El cálculo se transfirió a una clase diferente de −17.
2. Al regresar a agosto, Gatas y Panteras explicaron los máximos observados hasta 16. La cadena de Leonas separó la pérdida de unicidad en 27, el nuevo retorno en 51 y la pérdida de la cota en 58. Dos clases al mismo reloj pueden tener pendientes a lados distintos de uno.
3. Al introducir la suma de los dos ángulos, una clase del −5 dejó un resto pendiente aun con suma mayor que uno. Siguiendo ese resto se encontraron dos visitantes a ambos lados del origen transformado. La identidad de Conejas decide cuál de los dos sirve, a cualquier profundidad. Se conserva el [tablero anterior al ajuste](evidencia_tablero.txt).

4. Al llevar las tres cimas al certificado de Ratón quedaron [quince restos menos](QUINCE_MENOS.md). En el nuevo corte las reglas de Leonas explican qué hijos perderíamos y cuál se gana por primera vez.

5. El visitante derecho de las cuatro clases se explica por dos [intercambios](INTERCAMBIOS.md). Con los parámetros de Vicuñas reaparecen sus fusiones a 8 y 9 pasos. Al variar la longitud de la racha impar surge una frontera común en 11. A partir de 13 cifras la fusión aporta casos donde la nueva pregunta crece.

6. La inversión de Vicuñas condujo al [orden con cuatro factores de tres](ORDEN.md) y a una condición común de llegada. El [tablero de dos bases](PRECISION.md) mide en qué casos decide cada cifra y por qué siempre aparecen cuatro clases donde importan las dos bases.

7. En [Gatas y Leonas](VIGENTES.md) la pendiente final ocultaba la primera bajada en los ejemplos de 51 y 58. Mantener el impar por encima del origen dio los casos de 52, 53 y 63. Distribuir los retornos cortos permite una primera fusión arbitrariamente tardía con altura relativa acotada. Las subpalabras de Perdices limitan el plazo desde un origen fijo.

8. La [fila 11](RUPTURA.md) cambia la marca de salida en 1052. Al medir las dos bases sobre la misma unión, el beneficio de una cifra pasa a depender de la otra. En [cinco variaciones de la marca](HOJAS.md) el signo se deduce contando hojas del árbol podado. La [tercera marca](TRES_MARCAS.md) aparece en la fila de 740. Para las 30 clases de primer intercambio hasta doce pasos, los pesos 13,21,43 minimizan la densidad con el orden H₄ ponderado.

9. [Ratas, Zorras, Pumas y Langostas](CAJAS.md) distinguen las cajas donde se puede llegar de las que excluyen la llegada a cualquier plazo. En las mínimas, la última visita al borde da una fórmula de salida. En las cuatro cajas de exclusión de fusión, permitir [00](COLAS.md) obliga a que la última división compartida esté cerca del final.

10. [Empalmar en pesos distintos](EMPALMES.md) mantiene la caja mínima y aleja el primer retorno o fusión sin descenso del impar. En [las permutaciones](PERMUTACIONES.md) los dos controles se pierden en un orden obligado en los primeros diez huecos.

11. Al limitar [cuántos pasos 00 se admiten](COSTE.md), la primera fusión con presupuesto dos exige (2,17) sin controlar la pendiente y (3,53) si toda la clase debe evitar el descenso del impar. En las cinco cajas mínimas con ese control se pueden prolongar las trayectorias por una receta de duración logarítmica.

12. [Palomas y Lobas](SIETE.md) distinguen las palabras vivas de las que pueden alcanzar la fusión con las restricciones pedidas. Dos entradas obligadas llevan a los mismos 23 estados. Las pendientes varían en razón 2187/2048. La imposibilidad de conservar ambas condiciones con techo 16 da una [prueba general en Lean](ALTURA_VECINAS.md) que prescinde de la caja.

13. La [regla de las ternas](TERNAS.md) explica las fechas admitidas con techo 18 y el ínfimo de altura 16 sin retornos previos. [La tasa de las palabras](TASA_SIETE.md) da una cota de duración para todos los órdenes con techo, usando las ventanas de Perdices.

14. [Las franjas de altura](FRANJAS.md) dan el óptimo con retornos en Lean. Bajo 17n/2 se fuerzan 21 entradas iniciales y, si es el primer encuentro, [22 finales](FINAL_VECINAS.md). Cinco vueltas de −5 llevan a un retorno final a vecinos. Hasta 107 pasos, todas las clases admiten una visita a un menor antes del primer retorno.

15. [Cuatro pasos antes del retorno](VISITA_CUATRO.md) resuelve la pregunta a todo plazo y elimina la necesidad de fusión. En xᵢ≡20 módulo 27 con yᵢ=3xᵢ+11, el visitante (16xᵢ−23)/27 sirve ya en el prefijo completo. Lean comprueba la cota óptima de altura hasta el retorno, la visita y una familia que necesita los cuatro pasos.

16. [El techo exacto de la visita](MARGEN_VISITA.md) amplía la garantía individual a 27M<256n+462 y da 256m+462≤27M en Lean con igualdad posible. Para 4≤J≤64 la rotación de dos bloques y un control finito de las inversas dan el ínfimo 256/27 sin visitas de hasta J pasos antes del primer retorno.

17. [Visita de un paso](UN_PASO.md) distingue dos plazos. El ínfimo sin visitas antes del primer retorno es 2048/243 para uno a tres pasos del visitante. Si se busca hasta la primera fusión, sube a 12 para uno a 64. En el primer retorno con izquierdo par de altura al menos 2n, el visitante llega al paso siguiente.

18. [El último intercambio](ULTIMO_INTERCAMBIO.md) permite eliminar las treinta filas enteras. Al [desempatar por el menor origen](EMPATES.md) se obtiene una selección decidible de tamaño sublineal hasta X.

19. [Tabla A/B/C/D de Tritonas, Gatas y Ratón](TABLA_FASE3.md). Al cambiar el tope de 26 a 30 el empate aporta 5160 casos nuevos, aunque 10576 empates previos ya tienen adelanto. Las pérdidas de Corto en todas las bandas de 9 a 44 se cuentan por el borde. En las visitas afines a fecha 27, 28 y 35 quedan los mismos 75 casos que requieren más de cuatro pasos.

20. [El quinto paso de Gatas y Ratón](CINCO_PASOS.md) explica los 75 casos mediante un solo resto en 26 cifras. En la primera fusión 126 el quinto paso deja 24 preguntas a fecha 66 y permitir doce deja las mismas. [Seguir esas clases](CINCO_PASOS.md#continuación-de-las-51-clases) fija los cortes de cobertura total en 85 y 103.

21. [Plazos de fusión](PLAZOS_FUSION.md) fija en Lean los márgenes óptimos de 4 y 41 fechas según el presupuesto de la visitante. En H=164 quedan 84813 preguntas al corte 112 con un paso y cero con cuatro.

22. [Primeras visitas físicas](PRIMERAS_VISITAS.md) separa los presupuestos de la visitante del corte izquierdo. Con j≤i la cobertura coincide para uno y tres pasos, y para cinco y quince. Si se libera j, en una clase de H=107 aparecen 1007 casos adicionales al pasar de cinco a quince.

23. [Del sitio físico al prefijo](ESCALA_PREFIJO.md) prueba en Lean que las primeras visitas coinciden hasta K=1617916032 con j≤i y J≤15. En H=256 y K=195, pasar de cuatro a cinco pasos reduce las preguntas de 14879896 a 2369920. Un corte después ambas reglas cubren todas las clases.

24. [Umbral de la visitante](LEVANTAMIENTOS.md) da el primer levantamiento L de cada rama corta y prueba L≤⌈i/30⌉ sin límite en i. En H=164 y primera visita de un paso en 160 la cota módulo 8 deja 2305 preguntas, el salto real deja 368 y el umbral exacto ninguna.

25. [Las dos firmas del quinto paso](ADELANTO_QUINTO.md) prueba en Lean que si cinco pasos adelantan la primera visita frente a cuatro, la visitante vale desde t=0 sin tope en K. Cuatro cifras ternarias y el corte 500x≤1013n deciden el aviso. En H=126 y K=26 usar sólo tres cifras añade 6383 avisos falsos a las 6383 visitas reales.

26. [El adelanto de cuatro frente a uno](ADELANTO_CUATRO.md) reduce la transferencia para J≤15 al caso de un paso. Cuando cuatro se adelanta en H−41, la primera visita de uno es en H−23. Hasta 1100 hay nueve fechas de adelanto y las nueve se realizan. La cota de altura descarta 421 y 505 después de los primeros cuatro términos separados por 84.

27. [Tamaño óptimo de la visitante](TAMANO_VISITANTE.md) elimina el límite de fecha para presupuestos de 4 a 15. Para todos ellos la primera visita tiene un certificado válido por debajo del 89,65 % del origen en todo levantamiento. Un ejemplo de 2483 cifras binarias impide el 89,64 %. En el censo hasta H=256 bastaba el 89,27 % para J=4 y 5.

28. [El límite físico](ROTACION_VISITA.md) es 1 para uno a tres pasos y 459/512 para cuatro a quince. Al mover el corte de 896480 a 896482 millonésimas se cierra la última de las 6935 salidas de 16384 vueltas. La vuelta 87345 rompe incluso 896484. Para cuatro a quince pasos, 896485 es el corte óptimo en millonésimas en todos los levantamientos. El límite superior afín al crecer la fecha es 459/512.

29. [Calendario de un paso](CALENDARIO_UNO.md) decide las primeras fechas desde 384 para orígenes arbitrariamente grandes. Once ventanas dan el plazo mínimo adicional hasta la fusión. El peor es 47. Bajo la separación de Rhin, la transferencia sólo puede fallar en el levantamiento cero.

30. [Reloj de cuatro](RELOJ_CUATRO.md) clasifica las fechas de adelanto y coincidencia hasta 1617915882 para cualquier tamaño del origen. En las fechas comunes desde 384, exigir el empate aumenta el mínimo de pasos hasta la fusión en 19, 27, 38, 46, 57 o 65.

31. [Transferencia al representante](CUPO_RESTO.md) hasta K=2⁴⁰⁹⁶ y J≤15. Una excepción de uno exigiría un denominador q mayor que ese corte y una distancia inferior a 1/(2048(q+1)^α), con α=23/9 en general o α=21/4 en el empate.

32. [Las dos primeras fechas](FECHAS_JUNTAS.md). Con las fases de cuatro y uno compatibles sólo fallan los adelantos de 2 y 5 pasos. Desde i=123 se puede elegir un adelanto de 38 a 354 sin retrasar la fusión mínima. En caso de fallo de transferencia con h²⁵≥i²¹ se requiere α=17/4.

33. [Las visitas intermedias de cuatro](INTERMEDIAS.md). Con primera y última fechas compatibles se elige cualquier subconjunto de las candidatas interiores. La fusión admite 57 pasos tras la última. Omitir una candidata y volver en la siguiente por debajo de 51/32 puede ahorrar 19 o 27.

34. [Patrón completo y primera fecha de uno](PATRON_UNO.md). Los patrones posibles admiten fusión hasta 69 pasos después de uno. Con h=85, desde i=123 basta reservar seis decisiones entre las de los 53 pasos anteriores a i para alcanzar el mínimo. En 439 se necesitan ambas cotas.

35. [Reservar sitios y corregir el patrón](SITIOS_UNO.md). Los costes de los patrones y de las reservas tienen idéntica distribución. Desde i=123 bastan cuatro posiciones prefijadas. Desde i=188 se puede garantizar el óptimo con una lectura y tres cambios dentro de los 351 pasos anteriores.

36. [Volver a una franja estrecha](RETORNO_ESTRECHO.md). Transferencia hasta K=2^65536 para J≤15 sin límite adicional de H. Un fallo en la primera visita de uno exige r>2^275994 y exponente de brecha 61/19 en general, 89/21 si h²⁰≥i¹¹ y 179/21 en el empate.

37. [Frecuencia de cuatro](FRECUENCIA_CUATRO.md). Un solo tramo de 2^⌊19L/100⌋ fechas con al menos una visita por cada 16 en promedio exige exponente 81/19 en caso de fallo, aunque h sea temprana. También hay restricciones para frecuencias muy bajas.

38. [El orden de las visitas](ORDEN_CUATRO.md). En 7m saltos con 3m+1 visitas, para m≥2 se garantizan cuatro en 66 fechas y pueden faltar en 65. Entre las pendientes en 64, el número de pares tiene la misma distribución que las ocupaciones de tres posiciones. La varianza de la proporción de pares tiende a 2/315.

39. [Visitas y pares en un origen](PAREJAS_LOCALES.md). En ausencia de la aproximación correspondiente a g=2250 un fallo exige 271P<171V en cada tramo. Con g=2373 exige 16/201<P/V<47/120. En los calendarios de 85 a 218 hay 1112 máscaras con P/V=1/2.

40. [Margen de los dos cortes](MARGEN_CORTES.md). Conservar los márgenes de 14 y 13 en dos rondas eleva el mínimo necesario de L a 276095. Un fallo exige una aproximación de exponente 190657/59343. Para g=2373 sólo queda estudiar hasta L=887579.

41. [Enlazar las ventanas](ENLACE_CORTES.md). Al mantener el estado común y acortar ocho paridades se exige L≥276214 y exponente 76273/23727 ante un fallo. En g=2372 la ausencia de la aproximación exige 15/199<P/V<95/241.

42. [Ventanas con pasado y futuro](VENTANAS_INTERIORES.md). Al reservar 64 fechas a cada lado y condicionar el corte largo se exige L≥276243 y exponente 152551/47449. Sin aproximación de exponente 1907/593, la última longitud abierta es 521817.

43. [El lugar del corte largo](ITINERARIOS.md). En las longitudes pendientes cabe a lo sumo un corte largo. Su posición y el recuento de cada tramo final exigen L≥276272 y exponente 762773/237227. Si falta la aproximación de exponente 1907/593 quedan 98686 longitudes hasta 389113.

44. [Una fase para toda la palabra](FASE_CONSTANTE.md). Cada código se cuenta al abrirse su intervalo de fases. Un fallo exige L≥276285 y exponente 381393/118607. Si falta la aproximación de exponente 1907/593 quedan 29609 longitudes hasta 315966.

45. [Cuántos sitios caben por palabra](CONTINUACIONES.md). Las continuaciones cierran la escala 2372. Con hasta cuatro sitios se resuelven las 29609 preguntas pendientes. Un fallo exige L≥276307 y una aproximación de exponente 1907/593.

46. [Qué conserva la terna terminal](TERMINAL.md). Tres sitios bastan sin margen en el tramo de 39753 longitudes. En g=2371, incluso con un sitio y separación perfecta falla el control de tamaño con los mismos pesos y d≤52.

47. [La rama de entradas impares](RAMA_IMPAR.md). Para cada profundidad queda una progresión de cada padre que resiste los tres cierres afines. Todo origen positivo acaba por abandonarla.

48. [Ocho vecinos a la salida](SALIDA_OCHO.md). En cada padre, a cada longitud s≥8 le corresponden al menos dos progresiones con menor. El cruce con el corte 19 resuelve el 27,91978 % de los orígenes pendientes en densidad natural.

49. [El paso obligado por un vecino](RIGIDEZ_SALIDA.md). Para s≥4E+17, E entradas pares tras la salida, el presupuesto afín obliga a pasar por el sitio exacto que fija la diferencia de pesos.

50. [La copa y el primer corte directo](CORTE_EXACTO.md). En una misma progresión de cada padre, a cada s≥109 la terna cubre todo mientras el menor plazo de F tiene media tres pasos adicionales y carece de máximo.
51. [Los seis umbrales](UMBRAL_35.md). En el corte de la terna hay una visita directa si y sólo si sirve la de cuatro impares. La demora empieza entre s=22 y s=35 según el peso inicial.

52. [La barrera por la posición de los pares](BARRERA_SALIDA.md). Los encuentros deciden F. La suma inferior a 3 excluye las tres reglas incluso tras muchos bloques.
53. [La primera terna tras salir](COPA_17.md). En las rachas largas, dos palabras permiten ternas en el paso 17. Añaden 7105 cruces frente a la regla directa.

54. [Cuándo alcanza un vecino al centro](DIFERENCIA_SALIDA.md). El criterio de diferencias sigue funcionando al fallar la comparación de alturas en h=22.
55. [Estabilidad universal](MESETA_UNIVERSAL.md). Los pares ya vistos acotan los pasos decisivos de la racha impar.
56. [La profundidad común de una terna](ARBOL_FINITO.md). Un corte en un índice basta para decidir. Si no hay plazo común, se conoce el primero de cada miembro.
57. [Bloques sin tope](BLOQUES_SIN_TOPE.md). Un impar inicial basta para cualquier cantidad de bloques de un par y tres impares. Es el mínimo uniforme.
58. [Dos impares entre pares](PARES_SEPARADOS.md). La separación puede variar. Si un mismo entero la mantiene siempre, su órbita tiende a infinito.
59. [La primera ruptura](PRIMERA_RUPTURA.md). Al leer IPP hay cinco clases con terna y sin plazo común de F. Con más impares iniciales y luego PP basta el corte 17.
60. [Una unidad por debajo](VECINO_ANTERIOR.md). El primer corte tras 16 con separación dos es 32. Una misma lectura abre seis progresiones.
61. [Visitantes desplazados](DESPLAZADOS.md). La unión con lo anterior alcanza el 35,82711 % de lo pendiente en los padres.
62. [Dos pasos por cifra y dos de base](DOS_POR_CIFRA.md). Para 1≤d≤2ᵏ y k≥1 hay una progresión de encuentros en 2k+2. Toda reunión de igual peso exige 6d<2ᴸ.
63. [El radio mínimo](RADIOS_MINIMOS.md). Esperar un índice cambia cuatro de los 1918 mínimos.
64. [La copa de los radios](COPA_RADIOS.md). Los 1918 padres ganan al paso 36. La unión se eleva al 36,59999 % de la población pendiente.
65. [Primer plazo](PRIMER_PLAZO.md). En 385 padres ganar lo antes posible exige alejarse más allá del visitante más cercano.
66. [Cifras tras la reunión](CIFRAS_PLAZO.md). En ocho padres hacen falta más cifras para certificar la ganancia en toda la clase.
67. [Enlazar antes de bajar](ANTES_DE_BAJAR.md). En 972 padres hay testigo por el radio mínimo sin descenso hasta el paso 52.
68. [Ocho niveles con altura](NIVELES_EN_PIE.md). En los 6800 padres hay enlace con espera adicional arbitraria hasta un plazo común de 50 para la reunión.
69. [Las seis cifras necesarias](PREFIJO_EN_PIE.md). Para cualquier prefijo que conserva la altura y tiene peso w basta ⌊log₂(3ʷ)⌋+6. La constante es óptima en general.
70. [Visita directa antes del descenso](ENLACE_PREVIO.md). Al liberar el visitante basta 25 en los 6800 padres y 24 falla en 25 de ellos.
71. [Quiénes siguen arriba](FRACCION_EN_PIE.md). En el paso 25 ya tienen enlace 357070 de 1967140 clases sin descenso.
72. [Para todo horizonte](RECUPERA_FRACCION.md). La fracción con enlace hasta 25 entre las que siguen arriba en H≥25 es al menos un 4 %.
73. [Fecha de una visita de un paso](FECHA_DE_UN_PASO.md). Se caracteriza en cualquier prefijo y bastan seis cifras después del corte por peso.
74. [Veintiocho frente a uno](VEINTIOCHO_UN_PASO.md). El plazo óptimo en los 6800 padres es 28 con un paso del menor. En el corte 25 esta regla explica 229195 enlaces.
75. [Los dos relojes](RELOJ_MINIMO.md). Esperar hasta 25 permite acortar el reloj del menor en 14185 clases.
76. [Tres pasos más](TRES_PASOS_MAS.md). Para cada H≥23 hay una progresión que obliga a usar el reloj H+3 en la primera reunión.
77. [El prefijo entero](PREFIJO_PIP.md). La fecha es 20, 21 o 23 más la valoración de un entero dado por el origen.
78. [Los demás prefijos PIP](PREFIJOS_PIP.md). Hay calendario exacto en otras 25 progresiones. Se reducen 1081 prefijos completos y siete octavos de otros 1544. La unión contabilizada alcanza el 37,64620 % de los 6800 padres.
79. [Una entrada tras PI](TERCERA_ENTRADA_PIP.md). Sólo hay F en el paso siguiente si a=1 y la entrada es par. Se comprueban las 1544 filas en Lean.
80. [Cuatro entradas tras PI](CUATRO_ENTRADAS_PIP.md). No dan visita desde a=9. En longitudes menores aparecen cinco excepciones de reloj máximo.
81. [Cuatro calendarios](CUATRO_CALENDARIOS.md). La misma identidad 9m=8n+7 se vuelve necesaria en salidas de otros dos padres. La unión sube al 37,77470 %.
82. [Todas las visitas tras una racha larga](SALIDA_UNIVERSAL.md). Los pares de antes y después acotan el número de sitios en cualquier corte.
83. [Los dos lados](NIVELES_PIP.md). En ocho de los 1544 prefijos hay un nivel derecho de distancia dos o cuatro. En los demás bastan los izquierdos bajo la cota.
84. [Reuniones desde PI](CRUCE_NIVELES_PIP.md). Desde 93 impares se decide F a 21 pasos. La unión con las reducciones previas llega al 37,78020 % de los 6800 padres.
85. [Los cinco restos](CINCO_EXTREMOS.md). Cada uno admite una primera visita con único menor de reloj H+3 para todo H≥42.
86. [Cota para 9m−8n](COTA_TERMINO.md). Ambos caminos se mantienen en pie. Los pesos de sus prefijos limitan el término.
87. [Fechas mínimas](MINIMOS_EXTREMOS.md). En los restos 7, 1, 0, 6 y 3 módulo nueve se empieza en 23, 26, 34, 34 y 42 respectivamente.
88. [Treinta prefijos](TREINTA_CALENDARIOS.md). Se reducen diez completos y veinte a medias. La cobertura acumulada sube al 37,78060 % de los 6800 padres.
89. [Qué cierran las fechas](CIERRE_FECHAS.md). Una fecha por origen pendiente equivale a Collatz.
90. [Una sola clase](UNA_CLASE.md). Cada una de cuatro clases de q bastaría si se demuestra 2q−1∼4q−1.
91. [Enlaces después de 25](ENLACES_POSTERIORES.md). Entre quienes siguen arriba en 30 se ganan 5099512 clases. Incluidos los descensos se alcanza el 68,96622 % de las subclases de los 6800 padres.
92. [Cociente de continuaciones](COCIENTE_VIVAS.md). En cada horizonte desde 30 los cinco pasos adicionales garantizan al menos un 25 % más de enlaces.
93. [Coste de las consultas](CONSULTAS_NUEVE.md). Para unir el índice a con la raíz bastan las preguntas en 11 módulo 12 hasta 9a exclusivo.
94. [Banda de la clase 11](BANDA_ONCE.md). Las reuniones entre Y y 18874368Y de esa clase implican la llegada a 1 hasta 288Y.
95. [Paso ternario](PASO_TERNARIO.md). El salto de 9 a 81 reduce 13 859 102 extensiones nuevas en el corte 30.
96. [Dos destinos](DOS_DESTINOS.md). Un menor en n o 3n+2 basta para reducir al origen. Con todos los relojes se acota la cobertura de esta regla.
97. [Extremos de los colores](ARCOS.md). Si los dos colores ocupan bastante longitud, el giro debe volver cerca del origen o cambiar una cantidad mínima de color.
98. [Multiplicidad de fallos](MULTIPLICIDAD_BANDA.md). Con un contraejemplo habría muchos fallos por banda, incluso descontando las consultas repetidas.
99. [Las dos hijas](DOS_HIJAS.md). Al duplicar la escala, cada fallo de la clase 11 explica a lo sumo 27 cambios de identidad.
100. [Cierre por escalas](ESCALAS.md). Para 0<s<1, O(Nˢ) fallos equivalen a O(Nˢ) excepciones a una identidad dominante.
101. [Un quinto más de plazo](PLAZO_QUINTO.md). El objetivo para los pares sigue fuera del alcance de ese reloj, aun permitiendo fechas distintas.
102. [Tres sitios](TRES_SITIOS.md). Se gana en todos los padres. La unión con la base tiene techo 73,642367 % incluso con visitantes de tiempo libre en 16.
103. [Rachas sin tope de visitante](RACHAS_SIN_TOPE.md). Las primeras llegadas a −1 acotan los desvíos de todas las longitudes.
104. [Una salida de longitud creciente](CUARTO_SALIDA.md). El hueco de los términos formales impide que el izquierdo aproveche un nivel anterior.
105. [Niveles a la derecha](NIVELES_SIN_TOPE.md). La suma de todos los niveles de 0 a K queda por debajo de 0,495, uniformemente en K finito.
106. [Salidas largas](SALIDAS_LARGAS.md). Incluso al fijar la racha exacta y dar tiempo libre a todos los visitantes, la fracción pendiente tiene orden inverso a la raíz del plazo de salida en el intervalo probado.
107. [Términos de las salidas](TERMINOS_SALIDAS.md). Se obtiene exactamente un representante sin fusión equilibrada con ningún nivel inferior por cada término distinto.
108. [Ventanas de escalas](VENTANA_ESCALAS.md). Para cerrar basta una cota en grupos separados de bandas.
109. [Dos relojes](DOS_RELOJES_CUARTO.md). La separación se aplica simultáneamente a todos los saltos.
110. [Elegir cualquier salto](SALTOS_SIMULTANEOS.md). Los términos desde −1/4 cuentan los pesos mínimos que quedan sin encuentro.
111. [Suma de esperas](ESPERA_RAMA.md). Dos identidades iniciales distintas obligan a gastar la longitud completa del bloque.
112. [La clase estable](TRES_DESDE_ONCE.md). Los catorce caminos y la cota de carga tres permiten elegir la distancia en cada origen.
113. [Una ley común](LEY_COMUN.md). Se mantiene un margen de peso contra todos los saltos en Ω(2^(0,918h)) orígenes.
114. [Conos uniformes](CONOS_UNIFORMES.md). Cada petición tiene menos visitantes, incluso al pasar a una antepasada menor.
115. [Tablas de visitantes](TABLAS_CONOS.md). Se comprueban 1 162 261 467 filas de nivel 20 con margen positivo.
116. [Nuevo umbral](UMBRAL_CONOS.md). El crecimiento mínimo de cada posible identidad permite dejar más casos sin decidir.

## Siguiente prueba

Al retomar la investigación, [comparar los padres pendientes](TANDAS.md#comparar-padres) para descubrir cómo cubrir las ramas que faltan en 212383. El primer hito es retirar un padre completo y dejar 6799.

### Otras líneas registradas

Aplicar las [tres preguntas](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md#tres-preguntas-para-cada-tanda) en [cada tanda](TANDAS.md). En Ratón, revisar el límite de los plazos con el nuevo objetivo y estudiar conexiones que sobrevivan a esa obstrucción. En Gatas y Ratón, cambiar el recuento o la cota de tamaño antes de extender la búsqueda de g=2371. Separar la libertad de variar el origen al fijar un patrón de las restricciones físicas sobre la palabra de un único origen. Estudiar si los bloques admiten inversas de ganancia suficiente cuando crece J y si el techo individual se extiende al prefijo completo. En Tritonas, la [primera salida fuera de S sin fusión corta](FUERA_MARCAS.md) no admite un plazo uniforme de fusión o vuelta a la forma afín, ni con relojes libres. El [descenso desde el origen](DESCENSO_MARCAS.md) permite eliminar preguntas fuera de la imagen. La [inducción simultánea](DOS_DESCENSOS.md) admite descenso de ambos lados en el interior de la inducción. Con [plazo individual](PLAZO_LOGARITMICO.md) se puede admitir la llegada a 1 en el corte. En [las potencias de dos](POTENCIAS.md) el corte tras un impar lleva a [tres progresiones](PROGRESION.md) que agotan d≤34. El [análisis por peso](PESO_POTENCIAS.md) excluye las mejoras hasta H=255 y clasifica todas las de g≤36 en 2396 progresiones. El [término intermedio](PREFIJO_PESO.md) completa la [reducción al orden cruzado](ORDEN_DIRECTO.md) hasta peso directo 38 y amplía la exclusión a H=269. El [cruce inverso](CRUCE_INVERSO.md) acota la cobertura incluso con d libre y plazo o peso logarítmicos. Estudiar los testigos que superan ambos ritmos.
