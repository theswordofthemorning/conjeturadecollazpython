# Cómo decidir la siguiente tanda del Zorro

15 de diciembre de 2026 · [Tres preguntas de la fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md#tres-preguntas-para-cada-tanda) · [La copa y las uves](../../FASE_2_RATON_CON_COLLATZ.md#la-copa-y-las-uves)

La copa es el mapa de los puntos donde se juntan las trayectorias. Nos interesa explicar cómo quedan conectados con el 1. Para cada cambio de fórmula registramos qué encuentros explica, qué ramas permite reunir y cuáles quedan por enlazar. Una rama puede crecer en altura sin requerir una regla nueva.

## Comparar padres

La [prioridad de la fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md#prioridad-de-la-fase-3) es retirar los 6800 padres pendientes. En cada tanda se usa el conjunto para descubrir reglas y se intenta cerrar un padre completo. El primero es 212383.

1. **C · Fijar qué falta.** Elegir una rama pendiente del padre objetivo y escribir qué enlace bastaría para cubrirla. Indicar qué otras ramas seguirían abiertas en ese padre.
2. **B · Buscar la diferencia que permite el enlace.** Localizar en los demás padres una rama comparable que ya tenga testigo. Explicar qué dato cambia y comprobar que todas las condiciones del testigo se cumplen para el mismo origen en el padre objetivo. Si el traslado falla, conservar el caso que lo impide.
3. **A · Medir qué se gana.** Contrastar la regla con las demás familias donde sea aplicable. Registrar por separado las ramas nuevas sin solapes, los padres retirados con prueba y el total que sigue pendiente. Si sólo mejora una cobertura parcial, el contador de padres queda igual.

El [piloto de diez padres](DIEZ_PADRES.md) muestra cómo elegir el contraste. Al ordenar las ramas por la misma coordenada q, ocho perfiles coinciden. El de 325567 difiere en una posición y el de 212383 en 148. Esas diferencias permiten preguntar qué condición hace posible el enlace en un padre y si también se cumple en otro.

## Una tanda

Al empezar, escribir la conclusión buscada y retroceder desde ella. ¿Qué quedaría resuelto si la tuviéramos? Elegir una familia, una pregunta y un criterio para decidir si continuar o cambiar de método. Al terminar, conservar las tres respuestas, también cuando una siga abierta.

| Pregunta | Qué se guarda | Cómo se contrasta |
|---|---|---|
| ¿Puede ocurrir todo en un mismo origen? | Mapa, dominio, unidad, origen o familia parametrizada, fechas, qué se mantiene fijo, procedencia de cada testigo y qué se pierde al agrupar. | Reconstruir el caso con el mismo parámetro. Si sólo se conoce la longitud, la altura o el resto, conservar esa limitación. |
| ¿Qué bastaría para concluir? | Implicación que se quiere probar, hipótesis, cota suficiente con constantes y rango, resultado actual y tramo abierto. | Revisar los extremos y la dirección de la implicación. Separar una condición necesaria de una garantía suficiente. |
| ¿Qué familias ganarían un enlace? | Familia completa, parámetro y dominio, sitio de encuentro, visitante menor o base demostrada, cobertura anterior y casos pendientes. | Comparar sobre la misma partición. Distinguir un encuentro local, una reducción a un menor y una llegada demostrada a 1. |

Una reducción para cada positivo mayor que 1 permite la [inducción global](../revision20261210/COBERTURA_DE_VISITAS.md#una-partición-que-cubre-todos-los-positivos). Una reducción en una sola familia puede enviar a otra todavía abierta. Para atribuirle la llegada a 1 hay que justificar esa dependencia. Si cambia el orden de inducción, se especifica qué disminuye y cuál es la base.

## Balance de cada mejora

**Acuerdo con Omar, 15 de diciembre de 2026.** Cada mejora de una fórmula debe explicar qué parte de la copa conecta y cuánto falta para cerrar el argumento. El método admite cambiar la tabla, la prueba y el orden de las tandas. Al decidir el paso siguiente se vuelven a mirar las tres preguntas juntas.

1. **Mismo origen.** En `casos.vinculo` escribir qué datos comparten el mismo parámetro y en `limite` qué compatibilidad queda sin demostrar. Si la unidad es una longitud o un patrón, explicar cómo se llega desde un origen real.
2. **Distancia al cierre.** Confrontar `meta` y `criterio` con `decision`. Dar el umbral suficiente y el alcanzado, o escribir la implicación que falta si el obstáculo es lógico. Si se desconoce el umbral, decirlo. Una proporción por sí sola no mide cuánto falta para una prueba.
3. **Copa.** En cada fila de `familias` indicar qué orígenes se enlazan, con quién, qué se hereda y qué se gana. En `falta` identificar la parte sin cubrir y si se sabe llegar a 1 desde el destino. Para comparar cantidades fijar la población, descontar solapes y contar por separado los padres completos. Si falta calcular una unión, dejarla abierta.

Antes de seguir afinando el mismo parámetro, explicar qué nueva decisión permitiría esa precisión. Si sólo adelanta una fecha conocida, registrar el resultado y buscar en las excepciones qué otra restricción podría producir un enlace o una cota suficiente.

### Aplicación al corte 30

| Pregunta | Respuesta de las tandas C22, B17, A18 y C23 |
|---|---|
| ¿Se conserva el origen? | [A18](ENLACES_POSTERIORES.md) fija las mismas 44 665 360 subclases que siguen en pie en 30. De ellas, 4 990 742 tenían enlace hasta 25 y 10 090 254 lo tienen hasta 30. Se ganan 5 099 512. |
| ¿Qué falta para cerrar? | [C23](COCIENTE_VIVAS.md) garantiza el 6,76 % en conjunto para cada horizonte desde 30. [C22](CIERRE_FECHAS.md) exige una fecha, posiblemente distinta, para cada origen pendiente. [B17](UNA_CLASE.md) ofrece otra vía suficiente aún abierta, reunir 2q−1 con 4q−1 para todo q positivo de una sola de cuatro progresiones. |
| ¿Qué ramas se conectan? | Con los descensos, 76 836 094 de 111 411 200 subclases admiten reducción a un menor al paso 30. Quedan 34 575 106 sin esa reducción. Ninguno de los 6800 padres se agota con este plazo. Sigue sin medirse la unión con las reglas de plazo variable. |

## Elección del método

- **C, razonar desde la conclusión.** Separar los casos lógicos y escribir qué los excluiría. Si la prueba cerraría una parte auxiliar, identificar el paso que falta para aplicarla a una familia.
- **B, conservar las conexiones.** Comparar las mismas ramas antes y después de recuperar un dato perdido. Si se elimina una combinación, guardar el motivo y un ejemplo. Si se conserva, distinguir la existencia de un origen de la mera compatibilidad con los filtros.
- **A, medir el alcance.** Fijar el cambio que se espera observar. Para dos reglas y dos condiciones usar [A/B/C/D](TABLA_FASE3.md). Para otras preguntas sirven una prueba directa, una tabla de casos, la búsqueda de testigos opuestos o una clasificación de enlaces entre familias.

El orden inicial es C → B → A. Se cambia de línea cuando la respuesta indica qué falta. Si una cota mejora sin modificar la decisión, revisar C. Si se mezclaron testigos, volver a B. Si una regla ya tiene prueba para toda la familia, estudiar qué queda fuera de ella. Una tanda termina con una decisión justificada, independientemente del número de ensayos.

Conservar los fallos, los casos frontera y los datos previos al cambio. Comprobar un patrón exploratorio en otra familia o rango sin usar. Separar deducción escrita, formalización en Lean, conteo exacto y muestra. Las afirmaciones científicas siguen en el [registro versionado](../coherencia20260913/registro.json) y las mediciones en [las series de fase 3](VARIACIONES.md#conservar-las-observaciones).

## Tres controles con evidencia anterior

En los enteros positivos, C y T dividen los pares por dos. En impares, C lleva a 3n+1 y T a (3n+1)/2. Se continúa después de 1. Cada reloj cuenta aplicaciones del mapa indicado desde cero.

| Ficha | Unidad y testigo | Qué queda cubierto |
|---|---|---|
| V00 · [La V del 10](../../FASE_2_RATON_CON_COLLATZ.md#el-primer-encuentro-del-7-y-el-3) | C lleva el 7 al 10 en diez pasos y el 3 al 10 en uno. | Desde el encuentro, 10 ⇒ 16 ⇒ 4 ⇒ 1. Cada flecha agrupa dos pasos clásicos. Se conoce la llegada de este par. |
| V01 · [Vicuñas](../revision20261210/COBERTURA_DE_VISITAS.md#una-partición-que-cubre-todos-los-positivos) | Para todo entero k≥0, T(8k+7)=12k+11. El mismo k fija ambos números. | Cada miembro de 12k+11 tiene un visitante menor. Es una reducción ya conocida. |
| A00 · [Continuaciones](CONTINUACIONES.md#cuánto-aporta-el-margen) | Un voto por longitud L. Con observación hasta 52 pasos, L=286196 pasa de ninguna regla a ambas al admitir cuatro sitios en vez de tres. | Se resuelve una pregunta de longitud en g=2372. El voto por sí solo no identifica una familia nueva de orígenes. |

## C01 · Qué daría resolver la transferencia

**Pregunta.** ¿Se puede extender a toda una progresión el encuentro que ya conocemos para un origen? Se aplica el [marco de Gatas y Ratón](RETORNO_ESTRECHO.md#pregunta-en-un-origen-fijo). Hasta H inclusive, Tʲn≥n y las trayectorias de n y n+1 no superan 17n/2. En H se fusionan con igual número de entradas impares en los H pasos. Llamamos i y h a las primeras fechas de visita de un menor con hasta uno y hasta cuatro pasos del visitante, respectivamente, sin superar la fecha visitada. Suponemos que existe i y falta F(1,i).

**Qué se mantiene unido.** Fijar n, i, h y r=n mod 2ⁱ. Escribir Xⱼ=Tʲr y pᵢ para el número de entradas impares de n antes de i. Las [dos procedencias del par](CUPO_RESTO.md#dos-maneras-de-obtener-la-misma-desigualdad) se conservan por separado.

| Vía | Par (q,a) | Precaución |
|---|---|---|
| Primera visita | (i−1,pᵢ−1) | Hay que verificar para este par el límite de tamaño usado en la deducción. |
| Repetición Xⱼ=Xₖ, 21≤j<k≤i | (k−j, número de entradas impares de r entre j incluido y k excluido) | Se repite un sitio de r. Al levantar a n los sitios pueden separarse. |

La [elección del exponente](CONTINUACIONES.md#del-número-de-sitios-al-exponente) permite escoger la vía con la conclusión más fuerte. No autoriza a tomar q de una vía y a de otra, ni a imponer al mismo par dos propiedades demostradas para pares posiblemente distintos.

**Qué bastaría.** Sin hipótesis adicional sobre h, el [resultado vigente](CONTINUACIONES.md#enunciado) exige que algún par de enteros a≥0 y 2^65536<q≤i satisfaga, con logaritmos naturales,

    0 < λ = q log 2 − a log 3 < 1 / (2048 · (q+1)^(1907/593)).

Para excluir el fallo bastaría demostrar λ≥1/(2048·(q+1)^(1907/593)) para todos los pares con λ>0 que pueda dar esa deducción. El límite inferior de q es estricto. Sigue abierta la exclusión. La formalización de la condición necesaria es [parcial](CONTINUACIONES.md#verificación-y-límites).

Como referencia para elegir un ensayo, el [análisis de la brecha](RETORNO_ESTRECHO.md#cuánto-se-tendrían-que-acercar-las-potencias) distingue el caso h²⁰≥i¹¹. Allí bastaría la **hipótesis** λ≥1/(32·q^4,235) para los pares pertinentes. Quedaría justificar esa hipótesis y examinar el caso h²⁰<i¹¹. Antes de variar g se compara el exponente buscado 10000/g−1, la constante y el rango con una cota inferior justificada. No se conoce una escala que por sí sola cierre la transferencia.

**Familias.** Si se prueba F(1,i), habrá j≤i, d≤min(j,1), R=n mod 2ʲ, 0<m<R y 0<b≤2ʲ con

    Tᵈ(m+bt) = Tʲ(R+2ʲt)    para todo entero t≥0.

El visitante es menor incluso para t=0 y para b=2ʲ, pues la diferencia es (R−m)+(2ʲ−b)t>0. Esto da una reducción para la progresión completa. Para contar familias nuevas faltan los certificados concretos y el cruce con la cobertura previa. Siguen pendientes los orígenes sin visita conocida y los que quedan fuera del marco. Esta revisión no incorpora ninguna nueva familia demostrada.

## B01 · Siguiente contraste

Partir de las [continuaciones por altura](CONTINUACIONES.md#contar-las-continuaciones). A igualdad de palabra y condiciones exteriores, comparar tres agrupaciones anidadas. La primera conserva la altura terminal, la segunda añade el resto módulo 81 y la tercera conserva la terna terminal completa. Comprobar primero que cada dato añadido viene fijado por el código. Reunir de nuevo los grupos para recuperar la referencia.

Guardar por ventana el código o su testigo reproducible, la agrupación, el estado, el conjunto de continuaciones o su referencia, la separación G(m), el límite 2ᵈ y el veredicto. Usar como control la igualdad 2ᵈ=G(m), que se admite. Si se recupera separación, buscar en qué longitudes cambia la decisión y si puede aprovecharse en un origen común. Si sólo cambian los tamaños de los grupos, revisar la restricción que falta antes de ampliar el cálculo. La [escala 2371](CONTINUACIONES.md#siguiente-contraste) queda como ensayo posible.

**Resultado de B01 y C02.** En [la terna terminal](TERMINAL.md) se cubren las tres últimas longitudes con hasta tres sitios. El segundo ensayo muestra otra solución para la última usando sólo altura y resto. La [obstrucción de tamaño](TERMINAL.md#qué-bloquea-la-escala-2371) descarta mejorar únicamente la separación en el catálogo para g=2371. Pasamos a preguntar qué familias de Ratón se pueden resolver al abrir más ramas.

## C03, B02 y A01 · Desde el primer par

[C03](RAMA_IMPAR.md) localiza en cada padre una rama que impide terminar con las tres reglas afines a plazo fijo. Se puede preguntar por el primer par porque todo positivo lo encuentra. [B02](SALIDA_OCHO.md#dos-condiciones-que-funcionan-en-todas-las-clases) obtiene entonces dos progresiones por padre y longitud s≥8. El tiempo de encuentro depende de s. [A01](SALIDA_OCHO.md#qué-gana-la-copa) conserva el mismo W para los ocho vecinos y reconstruye el solapamiento con la búsqueda anterior. Los 6800 padres aún tienen casos por resolver.

## C04, B03 y A02 · El primer corte directo

[C04](RIGIDEZ_SALIDA.md) parte de una visita hipotética y determina el sitio por el que tendría que pasar. [B03](CORTE_EXACTO.md#cómo-se-reúnen-las-ramas) fija tres sitios que se reconocen en bloque y prueba que la primera reducción directa puede tardar tanto como se quiera. [A02](CORTE_EXACTO.md#distribución-de-la-espera) conserva la misma progresión, obtiene la ley exacta y la contrasta en dos padres. Para probar la exclusión importa el número de pasos pares posteriores, que se mantiene en 23 al alargar la segunda racha.

## C05 y B04 · Decidir por una sola pendiente

[C05](UMBRAL_35.md#la-inversión-conserva-el-origen-y-su-pendiente) baja el umbral uniforme a 35. Un testigo en 34 llevó a separar las clases por peso. [B04](UMBRAL_35.md#un-visitante-que-decide-todos-los-pesos) obtiene los seis umbrales exactos. La pendiente de un solo visitante de cuatro impares decide si existe cualquier visita directa en el corte de la terna. El segundo recorrido verifica también la escala de cada espera desde el origen.

## C06, B05 y A03 · Los tres sitios tras salir

[C06](BARRERA_SALIDA.md) reduce F a los encuentros de niveles inferiores y excluye las tres visitas cuando una suma sobre los pares es menor que 3. [B05](COPA_17.md#una-tabla-para-los-tres-sitios) lleva el criterio a la izquierda y a la derecha usando la misma palabra del centro. [A03](COPA_17.md#las-dos-salidas-del-paso-17) conserva las dos primeras salidas con terna por padre y distingue las que ya tienen F de las que ganan un enlace.

## C07, B06, A04 y C08 · Una decisión sobre toda la progresión

[C07](DIFERENCIA_SALIDA.md) decide la entrada por diferencias. [B06](MESETA_UNIVERSAL.md) quita la restricción de padre y acota los plazos relevantes mediante los pares anteriores. [A04](DIFERENCIA_SALIDA.md#cuatro-palabras-de-salida) encuentra una palabra que falla la comparación de alturas y conserva la demora. [C08](ARBOL_FINITO.md) decide con un representante si una terna entera admite un plazo común de F y da la fecha individual cuando falla.

## C09 y A05 · El borde de los bloques

[C09](BLOQUES_SIN_TOPE.md) fija s antes de aumentar el número de bloques. Basta un impar y con cero falla la exclusión. [A05](BLOQUES_SIN_TOPE.md#la-frontera-s0) comparte los mismos orígenes en veinte cortes del borde y separa la entrada temprana de la terna de la primera visita al centro.

## C10 · Separación entre pares

[Dos impares](PARES_SEPARADOS.md) bastan para impedir las tres reglas a cualquier profundidad, con separación variable. Cada lectura finita se puede realizar en todos los padres. Una lectura infinita en un mismo entero obligaría a su órbita a tender a infinito.

## C11 y A06 · Dos pares y la visita que se adelanta

[C11](PRIMERA_RUPTURA.md) separa PIP de PP. Tras una racha inicial de al menos dos impares seguida de PP se puede decidir en el corte 17. [A06](PRIMERA_RUPTURA.md#las-cinco-progresiones-donde-sólo-sirve-la-copa) identifica las cinco clases con terna sin F al leer IPP. En ellas la fecha de F se conoce miembro por miembro y es imposible acotarla en común.

## C12, B07 y A07 · Conservar la distancia entre dos sitios

[C12](VECINO_ANTERIOR.md) encuentra en seis padres la primera visita a X−1 con separación dos. [B07 y A07](DESPLAZADOS.md) permiten otras distancias y cruzan las reuniones con la cobertura previa. El radio 128 y el plazo 21 añaden reducciones en 4882 padres.

## C13, B08 y A08 · Cuánto cuesta cerrar una distancia

[C13](DOS_POR_CIFRA.md) da cotas en ambos sentidos y una progresión de reducción en cada prefijo compartido. [B08](RADIOS_MINIMOS.md) determina los radios mínimos en los 1918 padres. [A08](COPA_RADIOS.md) obtiene una ganancia en cada uno al paso 36. El padre 458751 permite contrastar distancia mínima y rapidez del encuentro.

## B09, A09 y C14 · Qué se adelanta

[B09](PRIMER_PLAZO.md) deja libre la distancia y [A09](CIFRAS_PLAZO.md) exige una clase entera fuera de los enlaces anteriores. [C14](ANTES_DE_BAJAR.md) compara las fechas en el mismo origen. En 972 padres hay una progresión con enlace por el radio mínimo y sin descenso hasta 52. El plazo de espera puede alargarse cuanto se quiera eligiendo una subprogresión.

## B10, C15 y A10 · De los padres a cualquier prefijo

[B10](NIVELES_EN_PIE.md) permite los ocho niveles y encuentra un testigo en cada padre. [C15](PREFIJO_EN_PIE.md) da un plazo en función del peso para cualquier prefijo que conserva la altura. [A10](ENLACE_PREVIO.md) determina el plazo mínimo común en los 6800 padres con libre elección de la visita afín. Queda medir cuántos orígenes se enlazan cuando ya se han fijado las cifras.

## A11 y B11 · La población que sigue arriba

[A11](FRACCION_EN_PIE.md) fija los parámetros de los orígenes y compara a quienes no han bajado con quienes ya tienen enlace. [B11](RECUPERA_FRACCION.md) conserva al menos el 4 % de visitas previas al 25 inclusive entre las clases que siguen arriba en cualquier corte posterior. En cada padre se garantiza al menos una de cada 63159.

## C16 y A12 · Un solo paso del menor

[C16](FECHA_DE_UN_PASO.md) determina las fechas posibles en un prefijo cualquiera. [A12](VEINTIOCHO_UN_PASO.md) fija el plazo común de 28 en los 6800 padres y compara hasta 25 los enlaces de un paso con todas las visitas directas.

## A13 y C17 · Fijar la primera fecha

[A13](RELOJ_MINIMO.md) distingue el primer encuentro del que acorta más el reloj del menor. [C17](TRES_PASOS_MAS.md) encuentra familias con cada H≥23 donde el primer encuentro obliga a usar H+3 pasos del menor.

## B12, C18 y A14 · Qué queda del prefijo completo

[B12](PREFIJO_PIP.md) recupera cada índice de PIP. [C18](PREFIJOS_PIP.md#por-qué-la-misma-prueba-vale-con-una-racha-arbitraria) comprueba centro y derecha en el mismo origen. [A14](PREFIJOS_PIP.md#qué-se-cuenta-una-sola-vez) separa los descensos, las reuniones antes de bajar y los solapes con las coberturas previas. La siguiente entrada tras PI queda como prueba discriminante.

## C19, A15 y B13 · Una prueba local y el regreso a la familia

[C19](TERCERA_ENTRADA_PIP.md) da el criterio de la entrada siguiente a PI. [A15](CUATRO_ENTRADAS_PIP.md) estudia cuatro entradas y separa las cinco excepciones con reloj máximo. [B13](CUATRO_CALENDARIOS.md) recupera tres progresiones completas detrás de esas cinco excepciones.

## C20, B14 y A16 · Qué pasa al mirar los dos lados

[C20](SALIDA_UNIVERSAL.md) reduce cualquier salida que satisfaga una cota de longitud a una lista finita. [B14](NIVELES_PIP.md) encuentra los niveles disponibles en las 1544 filas de tipo I. [A16](CRUCE_NIVELES_PIP.md) mide las reuniones y los solapes. La lista decide también la ausencia de F en un plazo cuando la racha es larga.

## B15, C21, A17 y B16 · El visitante de reloj máximo

[B15](CINCO_EXTREMOS.md) intercambia las entradas y consigue los cinco restos. [C21](COTA_TERMINO.md) acota el término con ambos caminos. [A17](MINIMOS_EXTREMOS.md) excluye las fechas anteriores y guarda los competidores. [B16](TREINTA_CALENDARIOS.md) vuelve dos pasos atrás y contesta para todos los índices de diez prefijos y la mitad de los otros veinte.

## C22, B17, A18 y C23 · Cuánto se cierra al conocer la fecha

[C22](CIERRE_FECHAS.md) separa la fecha por origen del origen por fecha. [B17](UNA_CLASE.md) da una condición suficiente de dos reuniones en una sola fila. [A18](ENLACES_POSTERIORES.md) recupera la población en pie y compara los mismos índices con y sin las reuniones posteriores a 25. [C23](COCIENTE_VIVAS.md) da una garantía conjunta del 6,76 % para cada horizonte desde 30. La pregunta individual sigue abierta.

## C24, B18, A19 y C25 · Coste de la inducción y dos destinos

[C24](CONSULTAS_NUEVE.md) controla qué reuniones necesita cada índice para bajar. [B18](BANDA_ONCE.md) permite omitir índices pequeños si se demuestra una banda suficientemente amplia. [A19](PASO_TERNARIO.md) abre las mismas extensiones del origen y eleva la cobertura al 70,34840 %. [C25](DOS_DESTINOS.md) cambia las posiciones visitadas y alcanza el 71,89471 % en otra unión con la misma base. Su límite superior, 72,270648 %, aconseja estudiar encuentros posteriores o una regla de inducción distinta.

## C26 y B19 · Si hubiera un contraejemplo

[C26](ARCOS.md) relaciona la cantidad de separaciones entre dos colores con el coste de girar sus intervalos. En [B19](MULTIPLICIDAD_BANDA.md) un origen que no llegara a 1 obligaría a muchos fallos distintos de reunión en cada banda alta. Se conoce una potencia necesaria para esa cantidad. Falta acotarla por arriba.

## A20 y C27 · Pasar de una escala a otra

[A20](DOS_HIJAS.md) impone todas las congruencias de la misma consulta. De las 328 posiciones sólo 27 pueden usar el mismo fallo. [C27](ESCALAS.md) transfiere el recuento a una sola identidad. Con el resultado de Krasikov y Lagarias, O(N^0,84) fallos acumulados en la progresión bastarían para cerrar la copa. Una prueba de reunión que deje esa cantidad sin clasificar sería suficiente.

## C28, B20 y A21 · Qué reloj impide el cierre

[C28](PLAZO_QUINTO.md) deja demasiadas parejas sin comprobar para el objetivo de C27 si sólo se espera hasta 6h/5. [B20](TRES_SITIOS.md) amplía las visitas y alcanza 72,62625 % en los padres, con garantía del 17,72 % en pie. [A21](RACHAS_SIN_TOPE.md) explica por qué liberar el reloj del visitante sigue sin cerrar ninguna rama de impares a plazo fijo del origen.

## C29, B21, A22 y C30 · Salidas de la rama

[C29](CUARTO_SALIDA.md) mantiene más del 56,64 % sin certificado en una progresión de cada padre. [B21](NIVELES_SIN_TOPE.md) suma todos los niveles de la derecha hasta cualquier distancia finita. [A22](SALIDAS_LARGAS.md) da el mismo orden de pendientes con un solo visitante y con todos los de los tres sitios, para cada longitud exacta s y 256≤h≤s/2 pasos adicionales. [C30](TERMINOS_SALIDAS.md) convierte la multiplicidad de las fórmulas en un recuento de encuentros físicos.

## B22, C31, A23, C32 y B23 · Impedimentos para la copa completa

[B22](VENTANA_ESCALAS.md) permite dejar huecos arbitrariamente largos entre grupos de bandas. [C31](DOS_RELOJES_CUARTO.md) y [A23](SALTOS_SIMULTANEOS.md) cuentan las reuniones con todos los saltos a la vez. [C32](ESPERA_RAMA.md) admite distancias distintas en una misma rama. [B23](TRES_DESDE_ONCE.md) traslada el objetivo a la clase estable 2 módulo 9. Las tres preguntas se conservan en los registros de cada tanda.

## C33, B24, A24 y C34 · El exponente de cierre

[C33](LEY_COMUN.md) elige la misma ley de paridades para todos los saltos de un origen. [B24](CONOS_UNIFORMES.md) induce en el número de visitantes a corte fijo y [A24](TABLAS_CONOS.md) verifica las filas enteras de nivel 20. [C34](UMBRAL_CONOS.md) admite exponente 0,91 con pérdida subpolinómica en la clase estable. La barrera de C33 sigue siendo suficiente para descartar el plazo de un 7,9 % adicional.

## C35, B25 y A25 · De la continuación real al fallo menor

[C35](CONTINUACION_REAL.md) trata el cuarto adicional sin asignar bits libres a la continuación. [B25](FALLO_MENOR.md) aprovecha que los dos sitios pueden descender aunque sigan separados. [A25](PREFIJO_IMPAR.md) determina el exponente de los casos pendientes de ambas pruebas a tiempo h. Falta encontrar un representante suficientemente bajo para los que no descienden dentro del plazo.

## C36 y B26 · Cuando el menor visitante es demasiado grande

[C36](ENTRADA_EXTERNA.md) calcula el menor visitante de una familia alta con un plazo propio. [B26](CONSULTA_ANTERIOR.md) conserva esa misma obstrucción en una progresión donde las consultas anteriores resuelven el primer sitio. Falta controlar el segundo sitio cuando sigue alto y trasladar la regla a otras progresiones.

## B27, B28 y A26 · Enlazar dos sitios altos

[B27](CONSULTAS_CORTAS.md) añade las entradas de tres progresiones y restringe la valoración de un primer fallo. [B28](TRIANGULO.md) usa dos reuniones menores sin exigir descensos y cuenta los solapes de las dos orientaciones. [A26](ENTRADA_MENOR.md) excluye el acceso corto desde cualquier consulta menor en una familia de exponente 0,949955… con relojes propios sublineales. Falta enlazar esa familia cuando termina la racha.

## C37 y A27 · Cuánto cuesta tocar la primera meta

[C37](COSTE_ACCESO.md#una-obstrucción-en-cada-franja) construye un testigo por franja para caminos que alternan los dos sentidos. [A27](COSTE_ACCESO.md#cuántos-orígenes-escapan-a-un-reloj-lineal) compara la cuenta a h/61 pasos inversos con la cota suficiente de 0,91. En k=1156437 se conoce el acceso en veinte pasos. B29 extiende el testigo a una progresión por cada b≥2.

## B29, B30 y A28 · Cómo recuperar una primera entrada

[B29](ENTRADA_OCHENTA.md) explica el acceso de veinte pasos y alcanza el corte del extremo opuesto, con una consulta auxiliar en el borde par. [B30](PLAZO_OCHO.md#separar-los-dos-plazos) combina barrera y acceso para un mismo origen. [A28](PLAZO_OCHO.md#cuántos-índices-se-recuperan) recupera al menos 2^(0,915h) índices con el acceso impedido hasta h directos y ⌊h/100⌋ inversos. Falta cubrir el complemento.

## C38, B31 y A29 · Del mínimo de una entrada al grafo

[C38](MINIMO_ENTRADA.md) minimiza sobre los múltiplos de 3ʳ y separa esa pregunta del acceso a un índice dado. [B31](GRAFO_ANTERIORES.md#regla-y-orden-de-las-operaciones) permite todas las cadenas de consultas anteriores a plazo fijo por extremo. [A29](GRAFO_ANTERIORES.md#qué-queda-sin-contacto) separa los 108 514 pendientes con h=20 y H=24. Falta explicar la ausencia del primer contacto de y.

## C39, A30 y B32 · Cuánto tarda el segundo lado en acceder al grafo

[C39](RACHA_DERECHA.md#criterio-exacto) determina los plazos posibles durante la racha inicial de y al variar k múltiplo de 3ʳ para r≥2. [A30](RACHA_DERECHA.md#cuánto-ayuda-avanzar-desde-y) compara los mínimos hasta r=100 y certifica una obstrucción por franja. [B32](PLAZO_TREINTA_CUATRO.md) fija el primer plazo del grafo para k=1048579 y una progresión infinita. El paso de inducción usa la reunión del índice 567512 en el primer término.

## C40 y A31 · Del contacto a la primera decisión

[C40](FECHAS_GRAFO.md#el-índice-mínimo-de-una-componente) exige un par anterior cuyos dos prefijos carecen de contacto previo si la componente sigue sin corte pese a tener contacto. [A31](FECHAS_GRAFO.md#los-cinco-casos) compara los mismos índices en once plazos y reconstruye los cinco retrasos. En k=1505305 y k=1629095 falta explicar el enlace de la componente pequeña después de 34.

## B33, C41, C42 y A32 · Qué se gana al exigir la llegada de ambos extremos

[B33](CINCO_CONTACTOS.md) certifica los cinco plazos mínimos mediante dos cortes y la exclusión de todos los plazos menores. Sólo la última fila requiere la arista que une la pareja auxiliar. [C41](INDUCCION_AISLADAS.md#una-raíz-distinta-por-ganancia) asigna raíces distintas a las ganancias cuando el plazo no disminuye. [C42](INDUCCION_AISLADAS.md#qué-hace-falta-probar) reduce la inducción a las parejas con algún lado sin apoyo y exige una salida adicional si faltan ambos apoyos.

[A32](INDUCCION_AISLADAS.md#comparación-por-índice) conserva la franja de h=20 y el plazo 24. Se ganan 120 y se pierden diez. Las diez reuniones aisladas tienen salida en 53 pasos o menos. Faltan la reunión de las otras 238 parejas sin apoyo y la de los 108 156 casos con un solo lado pendiente, salvo que se consigan apoyos adicionales.

## B34, C43 y A33 · Visitas desde x

[B34](CRIBA_IZQUIERDA.md#las-siete-clases) deja siete clases necesarias. En seis se supera y antes del paso 20. En la restante se llega a los primeros extremos de n y 3n con n mayor que k. [C43](CRIBA_IZQUIERDA.md#criterio-exacto) caracteriza los índices positivos sin visita de x a extremos anteriores en los pasos cero a veinte. Son 43 080 restos por período de 9 437 184. [A33](CRIBA_IZQUIERDA.md#aplicación-a-las-raíces) localiza las 248 parejas sin apoyo de A32 en tres clases, con 199, 39 y 10 índices respectivamente. Queda explicar qué impide el contacto cuando se admite una fecha positiva del visitante.

## C44, B35 y A34 · Dos relojes y tres progresiones

[C44](VISITANTE_TRES.md#criterio-exacto) fija tres pasos del visitante. Para cada resto binario, la llegada y la desigualdad de índices se contrastan en la misma fila. Se obtienen 99 238 clases módulo 28 311 552 y una [regla de intervalo](VISITANTE_TRES.md#intervalos). [B35](TRES_CLASES_IZQUIERDA.md#los-dos-vecinos-de-una-racha) usa el final de la racha para elegir un visitante menor en dos de las clases. A plazo ⌊6h/5⌋ quedan tres progresiones y una única excepción resuelta hasta 1. [A34](VISITANTE_TRES.md#control-por-índice) compara los 4789 de A33. A 24 quedan 883 sin contacto izquierdo y las tres reuniones con apoyo derecho explican los 880 pendientes de ese lado. Falta estudiar los casos con apoyo sólo en x.

## C45, B36 y A35 · Primeras entradas y corte de y

[C45](RACHA_INTERIOR.md#las-cuatro-familias) conserva el mismo visitante y desfase hasta la primera coincidencia. Las entradas en los pasos uno y dos de la racha requieren desfases de al menos 22 y 28. [B36](CORTE_DERECHA.md#primer-cruce-por-peso) prueba que para k≥43 en los primeros 31 pasos el primer cruce de peso coincide con el corte de y. [A35](CORTE_DERECHA.md#alcance-medido-a-24-pasos) contrasta las franjas h=20 y 21 a 24 pasos. El primer desfase nuevo aparece en k=3 835 215. Entre los pendientes de h=20 con apoyo sólo en x se ahorran 236 837 consultas adicionales tras el filtro módulo 3. Queda estudiar las visitas a partir de dos pasos después de la racha impar.

## C46, B37 y A36 · Dos pasos tras la racha de y

[C46](SALIDA_RACHA.md#las-tres-familias) fija el otro predecesor y encuentra los desfases mínimos 11 y 17. [B37](CONSULTA_SALIDA.md#árbol-inverso) sustituye la llegada en s+2 hasta j=24 por dos metas por rama. [A36](CONSULTA_SALIDA.md#conteos-con-plazo-fijo) coteja cada visitante en h=20 y 21 y mide el ahorro de consultas sobre los 107 524 pendientes derechos. Los plazos mayores conservan los umbrales. Queda abierta la reunión eventual de los pendientes.

## C47, B38 y A37 · Tercer paso tras la racha de y

[C47](UMBRAL_TERCERO.md#los-cuatro-pares) recupera cuatro pasos pares antes de la reunión. El término constante 2 da una cota de j creciente con s. [B38](PRIMERA_TERCERO.md#cuatro-anticipaciones) proyecta las parejas a índices y prueba que 86 clases son primeras a plazo 24. [A37](PRIMERA_TERCERO.md#conteos-a-plazo-fijo) mide las dos franjas y las consultas que permanecen tras el filtro. Falta controlar las visitas que se incorporan al ampliar el plazo.

## C48, B39 y A38 · Huellas y enlaces entre pendientes

[C48](HUELLAS_PREFIJO.md) relaciona cada valor del prefijo con sus vecinos y certifica la reunión con relojes efectivos acotados. En 12 módulo 16 se ganan dos excepciones al plazo ordinario. [B39](INDUCCION_HUELLAS.md#dos-reducciones-exactas) permite llegar a un inicio de índice menor, aunque su lado también requiera justificación. [A38](INDUCCION_HUELLAS.md#enlaces-entre-pendientes) cuenta por separado parejas y lados. En h=20 quedan 52 627 parejas y se observan 379 enlaces entre lados pendientes. El límite abierto es garantizar una salida de cada lado en todas las franjas.

## C49, B40 y A39 · Primeras visitas y peso de los enlaces interiores

[C49](BORDE_HUELLAS.md) reduce las dos primeras fechas posibles a cuatro progresiones. [B40](PESO_INTERIOR.md#diez-enlaces-como-máximo) acota las cadenas por el número de impares. Dentro de una franja desde h=20 se alcanzan diez enlaces de duración mínima 28 en un total de 394 pasos. Es el máximo hasta 400. [A39](PESO_INTERIOR.md#sobre-las-franjas-medidas) distingue las visitas a un inicio de la misma franja de las que terminan en otro lado pendiente. En h=20 se cubren 2 832 parejas más mediante las dos fechas. Falta determinar si los lados sin apoyo permiten las cadenas extremas.

## C50, B41 y A40 · Exclusión de nueve al plazo de la franja

[C50](NUEVE_ENLACES.md#las-diecisiete-duraciones) reduce nueve enlaces de duración mínima H+4 y suma hasta 400 a diecisiete fechas en siete franjas. [B41](NUEVE_ENLACES.md#resultado-y-alcance) da una cota de ocho con un ejemplo de siete. [A40](NUEVE_ENLACES.md#el-recuento-que-falta-en-lean) comprueba la hipótesis finita con dos enumeraciones independientes. Se permiten todas las visitas y se comparan con las primeras. Faltan la certificación del recuento en Lean y la cuestión de ocho enlaces.

## C51, B42 y A41 · Máximo de siete

[C51](OCHO_ENLACES.md#dos-duraciones-forzadas) limita la altura y el índice de salida de cada sufijo. [B42](OCHO_ENLACES.md#plan-de-ocho-enlaces) prueba que los filtros conservan cualquier cadena de ocho. [A41](OCHO_ENLACES.md#recuento-de-prefijos) excluye ocho por cálculo entero. Se mantiene el testigo de siete de B41. La falta de apoyo en todas las salidas sigue siendo una condición adicional.

## C52, B43 y A42 · Entrada en s+4

[C52](ENTRADA_CUARTO.md#seis-metas) obtiene las metas de la inversión y el límite 2s+3≤j. [B43](ENTRADA_CUARTO.md#consecuencia-para-los-pendientes) exige j≥25 para una entrada desde una derecha todavía sin apoyo de una pareja pendiente al plazo adaptativo. [A42](ENTRADA_CUARTO.md#dos-franjas-al-reloj-fijo) distingue las entradas de las primeras fechas de y alcanzadas por cualquier visitante en dos franjas.

## C53, B44 y A43 · Sincronía en parejas dobles

[C53](SINCRONIA_DOBLE.md#separación-de-potencias) obliga a relojes iguales hasta 400 en los dos prefijos sin apoyo. [B44](SINCRONIA_DOBLE.md#visitantes-y-cuarto-paso) excluye encuentros hasta la fecha 13 y aplica el resultado a s+4. [A43](SINCRONIA_DOBLE.md#plazo-propio-de-la-franja-21) compara H=24 y 25 en la franja 21. La longitud observada de una cadena incluye su última visita a un índice anterior.

## C54, B45 y A44 · Primera reunión de dos lados sin apoyo

[C54](QUINCE_DOBLE.md#dos-caminos-hacia-índices-menores) obtiene apoyo derecho en dos clases. [B45](QUINCE_DOBLE.md#la-progresión-restante) establece el mínimo de quince y el primer índice al plazo adaptativo. [A44](QUINCE_DOBLE.md#ausencia-de-apoyo-para-a373) compara dos recorridos completos sobre los índices anteriores y comprueba un certificado de apoyo para cada candidato menor.

## C55, B46 y A45 · Desplazamientos del primer índice con fecha quince

[C55](LEVANTAMIENTO_QUINCE.md#dos-salidas-desde-la-fecha-40) enlaza los desplazamientos de período 2⁴² con índices menores e invierte las operaciones de la huella. [B46](LEVANTAMIENTO_QUINCE.md#un-solo-índice-descarta-los-exponentes-menores) descarta los exponentes menores mediante K+275·2⁴¹. [A45](LEVANTAMIENTO_QUINCE.md#dos-comprobaciones-finitas) contrasta el cierre completo por bandas con una partición por tamaño y controla el umbral 40 en K.

## C56, B47 y A46 · Una decisión mediante dos continuaciones

[C56](PESO_UNIFORME.md#salida-en-un-mismo-índice) convierte la visita a un extremo menor o el corte en una señal de peso y residuo hasta 400 pasos. [B47](PESO_UNIFORME.md#por-qué-un-fallo-produce-infinitos-índices) construye desplazamientos arbitrariamente grandes si falla una de las dos prolongaciones en la clase 30 805 módulo 32 768. [A46](PESO_UNIFORME.md#cuántas-clases-quedan-sin-garantía) acota las clases sin garantía por ambos lados y las cuenta de 20 a 399. La salida de cualquiera de los dos lados basta porque se reúnen en quince.

## C57, B48 y A47 · La diferencia que aportan los vecinos

[C57](CINCUENTA_PESO.md#el-residuo-50) justifica el apoyo en un valor par de residuo 50 cuando 2z+1<y. [B48](CINCUENTA_PESO.md#plazos-y-exponentes) mide la diferencia entre la garantía de visita o corte y la cobertura por huellas. [A47](CINCUENTA_PESO.md#las-seis-parejas-pendientes) enlaza los seis supervivientes de la clase en 20≤h≤26 con un índice menor ampliando el plazo hasta 53. Queda abierta una cota para las demás franjas.

## C58, B49 y A48 · Seis mínimos por huellas

[C58](VENTANAS_HUELLA.md#ventanas-para-el-mínimo) reduce la búsqueda a intervalos para el mínimo de un prefijo anterior. [B49](VENTANAS_HUELLA.md#dos-paridades-para-la-quinta-base) separa las dos paridades en la quinta base y certifica las garantías superiores. [A48](VENTANAS_HUELLA.md#dos-controles-de-las-fronteras) excluye un bit menos en cada una de las seis bases con dos cálculos independientes.

## C59, B50 y A49 · Una segunda ventana

[C59](RETORNO_VENTANAS.md#la-ventana-del-origen) acota el extremo anterior con el peso del prefijo que llega al mínimo. [B50](RETORNO_VENTANAS.md#dos-límites-de-tamaño) da apoyo desde valores pequeños del objetivo y mínimos pequeños del visitante. [A49](RETORNO_VENTANAS.md#coste-por-índice) obtiene un algoritmo polinómico para una consulta al plazo adaptativo.

## C60, B51 y A50 · El siguiente levantamiento

[C60](PLAZOS_RETORNO.md#el-mismo-final-impar) resuelve las dos alternativas de una misma parte impar. [B51](PLAZOS_RETORNO.md#cuatro-plazos-mínimos) certifica cuatro encuentros y reduce la minimalidad a hipótesis finitas. [A50](PLAZOS_RETORNO.md#contraste-externo) verifica las ausencias y deja 129 como exponente mínimo de B.

## C61, B52 y A51 · Llegar a un punto prescrito

[C61](ORIGENES_RESIDUOS.md#una-familia-para-los-plazos-cortos) invierte T sobre familias afines. [B52](ORIGENES_RESIDUOS.md#dos-órbitas-de-referencia) traslada exclusiones por el número de pasos impares. [A51](ORIGENES_RESIDUOS.md#los-seis-residuos) fija el coste según el residuo y el plazo. El mejor factor universal es 8 y requiere nueve pasos.

## C62, B53 y A52 · El efecto de las bajadas

[C62](ORIGENES_HUELLA.md#el-88-para-cualquier-plazo) conserva el límite 8 en el 88. [B53](ORIGENES_HUELLA.md#la-familia-de-3280) comprueba todas las bajadas anteriores a una familia de objetivos. [A52](ORIGENES_HUELLA.md#contraste-y-reproducción) mide los dos criterios con el mismo coste. El plazo óptimo por huellas es siete.

## C63, B54 y A53 · La familia de coste ocho

[C63](FAMILIA_OCHO.md#desplazar-una-cadena-de-bajadas) conserva el permiso de V. [B54](FAMILIA_OCHO.md#proyección-del-origen) proyecta los dos tramos de una visita. [A53](FAMILIA_OCHO.md#exponentes-mínimos-hasta-31) determina los exponentes mínimos de las 32 primeras fechas por dos recorridos.

## C64, B55 y A54 · Las novedades

[C64](TERMINALES_HUELLA.md#qué-se-conserva) sustituye la intersección de huellas por una comparación de terminales. [B55](TERMINALES_HUELLA.md#densidad-sin-premisa-externa) obtiene una criba necesaria y la densidad 3/28 para entradas uniformes. [A54](TERMINALES_HUELLA.md#hasta-dónde-vale-la-recíproca) separa el alcance finito de la afirmación condicional.

## C65, B56 y A55 · Dos ampliaciones

[C65](FECHAS_TERMINALES.md#cómo-se-calculó) conserva la primera fecha de cada terminal. [B56](FECHAS_TERMINALES.md#dos-relojes) mide el efecto de ampliar uno de los dos plazos. [A55](FECHAS_TERMINALES.md#partición-a-cinco-pasos) detecta los índices que requieren ampliar ambos.

## C66, B57 y A56 · Intermediarios de índice mayor

[C66](RED_HUELLAS.md#qué-se-permite) admite enlaces demostrados entre lados. [B57](RED_HUELLAS.md#dónde-se-usa-la-inducción) identifica el límite que recupera la regla directa. [A56](RED_HUELLAS.md#el-efecto-de-quitar-el-límite-de-índices) permite índices arbitrarios y obtiene exactamente la relación de reunión.

## C67, B58 y A57 · Longitud de los caminos

[C67](DISTANCIAS_HUELLA.md#una-vez-por-índice) compara aumentar el índice y el plazo. [B58](DISTANCIAS_HUELLA.md#una-vez-por-lado-sin-descenso-directo) mide distancias y componentes aisladas. [A57](DISTANCIAS_HUELLA.md#el-caso-de-cinco-enlaces-en-h20) certifica en Lean una ruta con cuatro intermediarios mayores.

## C68, B59 y A58 · Ventana alta

[C68](VENTANA_RED.md#una-condición-para-los-supervivientes) detecta la primera salida de la componente. [B59](VENTANA_RED.md#prueba) exige H−8 valores altos consecutivos. [A58](VENTANA_RED.md#cuánto-descartan-las-condiciones) comprueba la implicación y mide el fallo de la recíproca.

## C69, B60 y A59 · Una flecha por terminal

[C69](GRAFO_TERMINALES.md#las-bifurcaciones) localiza la bifurcación. [B60](GRAFO_TERMINALES.md#la-regla) conserva la conexión con una flecha. [A59](GRAFO_TERMINALES.md#unicidad-del-sumidero) prueba que hay a lo sumo un sumidero por componente.

## C70, B61 y A60 · Primera salida

[C70](SALIDA_TERMINAL.md#lo-que-vale-sin-hipótesis-de-llegada) identifica una fuente común. [B61](SALIDA_TERMINAL.md#pasos-pares) usa los pasos pares hasta 1. [A60](SALIDA_TERMINAL.md#prueba-de-la-recíproca-condicionada) reconoce la salida bajo esa hipótesis.

## C71, B62 y A61 · Controles de la salida

[C71](CONTROL_SUMIDEROS.md#la-red-completa) contrasta las componentes. [B62](CONTROL_SUMIDEROS.md#qué-explica-los-falsos-positivos) compara las fechas. [A61](CONTROL_SUMIDEROS.md#qué-explica-los-falsos-positivos) separa el sumidero 1.

## C72, B63 y A62 · Aislamiento

[C72](AISLAMIENTO_RED.md#lado-izquierdo) acota los aislados izquierdos. [B63](AISLAMIENTO_RED.md#un-índice-distinguido-por-terminal) obtiene una biyección. [A62](AISLAMIENTO_RED.md#lado-derecho-y-componentes-sin-descenso) restringe el lado derecho.

## C73, B64 y A63 · Obligaciones impares

[C73](INDUCCION_IMPARES.md#códigos-elegidos) elige un origen por terminal. [B64](INDUCCION_IMPARES.md#por-qué-el-coste-adicional-viene-del-lado-derecho) localiza el coste de exigir un destino elegido. [A63](INDUCCION_IMPARES.md#comparación-por-lado) cruza ambos criterios.

## C74, B65 y A64 · Fecha de la bifurcación propia

[C74](RELOJ_FUENTE.md#reloj-restante) construye el reloj. [B65](RELOJ_FUENTE.md#la-fecha-exacta) da la primera fecha permitida. [A64](RELOJ_FUENTE.md#todas-las-etiquetas-hasta-esa-fecha) determina la unión de hojas.

## C75, B66 y A65 · Plazo de seis quintos

[C75](PLAZO_FUENTE.md#el-máximo-propio) maximiza la fecha. [B66](PLAZO_FUENTE.md#consecuencia-para-los-sumideros) sitúa los sumideros exteriores. [A65](PLAZO_FUENTE.md#activación-global-al-plazo-de-seis-quintos) decide todas las alturas.

## C76, B67 y A66 · Primer regreso

[C76](BIYECCION_RETORNO.md#las-tres-ramas) enumera los destinos. [B67](BIYECCION_RETORNO.md#regreso-a-un-lado-derecho) identifica el antecedente de y. [A66](BIYECCION_RETORNO.md#la-clase-derecha-tres-módulo-ocho) separa los saltos por tamaño.

## C77, B68 y A67 · Apoyos omitidos

[C77](APOYO_OMITIDO.md#cota-desde-la-fecha-cero) acota el índice de los apoyos. [B68](APOYO_OMITIDO.md#la-restricción-ternaria) acota la valoración de 4m+1. [A67](APOYO_OMITIDO.md#conteo-por-código) contrasta las dos cotas.

## C78, B69 y A68 · Etiquetas al regresar

[C78](ETIQUETAS_REGRESO.md#antes-y-después-del-regreso) trata las dos presentaciones. [B69](ETIQUETAS_REGRESO.md#fórmula-al-plazo-de-seis-quintos) permite reiniciar en el destino. [A68](ETIQUETAS_REGRESO.md#el-margen-y-su-límite) separa h=12 de h=13.

## C79, B70 y A69 · Regreso desde todos los índices

[C79](REGRESO_TOTAL.md#construcción-directa) obtiene el regreso. [B70](REGRESO_TOTAL.md#lista-inversa-exacta) invierte los parámetros. [A69](REGRESO_TOTAL.md#retorno-sin-restricción-de-índice) cuenta todos los antecedentes.

## C80, B71 y A70 · Los dos primeros y el tiempo máximo

[C80](ORDEN_REGRESO.md#una-etiqueta-común-en-fecha-cero) localiza una hoja común. [B71](ORDEN_REGRESO.md#los-dos-menores) da las dos biyecciones. [A70](ORDEN_REGRESO.md#máximo-de-las-fechas-de-regreso) calcula el reloj máximo.

## C81, B72 y A71 · Plazos exteriores

[C81](PLAZOS_EXTERIORES.md#un-solo-antecedente-izquierdo-posible) restringe el antecedente admitido. [B72](PLAZOS_EXTERIORES.md#cambios-al-ampliar-el-plazo) compara los mismos códigos. [A71](PLAZOS_EXTERIORES.md#apoyos-mínimos-y-etiquetas) controla los dos menores y los exponentes altos.

## C82, B73 y A72 · Antecedentes derechos

[C82](ANTECEDENTES_Y.md#seis-ecuaciones) invierte el regreso. [B73](ANTECEDENTES_Y.md#la-única-pareja) clasifica la única pareja. [A72](ANTECEDENTES_Y.md#aplicación-a-un-apoyo-perdido) la excluye de los apoyos perdidos.

## C83, B74 y A73 · Dos poblaciones

[C83](SEIS_CLASES_Y.md#un-voto-por-origen) separa el factor de cuatro. [B74](SEIS_CLASES_Y.md) da los 33 residuos. [A73](SEIS_CLASES_Y.md#un-voto-por-destino) calcula las densidades por destino.

## C84, B75 y A74 · Regresos entre apoyos

[C84](INTERNOS_Y.md#caminos-y-ciclos) acota los grados. [B75](INTERNOS_Y.md#las-dos-filas-interiores) fija la fecha. [A74](INTERNOS_Y.md#las-doce-progresiones) obtiene las progresiones.

## C85, B76 y A75 · Longitud de las cadenas

[C85](CADENAS_Y.md#composición-sin-selección) compone las progresiones. [B76](CADENAS_Y.md#corte-por-el-mismo-mínimo) recorta los pares. [A75](CADENAS_Y.md#por-qué-no-basta-el-tamaño) construye cadenas de cualquier longitud antes de imponer el mínimo real.

## C86, B77 y A76 · Conteo de enlaces

[C86](CONTROL_DERECHAS.md#población-y-plazos) compara dos motores. [B77](CONTROL_DERECHAS.md) mide las subidas de índice. [A76](CONTROL_DERECHAS.md#caminos-observados) recorre los caminos y comprueba la cobertura.

## C87, B78 y A77 · Giros sin techo

[C87](GIRO_Y.md#caracterización-sin-techo) quita la cota de E. [B78](GIRO_Y.md#una-sola-hoja) identifica la fuente. [A77](GIRO_Y.md#etiquetas-después-de-regresar) reinicia en el destino.

## C88, B79 y A78 · Relevo por la izquierda

[C88](RELEVO_Y.md#adelanto-exacto) calcula uno o tres pasos de ventaja. [B79](RELEVO_Y.md#contacto-antes-del-regreso) localiza la fecha de contacto. [A78](RELEVO_Y.md#inclusión-para-todo-plazo) cubre todo H.

## C89, B80 y A79 · Red comprimida

[C89](RED_GIRO_Y.md#red-comprimida) conserva la conectividad. [B80](RED_GIRO_Y.md#cuándo-se-puede-omitir-el-enlace) caracteriza el recorte. [A79](RED_GIRO_Y.md#una-visita-que-permite-el-recorte) usa una visita desde otro lado.

## C90, B81 y A80 · Dos regresos

[C90](PLAZO_PAR_Y.md#primer-par-de-cada-tipo) minimiza las ternas. [B81](PLAZO_PAR_Y.md#seis-quintos-y-su-frontera) fija la frontera aritmética. [A80](PLAZO_PAR_Y.md#aplicación-a-los-pendientes) permite recortar intermedios alternos.

## C91, B82 y A81 · Decisión local

[C91](CORTE_LOCAL_Y.md#por-qué-no-sirve-un-rodeo) restringe la constancia a un lado. [B82](CORTE_LOCAL_Y.md#enunciado-local) reduce la prueba a dos etiquetas. [A81](CORTE_LOCAL_Y.md#relación-con-la-llegada-a-uno) excluye ciclos si la marca llega a uno.

## C92, B83 y A82 · Ensayos de borrado

[C92](CONTROL_GIRO_Y.md#dos-operaciones-diferentes) compara los dos grafos. [B83](CONTROL_GIRO_Y.md#dos-etiquetas-frente-a-un-recorrido) prueba los cortes. [A82](CONTROL_GIRO_Y.md#ejemplos-de-cuatro-lados) explica la discrepancia observada.

## C93, B84 y A83 · Prefijos de una fibra

[La escala](ESCALA_TOTAL.md) separa las divisiones iniciales, el reinicio en el primer regreso y la comparación entre plazos.

## C94, B85 y A84 · Seis quintos

[Los umbrales](PLAZO_TOTAL.md) distinguen el reloj, los residuos excepcionales y el regreso de elegidos y admitidos.

## C95, B86 y A85 · Destinos exteriores

[La red interior](RED_INTERIOR.md) usa máximos por fibra, enlaces directos y una inducción sobre la fecha testigo.

## C96, B87 y A86 · Cambio de altura

[Las salidas](SALIDA_INTERIOR.md) permiten separar la repetición interior, trasladar la llegada y descender cuando se encuentra un elegido menor.

## C97, B88 y A87 · Recorte simultáneo

[Las rutas](RECORTE_TOTAL_Y.md) dan el criterio bajo separación, dos visitas suficientes y un desvío certificado.

## C98, B89 y A88 · Controles de la red

[El control](CONTROL_FIBRA_TOTAL.md) coteja los prefijos, mide las salidas y resuelve los dos conflictos de recorte.

## C99, B90 y A89 · Un mínimo fijo

[La masa](MASA_PERSISTENTE.md) que requiere una componente persistente se cuenta por índices distintos en una franja. Una cota superior suficientemente pequeña para mínimos antiguos bastaría.

## C100, B91 y A90 · Dos tramos que se encuentran

[El encuentro](ENCUENTRO_MARCAS.md) de prefijos orientados caracteriza el descenso sin excluir ciclos. Una cadena terminada permite además medir la primera conexión con uno.

## C101, B92 y A91 · Visitas positivas

[El módulo 27](VISITA_VEINTISIETE.md) permite separar el lazo en 26 y acotar la contracción en los tramos que lo evitan. Para los propios elegidos ya se conocía la fórmula más precisa.

## C102, B93 y A92 · Ensayos sobre el mismo mínimo

[El seguimiento](CONTROL_PERSISTENCIA.md) separa las conexiones con uno de las fusiones entre mínimos positivos. Se contrastan ambas ampliaciones parciales y la conjunta.

## C103, B94 y A93 · Primer cierre conjunto

[La altura 40](CONTROL_ALTURAS.md) es exacta para la población de altura 21. El problema general es encontrar la primera intersección con un elegido menor sin esperar a conocer la cadena completa.

## C104, B95 y A94 · Última mitad

[Cada mitad nueva](MITAD_NUEVA.md) hereda el exponente para la misma componente. Se mantiene la necesidad de acotar por arriba cuánto acumula cada mínimo persistente.

## C105, B96 y A95 · Progresiones

[El ajuste de la ventana](PROGRESIONES_CONOS.md) permite prescribir la clase de los visitantes de cada rama. Falta precisar la dependencia cuantitativa del módulo.

## C106, B97 y A96 · Último cuarto

[Entradas nuevas](ENTRADA_NUEVA.md) de elegidos derechos apuntan a la componente anterior mediante terminales de grado uno. La prueba de grado requiere plazo cero.

## C107, B98 y A97 · Coste mínimo

[Dos prefijos dirigidos](COSTE_ENCUENTRO.md) bastan incluso con precio cero para las flechas antiguas. Con salida bloqueada sigue siendo posible un descenso por entrada.

## C108, B99 y A98 · Distancias

[La medición](CONTROL_TRANSICION.md) separa el descenso a un elegido menor de la bajada de franja. Falta explicar las fusiones entre mínimos positivos.

## C109, B100 y A99 · Orden de las huellas

[Las huellas](ORDEN_HUELLAS.md) de una componente son comparables. Un representante máximo por componente conserva todos los contactos de una ampliación finita de fechas.

## C110, B101 y A100 · Etapas sin saltos

[La secuencia](RITMO_HUELLAS.md) es común. En d fechas hay a lo sumo ⌊(d+4)/3⌋ etapas nuevas entre todos los lados de una componente.

## C111, B102 y A101 · Traslado de rutas

[Las bajadas](TRASLADO_BAJADAS.md) se trasladan al final con coste acotado por ruta. Se compara con la suficiencia recursiva de Ansari.

## C112, B103 y A102 · Sin plazo

[El mismo lado](PROLONGACION_TOTAL.md) acaba alcanzando su marca de salida. Queda abierta la sucesión de relevos indefinidos.

## C113, B104 y A103 · Mínimo de lados

[Los dos recuentos](CONTROL_PROLONGACIONES.md) coinciden. Para bajar de franja hay un único caso de tres lados a cinco fechas más.

## C114, B105 y A104 · Un tercero necesario

[En h=21](TERCERO_EXTERIOR.md) una componente sin elegido aporta la única vía de descenso dentro de tres fechas adicionales.

## C115, B106 y A105 · Pares relativos

[Comparar prefijos](PARES_RELATIVOS.md) da una ventaja positiva por salto sin exigir llegada.

## C116, B107 y A106 · Elecciones libres

[Cada traza](ALTERNATIVA_TERMINAL.md) distingue llegada, repetición sin llegada y fuga.

## C117, B108 y A107 · Cierre

[La fuga uniforme](RANGO_RELATIVO.md) excluye la absorción de todas las hojas futuras en una red finita.

## C118, B109 y A108 · Encuentro de la componente

[Si hay salida](SINCRONIA_HUELLAS.md), todos los lados de la componente pasan por el mismo 27n+20.

## C119, B110 y A109 · Pareja fija

[Dos lados](DOS_REPRESENTANTES.md) cubren la unión de huellas simultáneamente para todos los plazos comunes.

## C120, B111 y A110 · Necesidad de relevo

[En catorce componentes](CONTROL_SINCRONIA.md) hacen falta ambos lados. Tres pertenecen a la población de mínimos elegidos en la franja nueva.

## C121, B112 y A111 · Detectar ciclos por el regreso a una fuente

[Una órbita positiva repite y evita uno para algún origen si y sólo si hay una fuente n cuyo terminal es accesible desde 18n+13.](RETORNO_FUENTE.md)

## C122, B113 y A112 · Los terminales son visitas a veinte módulo veintisiete

[Un terminal de fuente n es accesible exactamente cuando hay una visita a 27n+20 desde la segunda fecha.](DICCIONARIO_FUENTE.md)

## C123, B114 y A113 · Una bajada para la primera visita

[La primera visita a 20 módulo 27 contando desde la fecha dos tiene su terminal en la fecha cero.](PRIORIDAD_R.md)

## C124, B115 y A114 · El último contacto con la componente antigua

[Una hoja antigua reaparece después de K menos dos exactamente si el valor visitado en K es periódico.](ULTIMA_HOJA.md)

## C125, B116 y A115 · Huecos y ciclos en la lista de visitas

[Si una huella o componente contiene la etiqueta de una visita posterior y falta la de una visita anterior, hay una fuente accesible con punto común periódico.](INTERVALO_VISITAS.md)

## C126, B117 y A116 · El extremo de todas las hojas acumuladas

[Si la órbita no acaba en un ciclo no trivial, sus hojas hasta H son exactamente los terminales entre la primera elección del origen y la última del valor en H, por accesibilidad.](SELECTOR_FINAL.md)

## C127, B118 y A117 · Cuántas visitas anticipa el valor final

[Si la hoja uno no aparece hasta H, existe una visita a 20 módulo 27 desde H más cuatro cuya etiqueta ya está en la huella.](LECTURA_CORTE.md)

## C128, B119 y A118 · Dos extremos frente a todas las ramas

[Los 419655 lados consultados tienen su última hoja antigua dos pasos antes de la visita al valor del sumidero.](CONTROL_EXTREMOS.md)

## C129, B120 y A119 · La anticipación y el descenso a cinco fechas

[Entre aislados, con una visita anticipada descienden 27938 de 80328 y con varias 3974 de 27153.](ESTRATOS_VISITAS.md)

## C130, B121 y A120 · El límite de las previas y su monotonía

[El coste λ se calcula por recursión decreciente con coste uno para P, dos para D y uno para V en ese orden de prioridad.](PLAZO_HOJAS.md)

## C131, B122 y A121 · Una sola ventana para todas las bajadas

[Cada aparición de una previa en b equivale a la de la misma previa de fuente, una fecha después en 2b+1, cuando cabe V.](VENTANA_EXACTA.md)

## C132, B123 y A122 · La fecha final de un prefijo finito

[La huella hasta H contiene la hoja de fuente n si y sólo si T visita 27n+20 entre 2 y D+2.](PREFIJO_EXACTO.md)

## C133, B124 y A123 · Intersección de dos prefijos por visitas ordinarias

[El conjunto de hojas se reconstruye con las visitas a 20 módulo 27 entre 2 y D+2 y el indicador de uno.](RECONSTRUCCION_HOJAS.md)

## C134, B125 y A124 · Longitud lineal en los bits del origen y el plazo

[Para cada a positivo existe n con λ(a)≤2n y, si n>0, 3·4ⁿ≤4·3ⁿ·(a−1).](LONGITUD_VENTANA.md)

## C135, B126 y A125 · Cuántas hojas puede exigir una sola fecha

[Para cada j hay un lado izquierdo elegido de valor a lo sumo 216·32ʲ con al menos j+1 hojas en fecha cero.](MARCAS_ANIDADAS.md)

## C136, B127 y A126 · Particiones reconstruidas sólo por fechas

[Se reconstruyeron las 18 particiones por visitas con coincidencia por código en 33 488 896 lados contados con repetición.](CONTROL_VENTANA.md)

## C137, B128 y A127 · Llegar a la componente del uno por otra etiqueta

[En 39 986 de 40 445 entradas a la base basta prolongar un lado propio hasta una etiqueta de la base antigua. Sólo 56 mínimos añaden el propio uno por algún lado propio.](ENTRADAS_BASE.md)

## C138, B129 y A128 · La única visita intermedia de la salida

[Dos fechas distintas con valor 20 módulo 27 distan al menos tres pasos.](VISITAS_SALIDA.md)

## C139, B130 y A129 · Cuatro visitas impiden salir en seis fechas

[La antepenúltima visita hasta K ocurre a más tardar en m cuando hay al menos tres visitas.](DEMORA_VISITAS.md)

## C140, B131 y A130 · Cuándo la ampliación debe venir de fuera

[Todo lado de la componente con sumidero de fuente n tiene primera visita a 27n+20.](ENTRADA_FORZADA.md)

## C141, B132 y A131 · Límites inferiores en todas las ramas de un mínimo

[Cada hoja en el plazo de v tiene índice distinguido l con v≤2l.](PISO_MINIMO.md)

## C142, B133 y A132 · Separaciones sucesivas en las ramas de un mínimo

[Una mitad par o una doble preferida conserva todas las hojas salvo a lo sumo una.](RAMAS_MINIMO.md)

## C143, B134 y A133 · Dos hojas a la izquierda y tres a la derecha

[Si un valor que respeta v tiene al menos tres hojas, llega sin perder hojas a una separación de altura al menos 12v+1.](HOJAS_MINIMO.md)

## C144, B135 y A134 · La barrera en todos los lados de la componente

[En 94 623 lados de 419 655 quedan cuatro visitas o más y ninguno añade hoja exterior en seis fechas.](CONTROL_BARRERA.md)

## C145, B136 y A135 · Cuándo el contacto anticipa el propio origen

[El único descenso con bloqueo colectivo es de 8134871 a 4453515 en h=21 y queda en la franja.](CONTROL_ENTRADA.md)

## C146, B137 y A136 · Qué cuenta cada resultado de la literatura

[Para los mínimos nuevos, la concentración de Weaver y Wren permite ahorrar 1/240 en el exponente.](CONTRASTE_FASE_TRES.md)

## C147, B138 y A137 · Masa de cada mínimo fijo en la mitad nueva

[Con Leen y Mazur basta que la masa máxima fuera de la base sea sublineal en una subsucesión.](MASA_LIMITE.md)

## C148, B139 y A138 · Cuánto pesan los mínimos anteriores

[De 33 780 izquierdos de la mitad nueva fuera de la base, 27 570 tienen mínimo anterior.](CONTROL_LITERATURA.md)

## Correspondencia de las tandas del 17 de diciembre

Las dos series partían de C98, B89 y A88. El [balance del 16](RECORRIDO.md#balance-del-16-de-diciembre) mantiene sus identificadores. Para consultar las fichas del [17 de diciembre](RECORRIDO.md#balance-del-17-de-diciembre) a partir de la versión `56ab550`, se suma 50 al número de cada identificador y se conserva la letra. Las claves de las afirmaciones se mantienen.

| Serie | En `56ab550` | En el registro conjunto |
|---|---|---|
| C | C99–C180 | C149–C230 |
| B | B90–B171 | B140–B221 |
| A | A89–A170 | A139–A220 |

El desplazamiento se conserva en [C231, B222 y A221](PRECIO_MITAD.md), [C232, B223 y A222](GIROS_MITAD.md) y [C233, B224 y A223](MARGEN_GIRO.md). Las tres notas ya están en el registro.

## C149, B140 y A139 · Reiniciar en las visitas

El [cambio de altura](CAMBIO_ALTURA.md) absorbe dos pasos de plazo al reiniciar en todas las primeras salidas y exige un primer destino nuevo para mejorar esa red. La visita en ocho pasos da un enlace a un elegido menor en una progresión infinita.

## C150, B141 y A140 · Alcance de la altura siguiente

El [control de dos alturas](CONTROL_CAMBIO_ALTURA.md) sigue los mismos mínimos con cada regla. De 10125 descensos a plazo fijo, 1052 requieren varios lados nuevos.

## C151, B142 y A141 · Dos recorridos

El [encuentro dirigido](ORIENTACION_ALTURA.md) caracteriza la conexión incluso en presencia de ciclos. Con prioridad R se suman sin sobreprecio los costes hasta el punto común.

## C152, B143 y A142 · Una lista de terminales

El [reloj de las hojas](LISTA_TERMINALES.md) da la lista de un prefijo sin enumerar las ramas. A la última hora se incluye la hoja, pero se deja de activar flechas.

## C153, B144 y A143 · El peso de una vuelta

La [comparación de las horas](PERIODO_TERMINAL.md) traslada los periodos de T, determina la primera llegada a 1 y exige una cantidad mínima de prefijos para cubrir un ciclo de flechas.

## C154, B145 y A144 · Primer código menor

[Prolongando sólo el origen](PRIMER_CODIGO.md) los 11507 pendientes tienen descenso a más tardar en 292. Para 838855 ese plazo es necesario y suficiente bajo el criterio de la hoja distinguida.

## C155, B146 y A145 · Prescribir la primera fecha

[Los bloques de tres](FECHA_ELEGIDA.md) permiten escoger cualquier primera fecha y realizarla en infinitos elegidos derechos. Con multiplicador uno se excluye el plazo h+3 en alturas 39+54m.

## C156, B147 y A146 · Un margen creciente

[La cola impar](DEMORA_LOGARITMICA.md) prolonga la exclusión a h+⌊log₂ h⌋−1 en alturas arbitrariamente grandes. Queda por saber si la red completa permite evitar este retraso.

## C157, B148 y A147 · Dos primeras fechas distintas

[Con límite p+1](ATAJO_DERECHO.md), la primera fecha de descenso en la red puede ser 1 mientras el criterio propio necesita cualquier fecha positiva prescrita. La separación persiste para alturas ilimitadas con un retraso creciente sobre h.

## C158, B149 y A148 · Una fuente entrante

El [origen distinguido de la fuente 3p](FUENTE_ENTRANTE.md) da descenso en 502 de las 6561 clases ternarias del índice p. Se comprueban los dos lados y el plazo h desde la altura seis.

## C159, B150 y A149 · Los dos primeros pasos

[Diez ecuaciones](RED_DOS_FECHAS.md) permiten clasificar el descenso a plazo dos cuando todas las hojas de yₚ son al menos 54p+13. Para 1≤E≤3 y N≥E se prescribe primera fecha de red E y primera fecha propia N.

## C160, B151 y A150 · Cota uniforme del visitante

Al [cambiar de visitante](TOPE_ENTRANTE.md) cuando 3¹⁹ divide a 4p+1, en las 502 clases bastan 27 pasos para el contacto en la red y 30 para la visita ordinaria a yₚ.

## C161, B152 y A151 · Flechas de coste uno

[Cada flecha de coste uno](FLECHAS_UNITARIAS.md) crece y tiene inversa única en su imagen. Se realizan todas las longitudes finitas exactas. Desde un origen fijo la continuidad infinita equivale a la separación de pares que fuerza divergencia.

## C162, B153 y A152 · Conteo a ambos lados

La [ley de longitudes](LEY_UNITARIA.md) se obtiene al levantar hacia delante una condición ternaria y hacia atrás otra binaria. Entre terminales por tamaño, la densidad condicional de al menos b flechas anteriores y j posteriores de coste uno es 6^(−b)·4^(−j).

## C163, B154 y A153 · Antecesores

El [umbral de unicidad](UMBRAL_ENTRANTE.md) es tres. Al admitir coste cuatro ya se juntan dos fuentes en 39. Con seis se cubren todos los terminales mayores que 1.

## C164, B155 y A154 · Coste mínimo

El [mínimo de entrada](PRECIO_ENTRANTE.md) depende del residuo módulo 243. Las clases 61 y 142 necesitan seis unidades. El primer ejemplo es 871.

## C165, B156 y A155 · Techo de valores

Bajo un [techo M](TECHO_TERMINAL.md) las fuentes cerradas dan mínimos distintos sin descenso bajo M. En cada componente de ese tipo se visita necesariamente 27n+20.

## C166, B157 y A156 · Excursiones finitas

Para todo X≥192·2^258048, [más de X^(16/25) orígenes hasta X](EXCURSION_FINITA.md) tienen caída por T y deben superar X^(28/25) antes de bajar. Se permite también buscar un menor por las cuatro bajadas y sus inversas.

## C167, B158 y A157 · Tiempo de visita

La [suma de máximos por componente](TIEMPO_TECHO.md) no supera 3M+2. Para los mismos exponentes de cantidad y altura se garantiza la primera caída antes de X^(12/25) pasos de T.

## C168, B159 y A158 · Componentes y ciclos

El [exceso de componentes](CICLO_TECHO.md) sobre la de 1 y las de las fuentes cerradas es no decreciente. Su supremo cuenta las órbitas periódicas ajenas al 1.

## C169, B160 y A159 · Cierre bajo el techo anterior

La [conexión de sₙ con 18n+13 bajo 24n+16](CIERRE_TECHO.md) determina si aumenta el exceso. Cada cierre obliga a un retorno de 27n+20.

## C170, B161 y A160 · Máximo del ciclo

En cada ciclo ajeno al 1, el [máximo en 20 módulo 27](MAXIMO_CICLO.md) determina el índice de cierre.

## C171, B162 y A161 · Detector por la órbita

La [primera marca exterior](DETECTOR_TECHO.md) desde la fecha 2 identifica la fuente cerrada. Las marcas dan el menor techo de conexión con 1 para los orígenes que llegan a 1.

## C172, B163 y A162 · Pico ordinario

El [pico ordinario más uno](PICO_ORDINARIO.md) está acotado por 9/2 veces el techo mínimo más uno. Hay igualdad para orígenes arbitrariamente grandes.

## C173, B164 y A163 · Longitud sin repeticiones

Un [tramo de valores distintos bajo X](LONGITUD_ACOTADA.md) tiene longitud O(X^α) con α≈0,954434003. Se ponderan los bloques por separado en cada desplazamiento.

## C174, B165 y A164 · Dos prefijos finitos

La [conexión bajo M](RED_FINITA.md) se decide con O(M^α) pasos ordinarios por origen. Se comparan las primeras marcas o los ciclos alcanzados.

## C175, B166 y A165 · Longitud binomial

El [producto de las correcciones aditivas](LONGITUD_BINOMIAL.md) y el número de impares por ventana dan una cota de longitud con exponente β=H₂(log₃ 2) y divisor √log X.

## C176, B167 y A166 · Barrera por prefijos

El [árbol de paridades por longitud binaria](LONGITUD_PREFIJOS.md) permite ganar otro factor log X. La cota finita está en Lean y la estimación asintótica se da por escrito.

## C177, B168 y A167 · Suma de períodos

El recuento de [todos los puntos periódicos](SUMA_PERIODOS.md) limita el exceso de componentes. Se obtiene C(M)=M/24+O(M^β/(log M)^(5/2)).

## C178, B169 y A168 · Demora diádica

Las [barreras inferiores](DEMORA_DIADICA.md) y una familia de terminales aislados dan el orden exacto de los pendientes tras h=⌊log₂ M⌋ fechas.

## C179, B170 y A169 · Dos fechas para la caída

Los [intercambios del sufijo](CAIDA_DIADICA.md) imponen una caída en h+1 o h+2 y permiten conservar un pico alto en una cantidad del mismo orden que todos los pendientes.

## C180, B171 y A170 · Picos de potencia

El [corte en dos bloques](PICO_POTENCIA.md) determina el orden de los picos ordinarios de potencia antes de una caída en h+1 o h+2.

## C181, B172 y A171 · Demora y tamaño de los mínimos

[Las primeras marcas distintas](ESPERA_MARCAS.md) permiten acotar la espera por tramos disjuntos. Los mínimos pequeños se cuentan mediante el máximo del multiplicador de los prefijos.

## C182, B173 y A172 · Excursiones por marcas

La [selección de ascensos](EXCURSION_MARCAS.md) da más de X^(17/20) mínimos con caída antes de X^(43/200) pasos y coste mayor que X^(28/25) para todo camino a un menor, desde X=2^131072. Prueba escrita y formalización parcial.

## C183, B174 y A173 · Mínimos bajo un techo creciente

La [ley de escala](MINIMOS_ESCALA.md) da N(X,M)∼cκX²/M para K=M/X→∞ con K X^β/(log X)^(3/2)=o(X). El filtro de primera marca enlaza la red con la ley de ganancia ternaria de Vicuñas.

## C184, B175 y A174 · Factor de primera marca

La [factorización de κ](FACTOR_MARCAS.md) separa dos probabilidades de regreso. Las tablas racionales dan 0,048361940404752≤κ≤0,048361940404760.

## C185, B176 y A175 · Dos tiempos hasta la caída

En ese régimen, al elegir uniformemente un mínimo mayor que 1 hasta X, los [tiempos de visita y bajada](RELOJ_MINIMOS.md) convergen conjuntamente a normales independientes tras centrarlos y normalizarlos.

## C186, B177 y A176 · Primera y última longitud de cruce

El [intervalo entre los cruces](RELOJ_CRUCE.md) tiene anchura o en probabilidad de √ln D bajo Haar condicionada a G>D. Se verifica en Lean la recurrencia para contar residuos con algún cruce en un intervalo.

## C187, B178 y A177 · Ventana de primera marca

La [ventana normal](VENTANA_MARCAS.md) cuenta índices distintos visibles hasta una fecha n≤⌊log₂ X⌋. Al exponente crítico η=(3/4)log₂ 3−1, la constante se reduce a la mitad.

## C188, B179 y A178 · Por encima de la ventana

La [cuenta de marcas altas](ALTURA_MARCAS.md) tiene orden X^H₂(u)/√log X para u=(1+λ)log₃ 2 entre 3/4 y 1. A partir de u=1 desaparecen en el plazo.

## C189, B180 y A179 · Llegada y regreso

La [ley del plazo conjunto](REGRESO_MARCAS.md) da el perfil normal de las visitas y regresos. La garantía de caída con exponente de cantidad 1−λ alcanza λ₀≈0,08254326, con la mitad de la constante en el extremo.

## C190, B181 y A180 · Regresos rápidos

La [cuenta de regresos rápidos](REGRESO_RAPIDO.md) usa dos bloques de paridades y franjas de ocho fechas. El nivel bajo admite un factor logarítmico que se conserva en las estimaciones.

## C191, B182 y A181 · Dos exponentes de caída

Para X suficientemente grande, [más de X^0,85394455 mínimos](CAIDA_MARCAS.md) bajan antes de X^0,21000564 pasos y exigen superar X^1,12 para llegar a un menor. La transferencia finita está en Lean.

## C192, B183 y A182 · Inicio explícito con un corte

La [prueba de márgenes](MARGENES_CAIDA.md) da cantidad mayor que X^0,8539 y plazo inferior a X^0,2101 desde X≥2^8388608. Se fija la fecha de ascenso en ⌊39h/100⌋.

## C193, B184 y A183 · Palabras con dos barreras

La [fórmula de balotaje](DOBLE_BALOTA.md) cuenta cada lado y conserva un octavo de las palabras al exigir las dos condiciones cuando 32n≤39w+7. El producto de bloques y su realización están en Lean.

## C194, B185 y A184 · Del centro libre a la caída

El [ensamblaje finito](CAIDA_DOBLE.md) va desde los pesos y presupuestos de descarte hasta las caídas. Se obtiene la garantía con exponentes 0,8539 y 0,2101 desde X≥2^4194304. Los márgenes se verifican en Lean y las estimaciones que los unen se prueban por escrito.

## C195, B186 y A185 · Producto entero

La [cota por la moda](BINOMIALES_CAIDA.md) comprueba el volumen de las dos familias de palabras. Los exponentes y los redondeos se verifican íntegramente en Lean.

## C196, B187 y A186 · Pérdidas por dos causas

El [peso de las hojas](PESO_DESCARTES.md) acota la cantidad de mínimos pequeños y el tiempo de espera hasta la primera marca. Desde h=4194304 bastan dos presupuestos de 2^⌈8539h/10000⌉.

## C197, B188 y A187 · Teorema completo con inicio explícito

[TodoDoble.todo](TODO_DOBLE.md) certifica que desde X≥2^4194304 más de X^0,8539 enteros 1<m≤X bajan antes de X^0,2101 pasos y que toda ruta a un menor supera X^1,12. Se reconstruyeron 258 módulos de Lean desde cero.

## C198, B189 y A188 · Techo óptimo

Cada altura 24n+17 sin cierre es el [precio para alcanzar un menor](PRECIO_MINIMO.md) de un único terminal mayor que 1. El mayor de los dos mínimos que se unen da ese terminal. La cobertura de todos ellos equivale a Collatz.

## C199, B190 y A189 · Barrera de regreso

La [barrera de un medio en los prefijos](MARCA_ACOTADA.md) conserva un cuarto de las palabras en el rango utilizado y mantiene la trayectoria por debajo de la marca durante el regreso.

## C200, B191 y A190 · Techos distintos y picos acotados

[TodoBanda.todo](TODO_BANDA.md) conserva la cantidad y el plazo y encierra los precios óptimos en (M,16M) y los picos en (2M,72M). Los precios son todos distintos.

## C201, B192 y A191 · Emparejamiento por precio

El [emparejamiento de terminales](EMPAREJAR_FUENTE.md) conserva cada clase de encuentro. Fuera de los circuitos sólo quedan los nodos alcanzables desde el mínimo de la clase si es mayor que 1. La cobertura por circuitos equivale a Collatz.

## C202, B193 y A192 · Caminos finitos y rayos

La [cadena desde el mínimo](RAYO_FUENTE.md) termina en la fuente del cierre si hay un ciclo ajeno al 1. La divergencia equivale a un rayo desde el mínimo de la clase.

## C203, B194 y A193 · Circuitos bajo techo

La [comparación de mínimos](CADENA_TECHO.md) decide en qué activación se completa un circuito. Se siguen las 920 cadenas pendientes a n=10000 hasta que todas quedan incorporadas en 906 circuitos.

## C204, B195 y A194 · Primer exceso

La [primera fuente exterior](RECORD_FUENTE.md) de una cadena da la primera marca de T. Una caída sin circuito ni exceso comparte su marca máxima con un mínimo bajo el valor de llegada.

## C205, B196 y A195 · Dos umbrales en una fecha

El [cruce conjunto](CRUCE_ADITIVO.md) se controla por cambio de pesos sin sumar sobre las fechas. La estimación vale en cualquier progresión completa de paso impar.

## C206, B197 y A196 · Densidad relativa de los circuitos

La [unión de las órbitas y la cota de multiplicidad](DENSIDAD_CIRCUITOS.md) dejan O(X²/M+X^α/(log X)^(1/4)) terminales sin circuito activo hasta X bajo M≥X. Aquí α=(1+H₂(log₃ 2))/2.

## C207, B198 y A197 · Terminales adicionales

Cada [récord de precio activo](RECORD_GANANCIA.md) de un mínimo con marca exterior añade otro terminal de su misma cadena. Un test suficiente lee dos paridades tras un récord de ganancia.

## C208, B199 y A198 · Longitud bajo dos cortes

La [desigualdad binomial](ENSAYOS_RECORD.md) separa la cuenta de mínimos N y la de terminales sin circuito A. En el régimen de la ley de escala se tiene liminf A/N>1.

## C209, B200 y A199 · Ritmo de los récords

Los [récords activos](RITMO_RECORD.md) en la cadena del mínimo uniforme tienen ritmo 0,726329756104… por unidad de logaritmo natural. El límite vale uniformemente para techos relativos crecientes.

## C210, B201 y A200 · Una flecha entre récords

Un [bloque de nueve pasos](BLOQUE_INTERMEDIO.md) fuerza una separación. La probabilidad auxiliar de bloques disjuntos multiplica el ritmo de récords para dar un nuevo límite inferior de longitud.

## C211, B202 y A201 · Testigos por clases completas

Los [certificados afines](TESTIGO_INTERMEDIO.md) de hasta 23 bits dan una masa superior a 0,11188 de separaciones. Se revisa en sentido directo cada testigo de la búsqueda inversa.

## C212, B203 y A202 · Una visita que falta

La [ventana obligatoria](VENTANA_FLECHA.md) demuestra que la cadena activa puede incluir flechas cuyas marcas no aparecen en el recorrido ordinario antes de salir. La familia de rachas desde ocho unos fuerza omisiones y mejora la cota de longitud.

## C213, B204 y A203 · Cuándo se cruzan los dos umbrales

El [momento centrado](RELOJ_ADITIVO.md) suma todas las fechas mediante dos cambios de ley alternativos y el cuadrado de la contribución truncada.

## C214, B205 y A204 · Un peso por llegada

Las [llegadas a valores altos](PESO_LLEGADA.md) se acotan por fecha y valor. Una desigualdad cúbica incorpora la dispersión de las fechas.

## C215, B206 y A205 · Longitudes en varias componentes

La [suma de longitudes](LIMITE_CADENAS.md) tiene una cota uniforme para cualquier selección de cadenas. Se obtiene un momento de orden mayor que uno y mejora la densidad de circuitos.

## C216, B207 y A206 · Último tramo de una primera marca

El [corte inverso](CORTE_INVERSO.md) certifica el agotamiento del árbol. Se acota por una cola binomial cuántos índices pueden mantener ramas hasta el plazo.

## C217, B208 y A207 · Decisiones locales de flecha

Una [flecha local](FLECHA_LOCAL.md) se decide por caída o mediante dos árboles. La proporción pendiente al crecer el rango tiene límite superior exponencial en el plazo.

## C218, B209 y A208 · Concentración en circuitos

Retirar la [flecha más cara](CORTE_CIRCUITO.md) permite contar los nodos de circuitos distintos con techos diferentes, incluso viendo sólo su parte hasta X.

## C219, B210 y A209 · Conexiones anteriores

Una [componente recuperada](COMPONENTE_LOCAL.md) por su primera marca permite leer todas sus conexiones bajo techos menores. Se reconstruyen las flechas y el orden de cada cadena.

## C220, B211 y A210 · Histogramas límite

Las [leyes de longitud](LEY_LONGITUD.md) tienen medias computables. Una partición común por residuos e intervalos controla el error de todos los tamaños a la vez.

## C221, B212 y A211 · Circuitos largos

La [incorporación de cadenas](INCORPORAR_CADENA.md) da más de R^0,951 circuitos de tamaño al menos 0,01969 ln R para todo R suficientemente grande. Las dos leyes tienen soporte no acotado.

## C222, B213 y A212 · Numeradores en una misma clase

El [espaciado ternario](SEPARACION_TERNARIA.md) al terminar en impar da una separación de 2·3ʳ y una cota cuadrática de suma.

## C223, B214 y A213 · Parada en la clase ganadora

Una [esperanza conservada](COMPENSA_TERNARIA.md) da K²π(G>K)≥(28/135)(1+1/(3K)) para K≥1, con una versión de plazo finito.

## C224, B215 y A214 · Continuaciones de la palabra mínima

La [segunda compensación](MOMENTO_TERNARIO.md) y dos continuaciones de clases disjuntas dan c>0,3382188 usando la existencia del límite por renovación.

## C225, B216 y A215 · Continuaciones ternarias

El [promedio de las continuaciones](CONTINUACION_TERNARIA.md) de hasta dieciséis pasos se invierte con una suma alternada finita. Se obtiene c>0,3524032414.

## C226, B217 y A216 · Ganancias no dominadas

El [máximo ternario](MAXIMO_TERNARIO.md) hasta treinta pasos se calcula por diferencias en clases anidadas. El incremento de energía da c<0,5403433441.

## C227, B218 y A217 · Precio relativo

La [ley del precio dividido por el terminal](RAZON_PRECIO.md) se obtiene ponderando la de una activación. La cola del terminal es de orden 1/t y la de la activación de orden 1/t².

## C228, B219 y A218 · Primeros precios

Los [dos primeros átomos](DOS_PRECIOS.md) del precio relativo son 4/3 y 3/2. Entre terminales sus masas suman 23/48.

## C229, B220 y A219 · Tercera familia

El [tercer precio](TERCER_PRECIO.md) cumple 16H=27m+23. Las tres familias cubren en el límite 199/384 de los terminales.

## C230, B221 y A220 · Posición central

La [mediana](RANGO_PRECIO.md) se acerca a 27/16 con término 345/(112X). Una suma por congruencias cuenta los mínimos descontando los cierres.

## C231–C233, B222–B224 y A221–A223 · La banda hasta dos

Los [recorridos](PRECIO_MITAD.md) localizan las pérdidas por encima de la mitad del techo. Las [rotaciones](GIROS_MITAD.md) clasifican las masas y el [error uniforme](MARGEN_GIRO.md) controla todos los cortes.

## C234–C236, B225–B227 y A224–A226 · Vecinos y coste

[C234, B225 y A224](VECINAS_LAZO.md) reducen el encuentro universal a tres progresiones de lazos, cada una suficiente. [C235, B226 y A225](TECHO_LAZO.md) localizan la frontera de una misma clase en cada banda y cuentan precios altos. [C236, B227 y A226](DOBLE_LAZO.md) comparan la reunión inmediata con una familia de encuentros síncronos cuyo precio relativo no está acotado.

## C237, B228 y A227 · Frontera de una clase

[El árbol inverso y seis rutas](SEMILLAS_LAZO.md) fuerzan al menos del orden de Y^(3/8)/ln Y pares en la frontera de una misma clase excepcional para una sucesión de bandas.

## C238, B229 y A228 · Peso de la frontera

[Los cambios entre madre e hija](COLA_LAZOS.md) se cargan a los lazos con multiplicidad a lo sumo 108. La suma de recíprocos desde cualquier corte alto exige una sucesión de bandas con al menos cₓY^s pares para la misma clase excepcional. El árbol pequeño da s=3/4 y el margen del nivel 20 permite s=0,9100003.

## C239, B230 y A229 · El menor visitante de 9t+7

[El mínimo distinto](VISITA_SIETE.md) se alcanza en 12t+9 durante la racha y con presupuesto de impares. Aun concediendo las consultas anteriores, el contacto directo en los plazos de A229 deja al menos 2^(0,912h) pendientes por bloque grande.

## C240, B231 y A230 · Dos índices con los mismos lados

[La flecha de 18v a 64v+2](RELEVO_SIETE.md) da encuentros por ambos lados. En la familia construida por A229 el segundo índice es el primero distinto que toca la izquierda. Se pueden omitir los t múltiplos de 36 para el criterio de frontera. El contacto con el índice omitido es circular si se lo usa para resolver el par de partida. Hasta aquí se reunieron 704 fichas.

## C241, B232 y A231 · Conexiones entre cadenas

[El cruce por −17](CRUCE_SIETE.md) enlaza uₜ e yₜ con dos extremos izquierdos distintos cuyos derechos se reúnen. Con s=ν₂(9t+8)≥7 hay s−6 rutas sin repetir índices. El primer contacto fuera de la cadena se localiza para los orígenes con suficiente divisibilidad ternaria. La separación de una clase fija en el origen exige exactamente una separación por ruta. Se pueden omitir tanto los orígenes difíciles como sus relevos en la regla de 23.

## C242, B233 y A232 · Un obstáculo común al salir

[Una sola palabra](SALIDA_CRUCE.md) permite estudiar simultáneamente todas las consultas K de esas rutas. Hay ≥2^(0,912h) orígenes donde ninguna se resuelve por encuentro directo al plazo H−d−1. En K₀ tampoco alcanza el contacto corto con índices anteriores conservados. Falta comparar las dos ramas con un argumento que admita encuentros más tardíos o controle la frontera permanente. Hasta aquí se reunieron 710 fichas.

## C243, B234 y A233 · Cuatro preguntas y ocho valoraciones

[El rectángulo](RECTANGULO_SIETE.md) cruza dos encuentros por la racha impar y dos por la vuelta de −17. Cualesquiera tres reuniones implican la cuarta. En p=t+1 múltiplo de 8192 se pueden conservar las ocho valoraciones ν₃(p) de D a D+7 para cualquier D fijo. Los demás p siguen las condiciones de B234. La cuenta de separaciones conserva el exponente. La regla de 23 en la franja sigue abierta.

## C244, B235 y A234 · Las tres fases de L

[La tabla de la derecha](FASES_DERECHA.md) da tres consultas L resueltas en las fases 22, 51 y 54 bajo el prefijo de C242. En cada caso la consulta K equivale al par original. En la familia de B233 para h grande quedan exactamente ocho K en la franja, todos sin reunión directa al plazo largo. Falta ese control para L. Hasta aquí se reunieron 716 fichas.

## C245, B236 y A235 · La comparación par de Principia

[El mapa de Mali](MAPA_PRINCIPIA.md) permite seguir las menciones hasta los archivos de comparación par. [Los dos orígenes](PUENTE_PRINCIPIA.md) llevan a u y 9u+1. Para cada propiedad invariante por T, basta la concordancia en bandas arbitrariamente altas de la fila para probar su constancia en positivos. La cota de discrepancias fija dos etiquetas y deja libres las órbitas individuales. Hasta aquí se reunieron 719 fichas.

## C246, B237 y A236 · Tres grupos de trayectorias

[Las ocho rutas](TRES_RAMAS.md) pueden fallar juntas hasta H. Los 34 prefijos forman tres grupos disjuntos incluso con relojes independientes. La cuenta uniforme da ≥2^(0,9602h) orígenes. Al conservar también la exclusión de visitantes de K₀, la cuenta con sesgo da ≥2^(0,912h) orígenes y separación de los tres grupos hasta ⌊0,038h⌋. Hasta aquí se reunieron 722 fichas.

## C247, B238 y A237 · Cuántos orígenes evitan la entrada anterior

[El exponente sin visitantes](UMBRAL_VISITANTE.md) se obtiene comparando la altura que exige evitar seis mitades con la altura suficiente para impedir todos los contactos permitidos. Con presupuesto sublineal de impares coinciden los exponentes, E₀≈0,9166387102. Con el presupuesto r+1 quedaba un intervalo en esa etapa. Se mantiene el módulo ternario de B233 en ambas cuentas.

## C248, B239 y A238 · El sufijo observado y la ganancia inversa

[El camino real](SUFIJO_VISITANTE.md) limita la cantidad de palabras compatibles con un máximo inverso grande. Al fijar el peso final se obtiene Θ_D(2^(E₀h)/√h) para todos los presupuestos desde cero hasta r+1. Las ocho rutas conservan los tres grupos disjuntos hasta ⌊0,038h⌋. En esta etapa faltaba llegar a H con exclusión de visitantes. Hasta aquí se reunieron 728 fichas.

## C249, B240 y A239 · Los relojes de discordancias bajo el sesgo de X

[El reloj sesgado](RELOJ_SESGADO.md) acota la desviación de cada cuenta de discordancias y permite restar las dos comparaciones que comparten X. Con la exclusión de visitantes de A238 se alcanza H a la vez para todas las rutas 0≤d≤⌊h/5000⌋ sin perder el orden Θ(2^(E₀h)/√h).

## C250, B241 y A240 · Las fechas por ruta y el plazo común

[El tramo final equiprobable](PLAZO_SESGADO.md) permite cubrir hasta ⌊h/1250⌋ con fechas distintas por origen. Para d≤⌊h/5000⌋ se puede prolongar en ⌊h/40000⌋ el plazo común y el del blanco de las visitas, con exponente ≈0,9166374620. Hasta aquí se reunieron 734 fichas.

## C251, B242 y A241 · El desfase de los intermediarios

[La altura y la sincronía relativa](PUENTE_DESFASE.md) prolongan la separación del par original hasta ⌊1,093h⌋. Si los contactos exteriores respetan los plazos de base, un solo intermediario con intervalo ≤⌊2,15h⌋ no basta. Con dos de plazos locales ≤H, X frente a Y o Z exige más de ⌊0,117h⌋ pasos por lado hasta el contacto central. Hasta aquí se reunieron 737 fichas.

## C252, B243 y A242 · Cuánto pesa conectar dos grupos

[Los impares de los dos tramos](PESO_PUENTE.md) prolongan la separación del par original hasta ⌊1,151h⌋. Desde X hacia Y o Z, con contactos exteriores dentro de los plazos de base y a lo sumo 1,2h impares por sentido, se necesitan más de 0,0205h y 0,1375h impares respectivamente. Si cada aparición intermedia aporta hasta r+1, hacen falta al menos doce. Hay 740 fichas en [tandas.json](tandas.json).

## C253, B244 y A243 · Elegir al compañero para un umbral

[El reloj del compañero](RELOJ_RELEVO.md) calcula la primera visita común desde la red inicial. La primera hoja de código menor determina qué reloj comparar. El margen basta en 2617 de los 2691 descensos que añaden los compañeros al recorrido propio a H+5. El mínimo 1 424 583 muestra fuera de la franja por qué la visita común puede dar un orden incorrecto. Quedan 105 652 votos sin hoja menor a ese plazo. Hay 743 fichas en [tandas.json](tandas.json).

## C254, B245 y A244 · El mínimo detrás de una hoja

[El destino antiguo](MINIMO_DESTINO.md) explica 1703 de los 1780 descensos pendientes de las seis primeras alturas. En 1385 hacen falta intermediarios. Los caminos óptimos admiten a lo sumo un giro. A H+5 se recuperan 39 984 de 40 478 descensos derechos en las nueve alturas, dejando fijos los destinos.

## C255, B246 y A245 · Cuatro intermediarios

[La familia del 27 759](CUATRO_INTERMEDIOS.md) exige cuatro intermediarios si el mínimo avanza solo de 15 a 19. Al ampliar todos bastan tres y se omite un lado menor sin elegir. La inversión de las visitas excluye atajos. Los plazos son fijos. Hay 749 fichas en [tandas.json](tandas.json).

## C256, B247 y A246 · Frecuencias a distancia acotada

[El recorte en 3p](RADIO_ENLACES.md) deja menos de 14+2j bajadas por fecha j para toda hoja alta. Se obtienen frecuencias límite racionales para distancias y plazos fijos. A plazo 2 la lectura de un elegido menor añade 4,683 puntos porcentuales frente al código.

## C257, B248 y A247 · Cuánto tarda la primera hoja menor

[La cola del primer código](COLA_CODIGO.md) tiene orden 2^((β−1)H)/(1+H)^(3/2) para H≤h+C con C fijo. El cierre de la ventana usa las últimas cifras del índice. Para el reloj ⌊6h/5⌋ se conserva la superior con H sustituido por h. Hay 755 fichas en [tandas.json](tandas.json).

## C258, B249 y A248 · Cierre para todo paso impar

[El paso se conserva](CIERRE_UNIFORME.md) al contar intervalos vacíos por potencias de tres. Se obtiene una pérdida O(2^C) en el exponente de la cota inferior para la cola del primer código.

## C259, B250 y A249 · Muchos intervalos para un mismo paso

[Las palabras de peso común](SEPARACION_CIERRE.md) producen intervalos disjuntos. Con C=o(h^(2/3)) se conservan 2^(βh+o(h)) fallos del código propio tras h+C fechas. El control en C=24 alcanza 924 intervalos por grupo. Hay 761 fichas en [tandas.json](tandas.json).

## C260, B251 y A250 · Seis quintos

[El plazo ⌊6h/5⌋+c](RELOJ_SEIS_QUINTOS.md) deja al menos 2^(h/5) derechos elegidos sin código propio menor por altura suficientemente grande para todo c≥0 fijo. Se contrastan doce índices por dos recorridos.

## C261, B252 y A251 · Clases y aislamiento

[La misma demora](FRANJA_TARDIA.md) admite clases con descenso por la red en 1, 2 o 3 y una familia aislada hasta ⌊h/100000⌋ en el corte completo. Se contrastan ocho índices y un borde que pierde la demora. Hay 767 fichas en [tandas.json](tandas.json).

## C262, B253 y A252 · Aislamiento en toda la franja

[El primer entero proyectado](AISLAMIENTO_QUINTO.md) vale al menos 11. Las órbitas de 2 y 20 no pueden recuperarlo después del primer paso. Se cuentan al menos 2^(3h/100) aislados a ⌊h/5⌋ por altura desde 100000. Se invierten 34 extremos.

## C263, B254 y A253 · Dos plazos en el mismo índice

[El filtro en la terminación](PLAZOS_CONJUNTOS.md) da aislamiento hasta ⌊h/600⌋ junto con la demora propia a seis quintos. Sin exigir aislamiento se llega a ⌊29h/24⌋+c y se cuentan al menos 2^(5h/24) testigos por altura grande. Hay 773 fichas en [tandas.json](tandas.json).

## C264, B255 y A254 · Lectores de la segunda hoja

[Dos visitas tempranas](SEGUNDA_HOJA.md) deciden los lectores de la segunda hoja en la familia de dos rachas. Todos habían leído la primera. Se puede prescribir la fecha de la segunda en familias aisladas.

## C265, B256 y A255 · Elegir la entrada en red

[Dos palabras de peso distinto](FECHA_RED.md) permiten fijar cada primera fecha de 178 a ⌊h/5⌋ en h≥200000. Se cuentan al menos 2^(3h/100) índices por fecha y se exhibe el elegido izquierdo que comparte una hoja.

## C266, B257 y A256 · Prescribir el descenso y demorar el código propio

[La continuación tras el encuentro](FECHA_CONJUNTA.md) admite cada fecha de 178 a ⌊h/700⌋ y conserva el código propio hasta seis quintos más cualquier constante fija. Se cuentan al menos 2^(h/5) testigos por fecha y altura suficientemente grande. Hay 782 fichas en [tandas.json](tandas.json).

## C267, B258 y A257 · Todas las primeras fechas

[La inversión por clases](INTERVALO_RED.md) completa 1…177 y extiende los dos intervalos hasta la unidad. Se han contrastado 396 índices por inversión entera. Hay 785 fichas en [tandas.json](tandas.json).

## C268, B259 y A258 · El extremo de fecha cero

[La clase 3](FECHA_CERO.md) siempre está aislada al inicio para p<N≤2p. La pareja de 509 se prolonga en la clase 5 con demora propia hasta ⌊29h/24⌋+c. Uniendo las clases se admite cada fecha desde cero. Hay 788 fichas en [tandas.json](tandas.json).

## C269, B260 y A259 · Una reserva ternaria fija

[Una reserva ternaria fija](RESERVA_FIJA.md). Para la primera hoja basta reservar 89 cifras y cubrir a los lectores de pendiente ≤33/16 con clases de peso total menor que 1/2. Hay 791 fichas en [tandas.json](tandas.json).

## C270, B261 y A260 · Cuatro novenos de la altura

[Cuatro novenos de la altura](CUATRO_NOVENOS.md). Cada primera fecha d de 0 a ⌊4h/9⌋ admite ≥2^(h−max(220,d+162)) índices desde h=200000. También hay ≥2^(h−E−148) aislados a cada plazo positivo E de ese intervalo. Hay 794 fichas en [tandas.json](tandas.json).

## C271, B262 y A261 · Alinear los dos relojes entrantes

[Alinear los dos relojes entrantes](RELOJES_ENTRANTES.md). La primera inversión que cruza 6/5 divide los visitantes ordinarios según el signo del desfase. La racha inicial permite proyectar las coincidencias con magnitud final uno. Hay 797 fichas en [tandas.json](tandas.json).

## C272, B263 y A262 · Excluir visitantes a lo largo de la palabra

[Excluir visitantes a lo largo de la palabra](PESO_VISITANTES.md). La racha, la reserva ternaria y las entradas libres sesgadas protegen simultáneamente los sitios R a H+2 frente a otros lados hasta H+⌊G/2⌋. Hay 800 fichas en [tandas.json](tandas.json).

## C273, B264 y A263 · Aislamiento cerca de la altura

[Aislamiento cerca de la altura](AISLAMIENTO_CASI_ALTURA.md). Los índices aislados y los que no logran descenso en la red tienen el mismo exponente 1−(1−β)c cuando H/h tiende a c en el intervalo estudiado. Hay 803 fichas en [tandas.json](tandas.json).

## C274, B265 y A264 · Diez padres y una misma coordenada

[Diez padres y una misma coordenada](DIEZ_PADRES.md). Los diez se comparan en q=(T¹⁶(n)+1)/3. Ocho perfiles coinciden rama por rama. En 212383 se pasa de 92,06497 % a 93,23587 % de reducción a un menor. Hay 806 fichas en [tandas.json](tandas.json).

## C275, B266 y A265 · El camino de cada número base

[El camino de cada número base](BASES_PADRES.md). Lean comprueba la llegada a 1 de los 6800 representantes y de los positivos menores que 589824. Cada primer descenso de una base se extiende a una rama infinita. Hay 809 fichas en [tandas.json](tandas.json).

## C276, B267 y A266 · Reunirse con 212383

[Reunirse con 212383](IDENTIDAD_BASE.md). Una familia explícita de exponentes produce infinitos t con impacto exacto en la base 212383. La igualdad de todos los miembros con esa base equivale a Collatz. Hay 812 fichas en [tandas.json](tandas.json).

## C277, B268 y A267 · Un plazo por enlace dentro del padre 212383

[Un plazo por enlace dentro del padre 212383](RED_BASE.md). Con 59 pasos por lado desde X(t) se recuperan por cadenas finitas todas las igualdades identitarias del padre. Con 58 se pierde una igualdad concreta con la base. Hay 815 fichas en [tandas.json](tandas.json).

## Tandas del 18 de diciembre

| Tandas | Objeto y resultado | Lo que queda |
|---|---|---|
| C278, B269 y A268 | [Marcas y visitas](victus2_20261218/INFORME.md). Cada unidad >8 obliga a usar su paso en peso armónico infinito. | Sumabilidad de las discrepancias del padre. |
| C279, B270 y A269 | [Masa de G59](victus3_20261218/MASA_G59.md). Se leen las masas de mínimos de todos los padres. Máximo pendiente tres a 2²⁴. | Crecimiento sublineal del máximo pendiente. |
| C280, B271 y A270 | [Pendientes](victus3_20261218/PRECIOS.md). Se amplía la pareja de [Victus3](victus3_20261218/INFORME.md) y se cruza la regla con el perfil a 8192. | Cubrir el resto fuera de cada horizonte fijo. |
| C281, B272 y A271 | [Plazos del origen](victus3_20261218/PLAZO.md) y [fecha 37](victus3_20261218/PILOTO37.md). En los 6800 padres se requieren fechas variables. | Cota para todos los orígenes, incluidos los de densidad nula. |
| C282, B273 y A272 | [Perfil entre padres](victus3_20261218/PERFIL.md) y [saltos](victus3_20261218/SALTOS.md). Hay cociente límite pese a la oscilación. | Velocidad efectiva y reglas individuales. |
| C283, B274 y A273 | [Representante de precio](victus3_20261218/PERMANENCIA.md). Lean prueba que hay uno por cada clase sin repetición. | Excluir los permanentes y los ciclos ajenos a 1. |
| C284, B275 y A274 | [Veinte padres](victus3_20261218/CLASES.md) comparten una regla al paso 23. [Factores](victus3_20261218/FACTORES.md) de la criba estricta. | Dar testigos al resto de índices. |
| C285, B276 y A275 | [Reloj del socio](victus3_20261218/RELOJ_SOCIO.md). Cota uniforme en densidad condicional. | Excepciones de reloj grande. |
| C286, B277 y A276 | [Ventana](victus3_20261218/VENTANA.md) y [última salida](victus3_20261218/ULTIMA_SALIDA.md). Se acota el error en una octava. | Control individual tras la ventana. |
| C287, B278 y A277 | [Bloques altos](victus3_20261218/BLOQUES_ALTOS.md) y [desfase](victus3_20261218/DESFASE.md). La frecuencia se transfiere más allá del largo binario. | Distancias de orden lineal. |
| C288, B279 y A278 | [Exceso del visitante](victus3_20261218/EXCESO.md). Coste de orden F(t)F(L) si se permiten L pasos de más. | Convertir el coste agregado en identidades para cada resto. |
| C289, B280 y A279 | [Catorce cifras en 30](victus3_20261218/CRUCE30.md). Se incorporan al filtro de largo plazo. | Atacar los índices que quedan. |
| C290, B281 y A280 | [Cuatro reglas](victus3_20261218/SIETE.md). Tras descontar hasta seis cifras aportan clases en 628 padres. | Identificar reglas para las demás clases. |
| C291, B282 y A281 | [Veinticuatro cifras en 16](victus3_20261218/CIFRAS.md). El piloto aventaja a los otros nueve a todo reloj con el perfil binario anterior. | Resolverlo por completo. |
| C292, B283 y A282 | [Alturas](victus3_20261218/ALTURAS.md). La cola de la menor altura de reunión es equivalente a una constante positiva por 1/K en cada padre. | Un caso sin encuentro no queda descartado. |
| C293, B284 y A283 | [Cilindros](victus3_20261218/CILINDROS.md). Multiplicidad del primer cruce y ley de las fuentes de precio bajo. | Pasar de la raíz de Haar a la física. |
| C294, B285 y A284 | [Fragmentos](victus3_20261218/FRAGMENTOS.md). Orden N/g² de grupos con mínimo en cada padre aun con umbral creciente. | El coeficiente se calcula en C300. |
| C295, B286 y A285 | [Fuente ganadora](victus3_20261218/FUENTE_GANADORA.md). Los 6800 padres contribuyen a la cola del máximo de precio. | Retener las llegadas de otras ramas. |
| C296, B287 y A286 | [Rama lateral](victus3_20261218/RAMA_LATERAL.md). La demora finita bajo el sesgo 3/4 tiene cola O(exp(−c j/log₂(j+2))). | El sesgo no es la ley física. |
| C297, B288 y A287 | [Peso de la fuente](victus3_20261218/PESO_FUENTE.md). Descomposición de la constante de cola de la densidad de Syracuse. | No es una cota puntual en un entero. |
| C298, B289 y A288 | [Cifras adicionales](victus3_20261218/TRITS_EXTRA.md). Una identidad de huecos permite conservar la clase de fuente al fijar el reloj. | La mezcla se usa en una ventana central. |
| C299, B290 y A289 | [Entradas por sitio](victus3_20261218/ENTRADAS.md). El recorte de la red aporta el factor κ al conteo normalizado. | Hacen falta las etiquetas de mínimo visible. |
| C300, B291 y A290 | [Ley de grupos](victus3_20261218/LEY_GRUPOS.md). Se separa el término 2C₂₁₂₃₈₃/g del de los mínimos reales. [Controles](victus3_20261218/CONTROL_ALTURAS.md). | Anular la masa de mínimos reales en P. |
| C301, B292 y A291 | [Primeras visitas](victus3_20261218/PRIMERAS.md). El mínimo de los visitantes controla la masa de las primeras visitas. | Estimación escrita e identidades en Lean. |
| C302, B293 y A292 | [Ciclos y fugas](victus3_20261218/DESFASE_IMPAR.md). Tres límites para detectar clases por su mínimo. | Falta la anulación. |
| C303, B294 y A293 | [Contraste de relojes](victus3_20261218/CONTROL_PRIMERAS.md). Cambian 322 de 1280 observaciones. | Finito. |
| C304, B295 y A294 | [Primera fecha](victus3_20261218/FECHA_IMPAR.md). Once grupos y 43 fórmulas en el mapa impar. | Primera admisión en el padre. |
| C305, B296 y A295 | [Adelanto](victus3_20261218/ADELANTO_IMPAR.md). Mínimo de impares adicionales y todos los índices que lo logran en 108800 pares. | Sitios T de 1 a 16. |
| C306, B297 y A296 | [Redondeo](victus3_20261218/REDONDEO_CUATRO.md). Un candidato decide si cuatro impares aportan sobre dos. | Hasta 32 desde el origen y 62 desde el sitio. |
| C307, B298 y A297 | [Dos padres](victus3_20261218/REDONDEO_CUATRO.md). El segundo resto de 248743 en 26 no se traslada al piloto ni en 116. | No se excluye después. |
| C308, B299 y A298 | [Siete fórmulas](victus3_20261218/FORMULAS_CUATRO.md). 4811 progresiones en 262 padres. | Descuento frente a los tres sitios. |

Se conservan 908 fichas y las 884 anteriores mantienen sus identificadores. Siguen abiertos los 6800 padres.

## Consultas y conservación

En [tandas.json](tandas.json) hay una ficha por tanda. La fecha corresponde a la revisión. Los contrastes opcionales citan la fecha original de la serie. Añadir una ficha con identificador nuevo y conservar las anteriores. Cada caso enlaza una afirmación de referencia mediante su clave. Si se cambia de unidad, abrir una ficha distinta y anotar cómo se relaciona con la anterior.

Si se conoce un encuentro, guardar ambos orígenes, ambos tiempos y el sitio común en texto para admitir fórmulas o enteros grandes. Añadir los tramos conocidos desde ese sitio con su número de pasos. Para enlazar filas, exigir el mismo mapa y demostrar que los parámetros coinciden. La ausencia de un tramo significa que no está documentado en esa ficha.

[Estas consultas](tandas.sql) crean vistas temporales en una conexión de sólo lectura. Desde la raíz, abrir `sqlite3 -readonly -bail afirmaciones.db` y ejecutar lo siguiente.

```sql
.read depuracion/zorro20261213/tandas.sql
SELECT * FROM controles;
SELECT * FROM balance WHERE id IN ('C22','B17','A18','C23');
SELECT id, unidad, alcance, falta FROM tandas JOIN familias USING(id);
SELECT * FROM encuentros;
SELECT desde, hasta, pasos FROM tramos WHERE id='V00' ORDER BY posicion;
SELECT via, vinculo, limite FROM casos WHERE id='C01';
SELECT id, longitud, voto_inicial, voto_final FROM contrastes;
```

La vista `balance` reúne las tres respuestas por tanda. Los casos y las familias se muestran en listas separadas para evitar atribuir cada testigo a todas las familias de la ficha. La vista de contrastes lee exclusivamente votos de longitud de la misma serie, fecha e índice. Los códigos son 0 para ninguna regla, 1 para la primera, 2 para la adicional y 3 para ambas. Los controles revisan campos, claves, continuidad de los tramos y votos frente a la base local. El juicio matemático queda en las pruebas enlazadas.

## Cruce con Banthia y Camaleonas · 18 de diciembre

[Guía de lectura](cruce20261218/README.md) · [Pruebas y controles](cruce20261218/CONTROL.md) · [Verificación completa](cruce20261218/CIERRE.md) · [Piloto de Omar](cruce20261218/SALON.html)

| Tandas | Resultado | Límite |
| --- | --- | --- |
| C309, B300 y A299 | [Qué miden las dos coberturas](cruce20261218/LECTURA.md). Se reconstruye la lista exacta y se localizan los dos argumentos dentro de la prueba de familias. | Una visita bajo una altura no retira un padre. |
| C310, B301 y A300 | [Casillas completas con un socio menor](cruce20261218/SUBFAMILIAS.md). En cada padre se supera el 99,9 % con 195 bits adicionales. En el conjunto de todos los restos bastan 35. | Queda al menos una casilla pendiente por padre. |
| C311, B302 y A301 | [Visitas bajo una altura fija](cruce20261218/VISITAS.md). La reflexión mejora la cota de visitas en 565 a más del 99,9429002 %. En 547 supera ya el 99,9 %. | No hay plazo de visita ni garantía de llegar a 1. |
| C312, B303 y A302 | [La ley de los mínimos de reunión](cruce20261218/LEY.md). La ley de m(x) es común a todas las progresiones. Cada padre se retira exactamente cuando su carga se anula. | La reducción a listas finitas deja una cola cuantificada. |
| C313, B304 y A303 | [Cuándo ve el lector el mínimo](cruce20261218/VELOCIDAD.md). Dos relojes enteros separan respuesta vacía y acierto con densidad uno. Una progresión fija permite medir los 6800 padres. | Una muestra corta puede dar muchos votos equivocados. |
| C314, B305 y A304 | [Progresiones que cambian con la muestra](cruce20261218/PROGRESIONES.md). La densidad común y la lectura del mínimo toleran pasos y restos subpolinómicos. Se distinguen también los dos plazos de llegada. | El margen uniforme entre padres es existencial. |
| C315, B306 y A305 | [El código que comparten las ramas](cruce20261218/CODIGOS.md). A precisión 13 quedan cinco padres en el grupo del piloto. La palabra 10101 no determina por sí sola las paridades. | La parte PIP de 212383 ya tenía socio. |
| C316, B307 y A306 | [Primeras citas desde la fecha 29](cruce20261218/FECHAS.md). Cada padre contiene primeras citas en toda fecha h≥29. Se descuenta la visita ya detectada en el corte 30. | Lean da las equivalencias. El paso a densidad usa una prueba escrita y recuentos externos. |
| C317, B308 y A307 | [Elegir el lado y descontar la intersección](cruce20261218/LATERALES.md). La prueba conjunta alcanza 99,9082140 % global en 46. En 8192 queda pendiente una fracción global de 1,33·10^(−129). | Censo exterior. Cada uno de los 6800 padres sigue abierto. |
| C318, B309 y A308 | [Ritmo hasta la primera bajada bajo una potencia del logaritmo](cruce20261218/RITMO.md). El control del perfil se prolonga más allá de las primeras K paridades y alcanza la barrera K^30. | La barrera crece con el origen y quedan excepciones de peso finito. |
| C319, B310 y A309 | [Cuándo la uve se extiende a la familia](cruce20261218/LIBRES.md). Una cita temprana en dos relojes se transporta a la progresión completa. Para potencias de tres se alinean los exponentes. | Permanece el problema de las citas tardías. |
| C320, B311 y A310 | [El piloto de 2472 cifras y sus tres fechas](cruce20261218/SALON.md). El piloto tarda más de 39000 pasos en reunirse y ambos orígenes ya habían bajado en los primeros 21. | Un ejemplo seleccionado por su desnivel. |
| C321, B312 y A311 | [Qué se observa condicionando por la separación](cruce20261218/SALON.md). La fracción que sigue separada admite el patrón de Camaleonas con error condicional que tiende a cero. | La falta de encuentro al corte no certifica separación permanente. |
| C322, B313 y A312 | [Imitaciones hasta la barrera K^30](cruce20261218/SALON_LARGO.md). Se descuenta el solape de las copias. El control de tramos e impares alcanza todas las ventanas hasta la barrera, salvo peso finito. | La barrera y el instante de entrada son propios de cada rama. |
| C323, B314 y A313 | [La espera de la última pareja](cruce20261218/PAREJAS.md). La cola de la pareja tiene orden 1/√k y la media de espera es infinita. | Esa media pertenece al modelo de palabras comunes. |
| C324, B315 y A314 | [Primera fusión de tres estados](cruce20261218/TERNAS.md). La primera fusión de tres tiene media finita y una cota por una potencia estrictamente mayor que uno. | Puede variar quién se reúne primero. |
| C325, B316 y A315 | [Dos estados en una lista creciente](cruce20261218/LISTAS.md). Se permite elegir la sublista tras leer el origen, con un único conjunto excepcional de peso finito. | Hasta k<2^10000 la escala inicial es n=B=1. |
| C326, B317 y A316 | [De la diferencia de clase a un bloque](cruce20261218/BLOQUES.md). Retirar el padre equivale a la finitud de la serie de discrepancias entre el bloque y la rama y. | El desacuerdo sobre el mínimo es una condición permanente. |
| C327, B318 y A317 | [Primer desacuerdo en la capa superior](cruce20261218/CAPAS_ALTAS.md). El desacuerdo forzado aparece en la siguiente capa con desplazamiento 3j+2. Se distingue la visita a un punto de la pertenencia a una clase. | Sigue abierta la finitud con discrepancia permanente. |
| C328, B319 y A318 | [Qué detecta la fila 19](cruce20261218/FRONTERA.md). El criterio de la fila 19 sobrevive al control de dos relojes. Exigir sólo visitas a un valor fijo deja una serie divergente. | Una diferencia de visita puede deberse a la parte ya recorrida. |
| C329, B320 y A319 | [Elegir un resto diferente en cada bloque](cruce20261218/MUESTRAS.md). Cada observación puede escoger el padre y una subfamilia en el rango de la ficha. | Los límites permiten diferencias grandes en muestras pequeñas. |
| C330, B321 y A320 | [Llegada a 1 bajo los dos plazos de Banthia](cruce20261218/CUENTA.md). El precio de la banda mejora de 414806 a 405924 bits en el denominador bajo los mismos dos plazos. | El denominador sigue siendo enorme y sólo se garantiza una parte de los orígenes. |
| C331, B322 y A321 | [Elegir el destino antes de formar el árbol](cruce20261218/TRONCO.md). La cuenta inversa admite un destino variable y da un mínimo de masa para cada clase que exista. | Para excluir una clase se necesita una cota superior menor que ese mínimo. |
| C332, B323 y A322 | [Llegadas con ambos plazos dentro del padre elegido](cruce20261218/DIRECTA.md). El mismo recuento de llegada se transporta a cada padre con un coste de 200 a 897 bits. Existe una versión para todo módulo positivo. | La fracción garantizada es pequeña. La visita prefijada en T tiene un reloj distinto. |
| C333, B324 y A323 | [Qué censo bastaría hasta una cota](cruce20261218/RETIRO_FINITO.md). Queda un test finito por banda o progresión para excluir mínimos de un resto hasta X. | Se requiere una cota superior estricta del número de respuestas. |
| C334, B325 y A324 | [Primeras entradas a potencia cuatro quintos](cruce20261218/CUATRO_QUINTOS.md). El precio pasa de 32 a 1024 al garantizar 16 veces más antes del redondeo. La prueba no requiere la tabla grande de Level.Count. | Falta acotar las respuestas por arriba para X arbitrariamente grande. |
| C335, B326 y A325 | [Mínimos visitados y repetición](cruce20261218/FUTURO.md). Una clase repite exactamente cuando su serie de mínimos visitados ponderados converge. | Repetir permite ciclos ajenos a 1. |
| C336, B327 y A326 | [Separar ciclos y fugas por padre](cruce20261218/DESFASE.md). La carga de un padre se descompone en dos masas. En los 870400 orígenes de la base hay 583353 aún abiertos al corte aunque todos llegan a 1. | Falta probar que ambas masas se anulan en cada padre. |

Se conservan las 908 fichas previas y se añaden 84. Total de 992. Los 6800 padres siguen abiertos.
