# Cómo decidir la siguiente tanda del Zorro

15 de diciembre de 2026 · [Tres preguntas de la fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md#tres-preguntas-para-cada-tanda) · [La copa y las uves](../../FASE_2_RATON_CON_COLLATZ.md#la-copa-y-las-uves)

La copa es el mapa de los puntos donde se juntan las trayectorias. Nos interesa explicar cómo quedan conectados con el 1. Para cada cambio de fórmula registramos qué encuentros explica, qué ramas permite reunir y cuáles quedan por enlazar. Una rama puede crecer en altura sin requerir una regla nueva.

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
