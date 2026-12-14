# Fase 3 · El Zorro de 3 Collatz

13 de diciembre de 2026 · Propuesta de Omar · [Premisa y cuarto camino](PREMISA_DE_INVESTIGACION.md#el-cuarto-camino-propuesto-por-omar-el-30-de-julio-de-2026) · [Fase 2](FASE_2_RATON_CON_COLLATZ.md) · [Recorrido](depuracion/zorro20261213/RECORRIDO.md)

> no es lo mismo hacer una investigacion simultanea de ambas cosas que intentar observar el comportamiento en tiempo real de ambas cosas y medirlas a ambas

Omar propuso el nombre de la fase. Las [Zorras del laboratorio](retornoslambda.py) conservan su resultado sobre el pre-vórtice.

## La pregunta

La fase 1 busca una fórmula que explique por qué cada positivo llega a 1. La fase 2 pregunta a partir de dónde dejan de aparecer propiedades nuevas relevantes para esa prueba. Omar llama a ese límite **altura del muro** o **copa del árbol**. Las ramas y los tiempos de viaje podrían seguir creciendo. Las dos investigaciones continúan.

En fase 3 registramos cómo se mueven ambas cosas durante cada cambio. Al abrir una rama, ¿qué parte de la fórmula anterior sigue sirviendo? Al cambiar una regla, ¿qué ramas antes distintas podemos volver a tratar juntas? ¿Hace falta distinguirlas para saber que hay solución, para escoger un testigo concreto o para calcular su fecha? Son tres preguntas diferentes.

La imagen de los ángulos adyacentes sugiere observar los dos a la vez. No presuponemos una suma constante ni una ley de incertidumbre. Una regla puede simplificar los dos problemas, empeorarlos o dejar uno intacto.

## Cómo hacer una observación

1. Fijar el mapa, el dominio, los índices, la familia, el parámetro y la conclusión. Especificar el tamaño o el peso de las clases, qué se condiciona y si los relojes son comunes. Con el atajo positivo T, un paso par divide por dos y uno impar lleva a (3n+1)/2. Se continúa después de 1 salvo indicación expresa.
2. Guardar la regla anterior y el resultado por clase **antes de corregirla**. Anotar el primer caso que obliga a abrir una rama. Repetir con una sola variación de profundidad, precisión, plazo o tamaño. El parámetro que se mueve siempre debe quedar identificado.
3. Probar el cambio de fórmula en ambas condiciones. Guardar las cuatro observaciones, incluso los fallos. Si la mejora nació al ver los datos, comprobarla además en otra familia o en parámetros aún sin usar. Distinguir reconstrucción histórica de medición durante el experimento.
4. Medir por separado el alcance de cada fórmula, la información que exige la decisión y los casos donde discrepan. Registrar también los casos cubiertos por ambas. Al dividir un resto binario entre dos, cada hijo conserva la mitad del peso del padre bajo densidad natural. Para otras leyes hay que justificar los pesos. Comparar sobre un refinamiento común.
5. Examinar las coincidencias. Buscar una identidad que las explique, un contraejemplo y una condición de transferencia a otro animal. Guardar testigos y bordes. Una meseta en una tabla sólo concierne a las reglas, familias y plazos estudiados.
6. Separar prueba escrita, prueba en Lean, enumeración exacta y muestra. Incorporar las afirmaciones al registro versionado y sus dependencias al mapa. Actualizar el [estado breve](ESTADO_INVESTIGACION.md) con el límite y el siguiente paso.

| Regla | Condición inicial | Condición modificada |
|---|---|---|
| F anterior | A | B |
| F ampliada | C | D |

Cuando las cuatro casillas miden la misma fracción, (D−B)−(C−A) muestra cuánto cambió el aporte de la ampliación. Un cero también puede ocultar un intercambio de familias. Por eso conservamos los restos y los testigos. Si las dos condiciones describen poblaciones distintas se declara el modo de emparejarlas o se informa sólo de sus distribuciones.

## Qué pregunta exige más cifras

Cuando una mejora parezca exigir profundidad creciente, buscar dos orígenes que coincidan en tantas cifras bajas como se pida y que reciban respuestas distintas. En [el vecino derecho de Tritonas](depuracion/zorro20261213/INTERCAMBIOS.md#la-regla-conjunta-no-se-decide-a-profundidad-fija) hay una reducción suficiente que se decide con 11 cifras. La selección más fina que combina ambas reglas admite esas parejas para cualquier profundidad. Anotar qué propiedad se ha separado. Aquí cambia la pertenencia a la selección, y la convergencia de las dos órbitas sigue siendo una pregunta distinta.

## Cuando una cifra cambia el orden de inducción

1. Registrar las dos comparaciones sobre los mismos orígenes y medir casos ganados y perdidos. Si se alternan las reglas explicar por qué no pueden aparecer peticiones circulares. En [el orden de Tritonas y Vicuñas](depuracion/zorro20261213/ORDEN.md) cambiar el argumento de inducción gana 13032 clases y pierde 298.
2. Si la decisión depende de dos bases, medir cada precisión por separado y después mover una sola de ellas. Distinguir las clases resueltas, las que sabemos que hay que estudiar y las que no podemos clasificar todavía. Conservar para estas últimas prolongaciones con respuestas distintas.
3. Declarar el coste de la comparación. Al contar una unidad por cifra se puede decidir qué base conviene abrir en el [primer tablero de precisión mixta](depuracion/zorro20261213/PRECISION.md). El mismo cálculo da una cota en términos del tamaño del módulo. Ambas conclusiones dependen de la selección declarada.

## Medir el efecto de una cifra sobre la otra

Guardar los cuatro cortes (h,J), (h+1,J), (h,J+1), (h+1,J+1) sobre la misma población. Calcular la fracción U de clases que todavía admiten las dos respuestas. El cambio del beneficio binario al leer una cifra ternaria se mide por U(h,J)−U(h+1,J)−U(h,J+1)+U(h+1,J+1), tomando el beneficio anterior menos el nuevo. Conservar también cuántas preguntas podrían quedar en la lista. En [Tritonas](depuracion/zorro20261213/HOJAS.md) una mejora reduce esa lista y puede aumentar la indecisión. Lo predice el número de hojas de cada signo.

Al cambiar el orden de una composición, fijar primero las piezas, su plazo y su peso. Medir los extremos de todos los prefijos de los dos lados. En [Gatas, Leonas y Perdices](depuracion/zorro20261213/VIGENTES.md) importa en qué momento se colocan los retornos de dos pasos. La pendiente final es idéntica en las dos colocaciones.

## Qué vale como avance

Para n>1, exhibir 0<m<n y Tⁱ(n)=Tʲ(m) permite un paso de inducción fuerte, con i y j independientes. El descenso directo es el caso j=0. Dentro de una subfamilia puede hacer falta además que m pertenezca a ella. Una identidad de trayectorias, por sí sola, puede dejar intacta la tarea de enlazar con la base.

En los experimentos binarios medimos cuántas cifras bastan para que el veredicto sea constante entre todas las continuaciones consideradas. Un resultado positivo en los dos hijos permite afirmar la existencia en el padre. Para construir el testigo quizá aún haya que leer el bit. La reducción del número de cifras mide un efecto local de la regla sobre el árbol. Deducir de ahí una copa universal exigiría controlar **todas** las continuaciones y una inducción que las conecte con la raíz.

## Al mover el reloj

Al pasar de h a h+1, comparar los hijos con el resultado de su padre y conservar dos columnas distintas. Una indica si la regla se reconoce en el corte actual. La otra indica si ya había una demostración heredada. Para medir la copa contar además cuántos padres tienen todos sus hijos cubiertos. En [Ratón y Leonas](depuracion/zorro20261213/QUINCE_MENOS.md) una regla desaparece durante un paso. El segundo estado recupera lo que se perdería y alcanza además una clase nueva. Se conservan las dos variantes completas en [SQLite](depuracion/zorro20261213/VARIACIONES.md).

## El tablero de los ángulos

Desde [Base de datos](depuracion/mapa20261011/MapaDependenciasComplex.html#base) se consultan los datos de la [primera salida estudiada](depuracion/zorro20261213/QUINTA_SALIDA.md) y los cruces posteriores. Cada variación se conserva en [afirmaciones.db y su fuente versionada](depuracion/zorro20261213/VARIACIONES.md). Se puede preguntar por un resto concreto o buscar todas las sumas mayores que uno con huecos. El [control en los pares](depuracion/zorro20261213/REINICIOS.md) muestra por qué también interesa medir el orden.

En cada familia donde tenga sentido una ley común, declarar qué mide F, qué mide C y cuál es el denominador. La propuesta de buscar F+C>1 la transmitió Omar a partir de una sugerencia de Claude. Para dos eventos, registrar además la intersección I, el incremento C−I, la fracción H que queda abierta y la diferencia I−FC respecto a la independencia. La identidad F+C=1+I−H impide confundir una suma alta con cobertura completa. Si se usan magnitudes distintas de fracciones de sucesos, hay que justificar de nuevo la escala antes de sumarlas.

El [primer tablero](depuracion/zorro20261213/TRES_CIMAS.md) compara descenso y reducción de ramas por visita. Con 22 vueltas y 8 pasos extra, la suma 1 cubre todo el dominio local. Con 23 vueltas y 9 pasos, 5/4 todavía deja un hueco. La estructura se encontró siguiendo **qué resto quedaba**, y explica por qué una regla de tiempo variable lo alcanza.

## Al mover la pared de una familia

1. Reducir una sola cota del estado y retroceder desde el destino. Si el conjunto se cierra sin tocar el origen, se obtiene una exclusión independiente del plazo. Buscar una clase entera en la primera caja que ya permite llegar.
2. Volver a abrir la última unidad de la cota. Registrar **desde qué estados se entra, qué resto se exige y cuántos pasos quedan**. En [Ratas, Zorras y Leonas](depuracion/zorro20261213/CAJAS.md) el borde determina una fórmula afín. Al admitir [divisiones compartidas](depuracion/zorro20261213/COLAS.md) se mide también la distancia de la última al destino.
3. Intentar retrasar la llegada conservando el borde y las condiciones sobre todos los prefijos. En [Empalmes](depuracion/zorro20261213/EMPALMES.md) el reloj se alarga y la fórmula de salida se conserva. Al [permutar](depuracion/zorro20261213/PERMUTACIONES.md) las mismas piezas se registran por separado las primeras fechas de pérdida de cada control y las palabras que pierden ambos. Si se puede contar sin enumerar, contrastar con clases físicas en los tamaños comunes.

## Al coincidir dos estados con pendientes diferentes

Desde el 14 de diciembre usamos dos comparaciones. A igual longitud de continuación se estudia qué palabras se transfieren de un origen al otro. A igual plazo total se mide si los éxitos aparecen en las mismas fechas. Guardar ambos relojes y especificar el que se usa como índice de la consulta.

Para decidir si una rama todavía admite alguna salida, [calcular la pendiente mínima de entrada](depuracion/zorro20261213/SIETE.md) por estado. Conservar una desigualdad por flecha y una palabra que alcance cada umbral. Si la intersección de las dos condiciones está vacía, buscar una identidad entre dos instantes, retirar las restricciones de la caja una por una y probar el límite con las trayectorias físicas. En [Altura de vecinas](depuracion/zorro20261213/ALTURA_VECINAS.md) este paso separó el caso con retornos. Al subir el techo de 16 a 18 aparecieron [ternas de plazos](depuracion/zorro20261213/TERNAS.md). Medir también la [proporción entre todos los caminos](depuracion/zorro20261213/TASA_SIETE.md).

## Cuando el dato depende del futuro

Registrar por separado cuándo ocurre algo y cuándo se puede saber. En [las franjas](depuracion/zorro20261213/FRANJAS.md) el techo de toda la trayectoria determina un prefijo. En [las últimas 22 entradas](depuracion/zorro20261213/FINAL_VECINAS.md) el pico se identifica mirando hasta la fusión, mientras que la visita a un menor ya se certifica en su prefijo. Guardar el plazo final, la fecha de cada evento y los casos en que se invierte su orden.
