# Collatz al 9 de diciembre de 2026

Revisión bibliográfica para situar resultados externos en el mapa del laboratorio. La mejor correspondencia es con la pregunta cuantitativa del [artículo I, observación 3.7 y §7(1)](../../papers/articulo_I_gao.tex). Para la conjetura universal, el filtro sigue siendo el [balance de Perdices](../balance20261025/BALANCE.md#condiciones-para-reabrir-la-búsqueda).

## Gao y Cigarras: el mismo reloj, con una tasa propuesta

David Leen cita el artículo de Omar, le atribuye la primera prueba pública cualitativa y escribe explícitamente la identidad con el corolario C. Es atribución de un autor externo, no un dictamen independiente de prioridad. Su preprint del 9 de octubre distingue dos relojes. Para el mapa abreviado `T` (dividir por dos si es par, aplicar `(3n+1)/2` si es impar), `A` es el primer encuentro simultáneo de un par adyacente con igual recuento de impares. Para una semilla con ley de Haar en los enteros 2-ádicos, sin condicionar, afirma

    P(A > t) = 1 − a(t)/2^t  ∼  κ/√t,       κ = 2 E[M]/√π.

Aquí a(t) es A398792 y M cuenta las salidas de nivel cero con desplazamiento impar antes de la fusión, incluida la inicial. Para el mapa clásico, Leen afirma que el déficit de la proporción diádica literal de Gao satisface `1 − d̄_k ∼ β/√k`, donde `β = √(3/2) κ`. También obtiene β para el déficit de la población de Lagarias, con escala `1/√(log₂ N)`. La constante del reloj clásico difiere de la del abreviado. La versión consultada describe una certificación Lean del primer límite y remite a un desarrollo entonces no público. No se reprodujo esa certificación ni se auditó toda la demostración. La compilación del PDF español de septiembre conserva lo que se sabía en aquel manuscrito. [Leen, *Exact rates in Collatz synchronization*, v1](https://doi.org/10.5281/zenodo.23268751).

**Comprobación independiente y siguiente pregunta.** Sea M_t el número de tales salidas en los instantes 0 a t−1. En la enumeración de pares de enteros se cuenta una salida cuando los dos contadores de impares coinciden y los dos valores actuales tienen distinta paridad. En la cadena canónica se suma el peso de los estados (0,c) con c impar. En el primer método se toma un representante por resto módulo 2^t; en el segundo, se cuentan las dos prolongaciones de cada palabra. El [verificador](contar_salidas.py) devuelve la misma suma y el mismo número de fusiones por ambas vías:

| Pasos de T | Suma de M_t | Clases fusionadas | E[M_t] |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 |
| 1 | 2 | 0 | 1 |
| 4 | 20 | 3 | 5/4 |
| 8 | 362 | 82 | 181/128 |
| 12 | 6 410 | 1 476 | 3205/2048 |
| 16 | 111 136 | 25 241 | 3473/2048 |

Reproducción: `python3 -B depuracion/revision20261209/contar_salidas.py 0 1 4 8 12 16`. Como M_t ≤ M palabra a palabra, el último cociente es una **cota inferior** para E[M]. Para convertirlo en un intervalo certificado falta acotar por arriba E[M−M_t]. Un camino concreto es aplicar, a los estados supervivientes del último nivel, una cota de las salidas futuras esperadas desde cada estado y ponderarla por sus masas exactas. Acotar sólo la probabilidad de supervivencia no controla cuántas salidas hará el superviviente.

## Riemann: una aplicación concreta a la cuenca de 1

El 29 de noviembre Petojević y Tamura publicaron un preprint que cita a Omar y a Leen. En el caso canónico de base 2 y multiplicador 3 se recuperan el mismo mapa abreviado y la misma fusión con recuentos. En bases coprimas generales obtienen cotas de orden inverso a la raíz del tiempo para cada desplazamiento fijo no nulo, bajo la condición de deriva negativa de su enunciado. [Preprint y versiones](https://arxiv.org/abs/2611.39424).

Para nuestro mapa interesa sobre todo su teorema 12.53. Bajo la hipótesis clásica de Riemann, para un conjunto E cuya pertenencia sólo cambia entre n y T(n) hasta un umbral fijo, la fracción de primos de E hasta x y la fracción de enteros de E hasta x difieren en una cantidad que tiende a cero. Tomando E como los enteros positivos que alcanzan 1, el defecto es vacío: la pertenencia se conserva en cada paso, incluido 1, pues 1→2→1. Así, bajo las hipótesis del teorema, probar densidad relativa uno **entre primos** bastaría para probar densidad natural uno de esa cuenca, la rama de Wu 1. El valor de esa densidad sigue por demostrar. Para MuroB habría que controlar cada semilla individual. [Teorema 12.53 y definición del defecto](https://arxiv.org/pdf/2611.39424).

Clay documenta el anuncio de Alpöge del 20 de noviembre y distingue la verificación formal de la evaluación del premio. El camino anterior utiliza RH como hipótesis explícita del preprint. Es distinto del intento de trasladar determinantes de la prueba de RH a las paridades de una sola órbita, ya estudiado en la [exploración de noviembre](../exploracionriemann20261122/EXPLORACION.md). [Comunicado de Clay del 4 de diciembre](https://www.claymath.org/news/millennium-prize-problems-update/).

## Perdices: una restricción de primos en una trayectoria divergente

Verger-Gaugry estudia el mismo mapa abreviado en enteros positivos. Su teorema 1.2 considera una hipotética trayectoria divergente, que contiene infinitas ondas: rachas de al menos dos términos impares iniciadas en un mínimo local μ. Si sus alturas están uniformemente acotadas, concluye que, en conjunto, las ondas generan infinitos primos. En la definición del autor entran los factores de μ+1, los de los sucesivos términos de la onda hasta el primer par inclusive y el primo 3. Es una afirmación sobre una sola trayectoria. [Artículo en *Uniform Distribution Theory*, copia del 9 de noviembre](https://arxiv.org/abs/2611.14569).

**Lectura del primer paso.** Si todos esos primos pertenecieran a un conjunto finito S, entonces los dos enteros consecutivos

    u = T(μ) = (3μ+1)/2,       u+1 = 3(μ+1)/2

tendrían todos sus factores primos en S. La primera expresión usa el primer paso de la onda y la segunda sólo los factores de μ+1 y el 3. Para S fijo, Størmer da finitud de tales pares consecutivos. Como μ queda determinado por u, sólo habría finitos mínimos distintos. Una trayectoria divergente no repite valores y el teorema 1.2(ii) le da infinitas ondas. Con esta definición de primos generados, el argumento obtiene la infinitud sin usar la cota de alturas de 1.2(iii). Cotejo independiente: al normalizar por u+1 se obtiene la ecuación de S-unidades u/(u+1) + 1/(u+1) = 1. En el ejemplo del artículo μ=19, los enteros consecutivos son 29 y 30. Aplicación escrita de un teorema clásico, sin formalización Lean ni reivindicación de novedad. [Definición y teorema 1.2](https://arxiv.org/pdf/2611.14569) · [Lehmer, *On a problem of Størmer*](https://doi.org/10.1215/ijm/1256067456).

Para implicar MuroB todavía haría falta relacionar la aparición de esos primos con un descenso de 3 elevado al número de pasos impares por debajo de 2 elevado al número total de pasos. La finitud de Størmer se aplica a cada S fijo y permite que S crezca a lo largo de una órbita. Tampoco excluye circuitos.

## Navier–Stokes

La construcción publicada por OpenAI produce una singularidad en tiempo finito en tres dimensiones con fuerza externa suave y energía cinética acotada. La fuerza forma parte de los datos que se construyen. Para realizar una secuencia infinita de paridades de Collatz hay que demostrar que procede de un único entero inicial positivo. No encontramos en el resultado de fluidos una restricción que imponga esa condición aritmética; una descripción por escalas no permite deducirla. [Manuscrito y anuncio](https://openai.com/index/navier-stokes-solution/) · [Enunciados y certificados](https://github.com/openai/NavierStokesAndEuler).

## Visitantes menores y coste inverso

En *Extremal stopping-time coefficients for Collatz*, David Leen atribuye a O. J. Said Duran la primera prueba pública de la coalescencia de Gao. Indica que no repitió aquella compilación Lean y que en este preprint toma la coalescencia de su propia demostración. Esta mención identifica el artículo y el resultado citados. [Leen, apartado de hipótesis y dependencias](https://doi.org/10.5281/zenodo.23268829).

El trabajo de Lean Assurance Lab del 25 de noviembre combina resultados de Leen, Weaver y Wren sobre caminos inversos y analiza un visitante sujeto a 2a+1<m. De allí usamos la imagen pequeña a tiempos tardíos, los pesos cuadrados y, para una cota asintótica, la frecuencia óptima en la peor raíz. En Vicuñas la pregunta es por todo a<m. Esto cambia el intervalo del primer sitio y permite una cota conjunta durante una rampa. [Fuente, §§2–5](https://rstation.ai/problems/collatz/papers/229/v1) · [Visitantes en la rampa](RAMPAS_SIN_TOPE.md) · [Coste exacto](COSTO_PRIMER_PASO.md).

La [auditoría de antecedentes y certificados](AUDITORIA_EXTERNAS.md) coteja la criba de Barina, la densidad de Weaver y las dependencias formales de los corolarios.

El [preprint de diciembre de Lean Assurance Lab](https://rstation.ai/problems/collatz/papers/265/v1) usa la ley de primera llegada de Leen para contar pares que pasan por un punto fijo con igual fecha y grado. En [Perdices](../exploracionriemann20261122/LLEGADAS_COMUNES.md) se eligen los impares de una misma órbita y se calcula cuándo varios de sus múltiplos por potencias de dos llegan al mismo destino con ganancia real y coeficiente contractivo.
