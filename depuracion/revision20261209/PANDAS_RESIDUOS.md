# Pandas y la pregunta de Gao sobre la altura

9 de diciembre de 2026. Si dos vecinos llegan por primera vez a 1 en el mismo número de operaciones, ¿han hecho el mismo número de divisiones por dos? Nikzad, Frinkle y Bagherzadeh ya deducen una respuesta afirmativa en su corolario 3.6. Para esta pregunta concreta encontramos dos maneras de usar menos de su demostración. Ambas conservan una hipótesis externa de cobertura. [Artículo, §§2.2–3.1 y apéndice 1](https://hexagonmath.org/pdf/2611.00033v1).

## Enunciado y notación

En el mapa clásico, la altura es el número de operaciones hasta la primera llegada a 1. Usamos también el mapa abreviado T, que divide por dos cada entrada par y aplica (3x+1)/2 a cada impar. Así, un paso de T cuenta una división y cada entrada impar cuenta además una operación 3x+1. Para una semilla positiva que llega a 1, sean E sus divisiones y O sus entradas impares. Su residuo ρ = 2ᴱ/(3ᴼ n) es el producto de los factores 1+1/(3x) de esas entradas. La identidad se obtiene multiplicando cada paso de T y cancelando extremos. Cada impar es mayor que 1 y aparece una sola vez. En la semilla 1 el producto vacío vale 1.

El teorema previo de Pandas dice que basta ρ < 4 en todas las primeras llegadas para obtener la igualdad de divisiones en cada par de igual altura. Con ello también coinciden las operaciones impares, por sustracción. Trabajamos en cada trayectoria individual, sin promedios ni ley de probabilidad. [Teorema de Pandas](../pandas20260930/Pandas.lean).

Escribimos D = 28 019 077 177 231 758 495. Cortamos en la primera entrada y ≤ D, que existe en toda trayectoria considerada. Si n ≤ D, el prefijo está vacío. El registro (34) que asumen los autores da altura clásica ≤ 2456 para cada y de 1 a D inclusive. Cada impar anterior a 1 necesita su propia división posterior, de modo que hay a lo sumo 1228 impares en la cola desde y. El registro (35), relativo al residuo en las semillas menores que 2³², se puede omitir en las dos deducciones siguientes.

## Primera vía: ordenar los impares de la cola

Sean x₁ < … < xₘ los impares de la cola, reordenados. Como xⱼ ≥ 2j+1, el factor de rango j es a lo sumo (6j+4)/(6j+3). Para cada j ≥ 1 se cumple

    j (6j+4)⁶ ≤ (j+1)(6j+3)⁶.

La diferencia entre derecha e izquierda es 729 + 5381j + 15624j² + 22140j³ + 15120j⁴ + 3888j⁵. Multiplicando las desigualdades y cancelando los índices intermedios se obtiene **ρ_cola⁶ ≤ m+1**, también para m = 0.

Para el prefijo anterior a y, todas las entradas son distintas y mayores que D. El lema 2.20 del artículo afirma que la suma de los recíprocos de sus impares es menor que 9/50. Por tanto la suma de los a = 1/(3x) es menor que 3/50. Para a ≥ 0 y A = Σa < 1 se tiene Π(1+a) ≤ 1/(1−A). En efecto, 1/(1+a) ≥ 1−a y Π(1−a) ≥ 1−Σa por inducción. Así, ρ_prefijo ≤ 50/47.

En conjunto, ρ⁶ ≤ (50/47)⁶(m+1). Como 2825 < (94/25)⁶ < 2826, **bastan 2824 impares** desde la entrada en [1,D] hasta 1. El registro (34) da 1228. Bastaría incluso esta hipótesis más débil: para cada semilla y ≤ D que sí termina, su cola tiene a lo sumo 2824 impares. Esta vía prescinde de todo censo de residuos, incluido uno pequeño. El lema alto 2.20 y la cobertura de la cola son entradas externas.

La [vía posterior mediante balances](PANDAS_SIN_RECORDS.md) cierra esta dependencia con datos locales.

## Segunda vía: prescindir del cómputo principal del apéndice 1

Conservamos (34). Usaremos sólo el lema combinatorio 2.14 del artículo para el tramo alto. Para toda trayectoria finita anterior a la entrada en [1,D], mostraremos que la suma de recíprocos de los impares es menor que 21/10. Esta precisión más modesta basta para Pandas.

Sea N la longitud abreviada del tramo y sea x su entrada impar en la posición i, con 0 ≤ i < N. Escribamos j = ⌊log₂ x⌋ ≥ 64. Si i+j ≥ N, en esa franja sólo hay j posiciones finales posibles y cada recíproco es menor que 2⁻ʲ. Sumando todas las franjas, su contribución es a lo sumo 130/2⁶⁴. Esto cubre también los tramos vacíos o de un solo paso.

Para los demás impares, Nⱼₛ cuenta los que tienen s impares entre las j entradas empezando en x. El lema 2.14 da Nⱼₛ ≤ C(j−1,s−1) y Σⱼ Nⱼₛ ≤ 2·3ˢ⁻¹. La primera cota cuenta elecciones de las s−1 posiciones impares después de la inicial. Para la segunda, los extremos canónicos para un mismo s pertenecen a (3ˢ,2·3ˢ) y son coprimos con 3. Si dos extremos coincidieran en la trayectoria, estarían en el mismo instante. El bloque que empieza antes incluiría al menos una entrada impar adicional.

Se puede comprobar el rango del extremo directamente. Escribiendo x = 2ʲ+u, se tiene 0 < u < 2ʲ. En el paso k ≤ j, la diferencia de las dos trayectorias es 2^(j−k)·3^sₖ, donde sₖ es el número de impares ya recorridos. Hasta k < j esa diferencia es par, así que se usa la misma rama. Por inducción, Tᵏ(u) ≤ 2^(j−k)·3^sₖ−1: en la rama par se redondea hacia abajo y en la impar se usa 3(A−1)+1 = 3A−2. En k = j esto sitúa Tʲ(x) en el intervalo indicado. El primer paso impar quita el factor 3 y las ramas siguientes no lo reintroducen. Además, una palabra de paridades determina una sola semilla en la franja: la fórmula afín para dos semillas con la misma palabra da 2ʲ·(Tʲ(x)−Tʲ(x′)) = 3ˢ·(x−x′), luego 2ʲ divide x−x′.

- **64 ≤ j ≤ 512.** En cada fila s, repartir su capacidad 2·3ˢ⁻¹ en orden creciente de j, sin exceder C(j−1,s−1) por celda, da la mayor suma permitida con pesos 2⁻ʲ. Desplazar una unidad a una celda anterior con espacio sólo aumenta la suma. El numerador entero con denominador 2⁵¹² da una cota menor que 201/100. El verificador la recalcula por sumación parcial, usando que la capacidad acumulada hasta j es el mínimo entre el cupo de la fila y C(j,s)−C(max(64,s)−1,s).
- **j > 512.** Para s ≤ 3j/5, sumar las capacidades de las filas en esa columna da una contribución ponderada ≤ (3^(3/5)/2)ʲ. Para s > 3j/5, multiplicar cada binomial por (3/2)ˢ y aplicar el binomio da una cota (3/5)·[(5/4)(2/3)^(3/5)]ʲ. Ambas bases son menores que 981/1000, como se comprueba elevando a quinta potencia. El resto es inferior a 2·(981/1000)⁵¹³/(1−981/1000) < 1/100.

Sumando las dos zonas y la frontera resulta menos de 21/10. Después de y detenemos el tramo medio en la primera entrada z < 2048, incluida y si corresponde. Hasta esa entrada contribuyen a lo sumo 1228/2048 los recíprocos de los impares. Así, la suma alta y media es menor que 3. Como 1+t ≤ exp(t), su producto de factores es menor que e < 3. La última desigualdad se ve en la serie de e comparando k! con 2^(k−1) para k ≥ 2, estrictamente para k ≥ 3.

En [1,2048) las 2047 semillas llegan a 1. Su máximo exacto de ρ es 2⁶¹/(3³²·993) < 4/3, alcanzado en 993 y 1986. Multiplicar los tres tramos da **ρ < 3·(4/3) = 4**. Esta deducción usa (34), el lema 2.14 y los dos controles racionales reproducibles. Prescinde tanto de (35) como del lema 2.20 y de su recuento de cortes de paridad. Tampoco exige que una órbita permanezca por debajo de D después de su primera entrada.

## Evidencia y límite

- [Cotejo de los productos y las dos convenciones de pasos](verificar_pandas_impares.py). Ejecutar `python3 -B depuracion/revision20261209/verificar_pandas_impares.py --maximo 2047 --umbral 2048 --pasos 1000`. Con `--maximo 4096 --umbral 64 --pasos 1000` se prueban también las cuatro combinaciones en que prefijo y cola contienen o carecen de impares. Todas las comparaciones de cotas se hacen con enteros o fracciones.
- [Cálculo de las franjas y el resto infinito](verificar_filas.py). Ejecutar `python3 -B depuracion/revision20261209/verificar_filas.py`. Sólo el rectángulo 64…512 se evalúa por enumeración de celdas. El resto infinito queda cubierto por la serie geométrica escrita arriba.
- [Desarrollo Lean del núcleo de la primera vía](PandasImpares.lean). Se recompilaron Pandas y los cinco teoremas nuevos en Lean 4.32.2. `#print axioms` devolvió únicamente `propext`, `Classical.choice` y `Quot.sound`. Los datos de entrada de `gao` son los factores del prefijo y los impares ordenados de la cola con su cota por rango. La identificación de esos datos con el corte orbital y la segunda vía tienen prueba escrita. El lema externo y el registro (34) no se han recertificado en el laboratorio.

La conclusión se refiere a pares con igual altura finita. La cuestión de si cada entero llega a 1 sigue abierta. Para independizar la segunda vía del registro (34) bastaría acreditar el presupuesto de impares hasta la primera entrada por debajo de 2048 para las semillas que terminan en [1,D]. La cota escrita sigue dando suma menor que 3 con hasta 1843 impares en ese tramo.
