# Palomas, Lobas y Perdices · Cuántas continuaciones conservan la altura

[Dos entradas](SIETE.md) · [Fechas exactas](TERNAS.md) · [Cálculo](control_tasa_siete.py) · [Vectores](evidencia_tasa_siete.txt) · [Desigualdades en Lean](TasaSiete.lean)

Se conserva el dominio de [distancia siete](SIETE.md). h es el número de pasos adicionales tras el prefijo obligatorio de j=27 o 16 pasos. Se cuentan por igual las palabras que llegan a la primera fusión equilibrada en el paso j+h. El grafo común tiene 20 estados con dos divisiones compartidas pendientes y tres de salida. Escribir F₂₀ y F₂₉ para la condición de pendiente izquierda ≥1 en todos los prefijos desde cada origen.

**Las continuaciones con F₂₉, las que cumplen F₂₀ pero pierden F₂₉ y el total tienen el mismo orden Θ(λʰ)**, con

    1,303321876 ≤ λ ≤ 1,303321877.

Dentro de cualquiera de las dos familias con F, la proporción que conserva también un techo fijo en ambas pendientes decrece al menos exponencialmente. Esto no excluye las [ternas con muchas realizaciones](TERNAS.md). Los universos de [Palomas](../../minorizacion.py) y [Lobas](../../matriztransferencia.py) sin las restricciones de las dos entradas son mayores. Estas tasas sólo se aplican a los 23 estados indicados.

## Dos matrices sobre las mismas flechas

Usar el subgrafo interior de 20 estados. M suma las dos posibles continuaciones de un paso que permanecen dentro, contando una sola cuando hay una. Mide el número de palabras. En la segunda matriz R se pondera la entrada izquierda par con √2 y la impar con √(2/3). Una palabra de l pasos con s impares pesa (2ˡ/3ˢ)^(1/2), la inversa de la raíz de su multiplicador de pendiente.

El [programa](control_tasa_siete.py) comprueba que M³⁰ tiene todas sus entradas positivas y da dos vectores positivos u,v. [Lean](TasaSiete.lean) comprueba por fila las siguientes desigualdades para la lista explícita de aristas y las comparaciones de enteros que acotan las raíces.

    1,303321876 u ≤ Mu ≤ 1,303321877 u,       max u / min u < 7
    Rv ≤ 1,302067 v,                          max v / min v < 21.

En la segunda se sustituyen las raíces por los mayorantes racionales 1414213563/10⁹ y 816496581/10⁹. El orden entre las coordenadas es componente a componente. Por positividad, la suma de pesos de todos los prefijos interiores de longitud l desde cualquier estado es ≤21rˡ, con r=1,302067. La identificación del grafo y el argumento asintótico se hacen por escrito.

## Existencia de una tasa común

Sea P(l) el máximo de las sumas de fila de Mˡ. Cada suma de fila está entre P(l)/A y P(l) para una constante A. Para l≥30 basta multiplicar por M³⁰ y comparar sus entradas máximas y mínimas. Los primeros 30 casos se absorben aumentando A. Así

    P(i)P(j)/A ≤ P(i+j) ≤ P(i)P(j).

Por la desigualdad superior las raíces de P(l) tienden al ínfimo λ. Basta escribir l como múltiplo de cualquier bloque fijo más un resto y tomar límite superior. Iterando la desigualdad inferior por múltiplos de l se obtiene P(l)≤Aλˡ. El encaje de Mu sitúa λ en el intervalo anunciado.

La única salida desde el interior pasa por (1,4) de menor peso izquierdo. Una vez fuera, a longitud restante fija hay a lo sumo una continuación hasta la fusión. Sumar sobre las fechas de salida da O(λʰ). Desde cada estado hay un camino interior fijo de 30 pasos al estado de salida, y después bastan tres para completar. Esto da la cota inferior incluso antes de imponer F.

## Por qué conservar al impar no cambia el orden

Para entrar a (1,11) por ambas entradas usar la letra 0. Los dos niveles admiten el bucle 101, que aumenta el nivel por 9/8 sin perder F. Para conservar F₂₀ habiendo perdido F₂₉ usar en cambio 011011100101. La pérdida se produce en la letra once y se llega al mismo estado con pendiente de la primera entrada mayor que 4/3. Los cálculos de [umbrales](control_umbral.py) verifican ambas rutas.

En cada caso intercalar un número fijo de bucles 101 hasta tener pendiente al menos W, tan grande como se necesite. Mirar todos los caminos interiores de longitud l desde allí. El número que en el paso i baja de T=2³³ está acotado por

    21·√(T/W)·rⁱ·Aλ^(l−i).

En efecto el peso de cada prefijo malo es mayor que √(W/T) y quedan como máximo Aλ^(l−i) continuaciones. Sumar en i da O(√(T/W) λˡ) porque r<λ. Elegir W una vez para que quede al menos la mitad de los caminos. Cada superviviente admite los 30 pasos de conexión y los tres de salida, pues 33 mitades seguidas todavía respetarían F. Ajustar l al plazo pedido. Esta construcción da Ω(λʰ) en cada una de las dos categorías disjuntas para todo h suficientemente grande.

## Al poner un techo

Si la pendiente izquierda final no supera B≥1, el peso del sufijo completo es al menos 1/√B porque se entra con pendiente mayor que uno. Incluso incluyendo las salidas, la suma de pesos es O(rʰ). Tras abandonar el interior sólo hay un bucle de impares de factor de peso √(2/3)<1 y una cantidad acotada de pasos restantes. Se suma una serie geométrica por instante de salida.

En ambas entradas con F, la proporción con pendiente final ≤B es por tanto O(√B (r/λ)ʰ). Esto cubre también un techo en todos los prefijos y un techo real de Bn en la llegada por la no negatividad del término aditivo. Incluso con B=(1001/1000)ʰ la proporción decrece exponencialmente, pues 1001·1302067²<1000·1303321². Son fracciones entre palabras de igual plazo en cada familia.

## Todos los órdenes con altura acotada

Hay una consecuencia de [Perdices](../perdices20261007/COMPLEJIDAD.md) para una trayectoria individual. Si F se conserva y las pendientes de los dos lados están acotadas por B fijo, entonces

    H = O_B(n^(8/21)).

La cota [logarítmica previa](COSTE.md) trataba sólo una elección determinista de bucles. Aquí se permiten todos los caminos de las dos familias. El izquierdo está siempre entre n y B(n+H/3) por la identidad telescópica y F. Tomar d=⌈log₂(B(n+H/3))⌉. Cada ventana de d pasos de la parte común tiene multiplicador izquierdo ≤B, pues empieza con pendiente ≥1. Desde cada estado hay O(√B rᵈ) ventanas posibles por el mismo conteo ponderado, admitiendo también finales de ventana anteriores a la fusión.

Una ventana fija el sitio izquierdo módulo 2ᵈ por paridades y por tanto lo determina del todo en el intervalo positivo indicado. Con el estado orientado determina también el derecho. Repetir el par habría adelantado la primera igualdad. Contando comienzos y dejando aparte los primeros j y los últimos d, se obtiene

    H ≤ j+d+O(√B rᵈ) = O_B((n+H)^(8/21)),

ya que r²¹<256. Si H>n, esta última desigualdad acota H en función de B. En el resto de casos da el resultado directamente. Un techo físico Bn para los dos sitios implica también el de pendientes. El argumento no se extiende aquí a trayectorias arbitrarias de Collatz.

## Reproducción

    python3 -B control_tasa_siete.py --salida /tmp/TasaSiete.lean
    cmp TasaSiete.lean /tmp/TasaSiete.lean
    lean TasaSiete.lean

Lean 4.32.2. La consulta de axiomas de filas sólo muestra propext y la de factores no muestra axiomas.
