# Pandas y Perdices. Cuánto puede crecer el producto corrector en una fuga

Sí se aplica el certificado de Pandas. Para una órbita positiva inyectiva del atajo T, sea x₀=n, xⱼ=Tʲ(n), Pₖ=3^(número de entradas impares antes de k)/2ᵏ y Rₖ=xₖ/Pₖ. En particular se cubre toda hipotética fuga pura. Una órbita inyectiva nunca llega al ciclo de 1. La cobertura local de Pandas prueba que **todo valor menor que V=3·2³¹ alcanza 1**. Así cada entrada de cada tramo de esta órbita es distinta y ≥V, incluidas las de toda cola que se reinicie en xₖ. El certificado para el tramo alto admite un extremo arbitrario. [Hipótesis y cobertura de Pandas](PANDAS_ENTRADAS.md) · [Inyectividad, producto y límite de Colisiones](../perdices20261007/COLISIONES.md).

En un paso par el cociente Rₖ₊₁/Rₖ es uno; en uno impar vale 1+1/(3xₖ). Multiplicar identifica exactamente Rₖ/n=ρ. La [nota previa de Pandas](PANDAS_MINIMOS_SUFIJO.md) ya aplicaba la cobertura de 3·2²² a los prefijos que nunca llegan a 1. Con el corte mayor, el certificado logarítmico de 31 da el racional C=0,171603867936… y cada prefijo satisface log ρ≤C. El [verificador](verificar_pandas_fuga.py) coteja el racional de las dos recursiones de la rejilla, verifica C<42901/250000 y dos cotas racionales para exp(C)<19/16.

**Consecuencias.** Colisiones da Rₖ creciente con límite ξ. Por el margen anterior, para todos los inicios n de una órbita positiva inyectiva,

    n ≤ Rₖ ≤ ξ ≤ exp(C) n < 19n/16.

Además, el producto desde xₖ hasta xₖ₊ⱼ es Rₖ₊ⱼ/Rₖ, por lo que ξ/Rₖ≤exp(C). Para la cola de Perdices se obtiene

    1 ≤ ξ Pₖ−xₖ ≤ (exp(C)−1)xₖ < 3xₖ/16.

La cota inferior es la de [Cola](../perdices20261007/COLA.md). Colisiones ya acotaba ξ por n·exp(2¹⁰⁰) y Perdices ya daba convergencia relativa a cero a lo largo de la misma órbita. Aquí se mejora la constante uniforme, incluso al reiniciar en un instante arbitrario.

**Una segunda cota para la misma trayectoria.** En cada impar x≥V, log(1+1/(3x))≥1/(3x+1), de donde 1/x≤(3+1/V)log(1+1/(3x)). Toda entrada par pertenece al bloque que termina en el siguiente impar y: una división entre dos repetida alcanza un impar en tiempo finito. Los valores de ese bloque son 2ʳy,…,2y,y y sus recíprocos suman menos de 2/y. Sumando los bloques disjuntos resulta

    suma desde j=0 hasta infinito de 1/xⱼ ≤ 2(3+1/V)C < 103/100.

El control de la suma por logaritmos vale primero en prefijos y pasa al límite por monotonía. El certificado expresa una condición obligatoria para una fuga. Una trayectoria cuyos valores crezcan con suficiente rapidez es compatible con estas desigualdades; la exclusión universal sigue abierta. Para un ciclo no trivial puede aplicarse el presupuesto a **una** vuelta de entradas distintas. Repetir vueltas violaría esa hipótesis.

[Comprobación racional y de la identidad paso a paso](evidencia_pandas_fuga.txt) · [Paso al límite y cota relativa en Lean](PandasFuga.lean). La aplicación orbital de la cobertura y la agrupación en bloques tienen prueba escrita.
