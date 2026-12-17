# Ratón, Leonas, Cigarras y Vicuñas · Regreso de la primera marca a un nivel bajo

17 de diciembre de 2026 · C189, B180 y A179 · [Visibilidad](VENTANA_MARCAS.md) · [Espera](ESPERA_MARCAS.md) · [Evidencia](evidencia_regreso_marcas.txt)

Usar T(x)=x/2 para x par y (3x+1)/2 para x impar, prolongado tras 1. Sean 1≤Y≤X≤M enteros, K=M/X y h=⌊log₂ X⌋. Para z=27u+20, u≥0, con 8z>9M+7, definir

- J(z) como la fecha más temprana en que algún x≤X tiene a z por primera marca exterior, buscando desde la fecha 2 inclusive,
- R(z) como la primera fecha k≥0 con Tᵏ(z)≤Y, contada desde z.

Las fechas ausentes son infinitas. Para n≤h contar Wₙ(X,M,Y) índices distintos con J+R≤n. La marca compartida por una componente determina su segunda parte entera. Si el mínimo m es mayor que Y, el regreso garantiza una caída estricta de m, aunque su visita a z pueda ser posterior a J.

## Ley del plazo conjunto

Sean a=ln K, b=ln(M/Y), μ=(3/4)ln 3−ln 2, ν=ln 2−(1/2)ln 3,

    j₀=a/μ,     k₀=b/ν,     s₁²=3(ln 3)²a/(16μ³),    s₂²=(ln 3)²b/(4ν³).
    η=μ/ln 2,   d=ν/ln 2.

Suponer ln K/ln X→λ con 0<λ<η y ln Y/ln X→q con 0<q≤1. Si (n−j₀−k₀)/√(s₁²+s₂²)→t en la recta ampliada, entonces

    Wₙ / (X/K) → c κ Φ(t).

La prueba es escrita. Se conservan las constantes y la distribución normal estándar de la [ley de visibilidad](VENTANA_MARCAS.md). En particular, a M=⌊X^(1+λ)⌋, Y=⌊X^q⌋ y n=h, el límite es cκ, cκ/2 o cero según que

    λ/η + (1+λ−q)/d

sea menor, igual o mayor que uno.

## Rectángulos con margen

Tomar w=⌈h^(1/4)⌉. Para fechas j,k≥0 con j+k≤h−w se pueden combinar la condición J≤j y cualquier prueba de los k bits de paridad desde z. En efecto, en una banda fija de z/M se ensaya en orden inverso un primer cruce de D de orden K. Si ocurre en i≤j con r impares, su período ternario es 3^(r+3)≤(81/2)D·2ⁱ. Unir por el teorema chino del resto las clases admitidas con las de paridad de período 2ᵏ. El período común es O(M 2^(−w)) por ser anidadas las potencias de tres. En cada banda las frecuencias se trasladan con error relativo o(1).

La prueba para J≤j de la [ventana](VENTANA_MARCAS.md) se aplica igual. Las exclusiones por filtros tardíos y por z>AM se pueden hacer sin imponer el test binario, con pérdidas arbitrariamente pequeñas frente a X/K. Queda el factor de la ley uniforme de las k paridades, independiente de la ganancia inversa en el cálculo de masas.

Escribir Sᵢ=i ln 2−rᵢ ln 3 para el paseo de esos bits, con rᵢ impares hasta i. Si M<z≤AM, alcanzar Y en k pasos o menos exige máx Sᵢ≥b y basta máx Sᵢ≥b+ln(A+1), pues

    z exp(−Sᵢ) ≤ Tⁱ(z) < (z+2^k)exp(−Sᵢ),      0≤i≤k.

Como en [el segundo reloj](RELOJ_MINIMOS.md), para (k−k₀)/s₂→v los dos cruces tienen probabilidad límite Φ(v). Se usa el teorema central del límite y que máx Sᵢ−Sₖ está acotado en probabilidad por la estimación geométrica del paseo invertido. Los límites infinitos siguen por monotonía en la prueba con bits justos. Por ello, para (j−j₀)/s₁→u, la cuenta con J≤j y R≤k, dividida por X/K, tiende a

    c κ Φ(u)Φ(v).

También se permite cambiar Y por un nivel con logaritmo diferente en o(√h), conservando Y<M. La comparación necesita 2ᵏ≤M, sin otra relación entre el nivel de regreso y X.

## La diagonal del plazo

La suma de los dos plazos puede alcanzar h. Hay que justificar el paso de los rectángulos a la diagonal porque allí el producto de los períodos podría ser grande.

Restringir (J−j₀)/s₁ a [−B,B]. El resto entre los visibles hasta h cuesta una proporción arbitrariamente pequeña al crecer B por λ<η y la ley de J. Dividir en intervalos con fechas enteras l<J≤j y j−l≤ε√h+2. Si n−l<0 la contribución es vacía. Para la cota inferior pedir R≤n−j−w. Para la superior, si R≤n−l, entonces se alcanza

    Y' = 2^(j−l+w) Y     en a lo sumo n−j−w pasos.

Esto se debe a T(x)≥x/2. Si el plazo acortado es negativo tampoco había regreso, pues n−l<j−l+w=O_B(√h) y se requieren al menos log₂(M/Y) pasos, de orden h. [RegresoMarcas](RegresoMarcas.lean) prueba el acortamiento, los dos criterios de cruce y la cota del período conjunto.

Ambas estimaciones se calculan por diferencia de rectángulos hasta j y l con el mismo test de regreso. Para ε fijo la diferencia de centrado al usar Y' es a lo sumo (ε√h+w+2)ln 2/ν. Tras dividir por s₂ equivale a O(ε)+o(1). Por continuidad uniforme de Φ, el error total se controla por la oscilación del factor de regreso multiplicada por las masas de los intervalos del primer reloj, que suman a lo sumo uno en el límite normalizado por cκ. Se puede tomar una malla fija en unidades de s₁ porque s₁/√h y s₂/√h tienen límites positivos. Tomando ε→0 y B→∞ queda la probabilidad de que la suma de dos normales centradas independientes con esas escalas no supere el plazo centrado. Es Φ(t), incluidos t=±∞.

## Consecuencia para los mínimos

Sean p=log₃ 2, β=H₂(p) y

    λ₀ = (1+(1/β−1)/d) / (1/η+(1+1/β)/d) ≈ 0,08254326.

Fijar 1−β<λ≤λ₀, M=⌊X^(1+λ)⌋ e Y=⌊X^q⌋ con q=(1−λ)/β<1. De las primeras marcas visibles hasta h, una proporción tendente a uno si λ<λ₀ y a 1/2 si λ=λ₀ regresa a Y dentro del plazo conjunto. Entre ellas hay o(X^(1−λ)) mínimos m≤Y por la [cota de mínimos pequeños](ESPERA_MARCAS.md),

    O(Y^β/(ln Y)^(3/2) + Y²/M).

Para todos los demás el regreso da una caída estricta. Por la [cota de esperas disjuntas](ESPERA_MARCAS.md) se pueden quitar además los que tardan demasiado en ver la marca. Con δ=(1+λ)β−(1−λ)>0, hay O(X^(1−λ)/(ln X)^(3/2)) marcas distintas cuyos mínimos tardan más de X^δ/2 en llegar. En efecto los términos de borde O(h²) se absorben y el presupuesto es O(M^β/(ln M)^(3/2)). El regreso añade a lo sumo h pasos.

En consecuencia al menos (cκ−o(1))X^(1−λ) mínimos bajan antes de X^δ pasos en el intervalo abierto. En λ₀ se conserva (cκ/2−o(1))X^(1−λ). Por ejemplo, λ=0,08 permite δ<0,106. Para λ≤1−β positivo ya se tiene la [cuenta con caída antes o en h](MINIMOS_ESCALA.md). La cota en λ₀ sólo aprovecha regresos a un nivel fijado de antemano.

## Contraste finito

    python3 -B control_regreso_marcas.py --techos 32 127 16384 1048576 --factores 2 4 8 --divisores 1 2 4

El [control](control_regreso_marcas.py) calcula los mínimos por las cuatro bajadas en ambos sentidos, compara la primera fecha conjunta con J+R y verifica las cotas de cruce y la transferencia de la caída. Con X=524288, M=1048576 e Y=131072 se ven 8585 índices, regresan a tiempo 3243 y en 3078 de éstos el mínimo supera Y. Son verificaciones de fechas y no miden la constante asintótica.
