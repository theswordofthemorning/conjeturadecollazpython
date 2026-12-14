# Cuánto tarda el mejor salto cuando se admiten todos

[La segunda imagen y la rama de 20](SEGUNDA_IMAGEN.md) · [Separación en Lean](RelojesLibres.lean) · [Reunión tardía](DemoraComun.lean) · [Mínimo exacto](MinimoLibre.lean) · [Control](control_rama_veinte.py) · [Evidencia](evidencia_rama_veinte.txt)

## Resultados

T divide al par entre dos y lleva el impar a (3x+1)/2. Sea R(x)=9x+2. En y>0 definimos el coste

    m(y) = mín { máx(i,j) | d≥1, i,j≥0, Tⁱ(y)=Tʲ(Rᵈ(y)) }.

Si el conjunto es vacío ponemos m(y)=∞. Los relojes cuentan pasos de T desde cero. El índice de R y la distancia d se miden por separado. Se admiten **todos** los enteros d positivos, sin tope y sin condición de peso.

- Para toda semilla x≥0 y A≥1, cada intervalo de 2^(A−1) índices desde N≥A+1 contiene un n con m(Rⁿ(x))>A.
- Para toda semilla x≥0 y A,D≥1 hay un L>A para el que cada intervalo de 2^(L−1) índices desde N≥A+1 contiene un n con m(Rⁿ(x))>A y **reunión simultánea** de Rⁿ(x) con sus D sucesores al paso L. Se puede tomar L≤C_D, donde C₀=A y C_(d+1)=23C_d+100.
- Para toda semilla par x≥0 y A≥4, cada intervalo de 2^(A+1) índices desde N≥A+4 contiene un n con **m(Rⁿ(x))=A+2**. El salto 1 lo alcanza en los relojes (A+2,A+2).

Los intervalos cuentan el extremo N y excluyen N más la longitud. En cada rama par, incluida la de 20, **cada coste entero a partir de 6 ocurre infinitas veces**. Los dos últimos resultados garantizan encuentros reales. La exclusión inicial tampoco se elude eligiendo d después de conocer y. Los tres resultados dejan abierta la existencia de encuentros para todas las posiciones.

## La desigualdad que quita el tope de siete

Sea h=1 o 2. Para imitar a −h escribimos y+h=2^A t, con y>0. El salto d imita a −z, donde

    z=(9^d(4h−1)+1)/4,     4^d h < z ≤ 9^d h     para d≥1.

La cota inferior se sigue de 2·4^d≤9^d y 4h−1≥3h. Para la dinámica de magnitudes negativas U(a)=−T(−a), denotemos por u y s la posición y el número de salidas impares tras i pasos desde h. Desde z usamos w,p en j pasos. Por inducción sobre los pasos,

    2^p z ≤ 2^j w ≤ 3^p z,      2^s h = 2^i u,      u≤2.

En efecto, U(a)=a/2 en pares y (3a−1)/2 en impares. La igualdad para h usa que el único impar visitado es 1. Supongamos que i,j≤A dan el mismo valor Y. La imitación de las paridades implica

    Y+u = 2^(A−i) 3^s t,
    Y+w = 2^(A−j) 3^(p+2d) t.

Aunque z crezca con d, en un encuentro la segunda igualdad y 2^j w≤3^p·9^d h dan

    w(y+h) ≤ h(Y+w),     de donde     wy ≤ hY.

Como Y≤2^i y, basta t>2^i h para tener w<t y también u<t. Las dos igualdades módulo t fuerzan u=w. La unicidad de las potencias de 2 y 3 da i=j y s=p+2d. En consecuencia 2^p z≤2^i u=2^(p+2d) h, en contradicción con z>4^d h. Esto prueba [Libres.separar](RelojesLibres.lean).

En particular, bastan 2^A | y+h e y≥2^(2A+1). La desigualdad estricta en t se obtiene sumando h antes de dividir. Para encontrar y en cualquier rama usamos 4Rⁱ(x)+1=9ⁱ(4x+1). Las potencias de 9 recorren todos los residuos 1 módulo 8 a módulo 2^(A+2) en 2^(A−1) pasos. Así se alcanza −h módulo 2^A eligiendo h según la paridad de la semilla. La altura ya es suficiente en el índice A+1. Véanse [Banda.acotado](BandaSiete.lean) y [Libres.cada_rama](RelojesLibres.lean).

## Cómo garantizar una reunión posterior

Partimos de la clase 2^A−h módulo 2^A. El teorema [Dirigir.todos](SieteEnClase.lean), con pendiente impar 1, da una subclase r módulo 2^L, con A≤L≤C_D, que identifica al paso L cada y de esa clase con los D siguientes. La clase conserva los bits que dan la separación. El mismo recorrido de potencias de 9 a precisión L encuentra un representante en cada intervalo de longitud 2^(L−1). Como el salto 1 se reúne, la separación obliga a L>A. [Libres.tardios](DemoraComun.lean).

## El paso adicional y la igualdad exacta

Tomemos h=2, A≥4 y

    y+2=2^A t,    t>24·2^A,    3^(A−2)t ≡ 3 módulo 4.

En particular t es impar. Al paso A la primera órbita vale 3^(A−1)t−1 y es par. Al paso A+1 tiene el doble de su valor más uno igual a 3^(A−1)t.

Queda excluir una reunión con un reloj A+1. Desde la posición Z del visitante en A se tiene Z+w=3^b t con b=p+2d. En el paso siguiente queda

    2T(Z)+u′ = 3^c t,
    u′=w si Z es par,    u′=3w−1 si Z es impar.

Si hay encuentro, en el instante k=mín(j,A) el visitante tiene valor a lo sumo 2Y. La desigualdad anterior aplicada al visitante da w·y≤2Tᵏ(Rᵈ(y))≤4Y. Así w≤8·2^A y u′≤3w<t. Para el lado inicial la constante duplicada en cualquier instante hasta A vale como máximo 4.

Si sólo un reloj es A+1, las constantes en las ecuaciones duplicadas deben coincidir módulo t y por tanto ser iguales. El coeficiente de t es impar en el reloj A+1 y par en el otro, imposible. Si ambos son A+1 se requiere u′=1. El visitante venía de un par, igual que la primera órbita, y ambos ya coincidían en A. Esto prueba la exclusión hasta A+1 inclusive. [Libres.un_paso](MinimoLibre.lean).

Para d=1 se tiene z=16 y U⁴(16)=1. Por eso las posiciones en A son 3v−1 y v−1 con v=3^(A−2)t. Dado que v≡3 módulo 4, coinciden dos pasos después. El mínimo sobre todos los saltos es A+2. La condición se prescribe imponiendo

    y ≡ 2^A (4−(3^(A−2) mod 4))−2    módulo 2^(A+2).

Es una clase par. Se visita en cada tramo de longitud 2^(A+1) en una rama par y desde el índice A+4 la altura basta para t>24·2^A. [Libres.exactos_pares](MinimoLibre.lean).

## Contraste entero

Para y=Rⁿ(20), las siguientes posiciones ilustran la última fórmula.

| A | n | m(y) |
|---:|---:|---:|
|4|13|6|
|5|37|7|
|7|149|9|
|9|853|11|
|11|1621|13|
|13|4693|15|
|15|16981|17|

El [control](control_rama_veinte.py) usa conjuntos de posiciones de T con ambos relojes desde cero. Para excluir encuentros hasta B deja de enumerar saltos en cuanto Rᵈ(y)>2^B·máx{Tⁱ(y) | 0≤i≤B}. Cada paso de T puede dividir a lo sumo por dos y R es creciente en d. Esta comprobación de cada ejemplo incluye los saltos mayores por la cota. La prueba universal está en Lean 4.32.2, sin hipótesis de convergencia de Collatz.

## Siguiente pregunta

En la rama de 20 cada uno de estos encuentros enlaza dos pares sucesivos de exponentes de Mersenne. Estudiar si, para los residuos de t donde falla la pareja de dos pasos, se puede reducir el problema a un índice más pequeño. Un bloque tardío arbitrariamente largo sólo aporta conexiones dentro de ese bloque. Para regresar al origen hace falta cubrir los índices anteriores.
