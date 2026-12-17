# Ratón, Leonas, Cigarras y Vicuñas · Longitud con barrera de prefijos

17 de diciembre de 2026 · C126, B117 y A116 · [Cola binomial](LONGITUD_BINOMIAL.md) · [Evidencia](evidencia_longitud_prefijos.txt)

**Todo tramo de una órbita ordinaria de T formado por valores positivos distintos hasta X tiene longitud O(X^β/(log X)^(3/2))**, donde p=log₃ 2 y β=H₂(p)≈0,94995552718833. Se usa T(a)=a/2 para a par y (3a+1)/2 para a impar, prolongado tras 1. Se cuentan valores consecutivos. La cota vale asimismo para el período primitivo de un ciclo acotado por X.

La desigualdad finita y su aplicación a la detección de una marca o repetición se formalizan en Lean. El análisis asintótico de la suma finita es una prueba escrita. No se presupone llegada a 1 ni se afirma optimalidad.

## Descartar palabras que sobrepasarían el techo

Sea N=2ʰ, h≥1 y q=⌊ph⌋. En un tramo de n valores distintos menores que N, la [cota binomial](LONGITUD_BINOMIAL.md) da n≤3h² más la suma de los cargos max(0,w+1−q) de las ventanas de h entradas. En las últimas h posiciones la ventana puede llegar fuera del tramo y cada cargo vale a lo sumo h+1. Reservar h(h+1) para ellas.

Agrupar los demás comienzos x por su longitud binaria ℓ=h−t, con 0≤t<h. Para 2^(ℓ−1)≤x<2^ℓ, sean rᵢ los impares entre las primeras i entradas. Como 3^(rᵢ) x≤2ⁱTⁱ(x) y Tⁱ(x)<2ʰ, se requiere

    3^(rᵢ) < 2^(t+i+1)      para 0≤i≤ℓ.

Como mucho quedan t impares tras esas ℓ entradas en la ventana de h. Por tanto el cargo está acotado por max(0,rℓ+t+1−q). Denotar por A(t,w) el número de palabras binarias de longitud ℓ con rℓ=w que respetan todas las desigualdades. Ampliar la capa a todos los orígenes de [0,2^ℓ) en el conteo por palabras, conservando la barrera anterior. Cada palabra representa un solo origen en el intervalo ampliado. Esto da

    D(h,q) = Σ_{t=0}^{h−1} Σ_{w=0}^{h−t} max(0,w+t+1−q) A(t,w),
    L₂(h,q) = 3h² + h(h+1) + D(h,q),     n ≤ L₂(h,q).

[ArbolPrefijos](ArbolPrefijos.lean) prueba el recuento por ramas y [CapasPrefijos](CapasPrefijos.lean) la comparación con los orígenes. [LongitudPrefijos](LongitudPrefijos.lean) suma las ventanas y permite usar el menor de L₁ y L₂. En Lean basta 3^q≤2ʰ.

## Una estimación de permanencia

Para contar palabras, tomar bits independientes con probabilidad p de 1 y escribir Sᵢ=rᵢ−pi. Es una ley auxiliar de conteo. No se atribuye independencia a las órbitas. Sea σ²=p(1−p). Para cualquier a≥0 y m≥1 se tiene

    Pr(máx_{i≤m} Sᵢ≤a) ≤ C (a+1)/√m.

La misma estimación se cumple para −S. Para demostrarla, poner b=√m y detener en el primer paso con Sᵢ>a o Sᵢ<−b, y como máximo en m. Llamar τ a ese tiempo. Por independencia y media cero, E Sτ=0 y E Sτ²=σ² E τ. En efecto, el incremento i se incluye si τ≥i, condición determinada antes de verlo. Los términos cruzados del cuadrado tienen media cero por el mismo motivo.

Se tiene −b−1≤Sτ≤a+1. Al desarrollar (Sτ+b+1)(a+1−Sτ)≥0 y tomar medias se obtiene σ² E τ≤(a+1)(b+1). La probabilidad de no salir hasta m está acotada por E τ/m. La de salir por abajo antes que por arriba y antes de acabar es a lo sumo (a+1)/(a+1+b) usando E Sτ=0. La suma prueba la estimación, incluyendo la salida inferior en m en el primer término.

## Tres partes de la palabra

Para los cargos positivos escribir j=w+t−q≥0. Primero tomar t≤h/2. La longitud ℓ es comparable a h. Dividirla en tres bloques independientes, con el primero y el último de longitud ⌊ℓ/3⌋ y el central con el resto. Se pueden absorber en las constantes los h pequeños.

1. En el primero se exige Sᵢ<p(t+1). Su probabilidad es O((t+1)/√h).
2. Para el último, leído al revés, se tiene Sℓ≥−1−(1−p)t y Sℓ₋ᵢ<p(t+1). Por tanto Sℓ−Sℓ₋ᵢ>−(t+1+p). La restricción necesaria sobre este bloque solo tiene probabilidad O((t+1)/√h).
3. Fijados los bloques extremos, el central debe completar un total exacto de unos. Su mayor probabilidad puntual es O(1/√h). Esto se sigue de la razón entre probabilidades binomiales consecutivas, que sitúa la moda a distancia a lo sumo uno de la media, y de Stirling.

Así, la probabilidad de las palabras contadas por A(t,w) es O((t+1)²/h^(3/2)). Cada una pesa

    p^w (1−p)^(ℓ−w) = p^q (1−p)^(h−q) · p^(−t) · (p/(1−p))^j.

El primer factor está entre múltiplos constantes de 2^(−βh) porque |q−ph|<1. Al dividir la probabilidad por el peso individual y multiplicar por el cargo j+1, la contribución queda acotada por una constante por

    2^(βh) h^(−3/2) · (t+1)² p^t · (j+1) ((1−p)/p)^j.

Ambas series convergen. Para t>h/2 basta acotar la probabilidad por 1 y usar la cola geométrica en p^t. De aquí D(h,q)=O(2^(βh)/h^(3/2)). Elegir el menor h con X<2ʰ para concluir. Con 9(M+1)≤2·2ʰ y h mínimo se obtiene también O(M^β/(log M)^(3/2)) pasos de T por origen en la [decisión de conexión](RED_FINITA.md). La búsqueda se detiene en el primer evento o repetición, incluso si el límite de seguridad programado es el binomial.

## Comprobación por dos recurrencias

    python3 -B control_longitud_prefijos.py --anchos 0 1 2 4 8 12 16 19 23 32 53 64 128 256 --exhaustivo-hasta 16

El [control](control_longitud_prefijos.py) propaga multiplicidades desde la raíz y, por separado, suma los cargos desde las hojas. Hasta h=16 en los anchos elegidos también enumera las palabras directamente y contrasta los cargos de las órbitas que respetan el techo. Para h=0 el intervalo de orígenes positivos es vacío.

| h | q | L₂/L₁ truncado a seis decimales |
|---:|---:|---:|
| 16 | 10 | 1,579085 |
| 32 | 20 | 1,117451 |
| 53 | 33 | 0,900855 |
| 64 | 40 | 0,800829 |
| 128 | 80 | 0,543328 |
| 256 | 161 | 0,315009 |

En los primeros tamaños puede convenir L₁. Los valores completos están en la [evidencia](evidencia_longitud_prefijos.txt).
