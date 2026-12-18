# Ratón, Leonas, Cigarras y Vicuñas · El peso de los visitantes de todo un prefijo

17 de diciembre de 2026 · C272, B263 y A262 · [Dos relojes entrantes](RELOJES_ENTRANTES.md) · [Reserva fija](RESERVA_FIJA.md) · [Ley común](LEY_COMUN.md)

## C272 · Ningún otro lado llega a los sitios altos

T divide al par por dos y lleva al impar a (3a+1)/2 en positivos incluso tras 1. Para h entero grande definir

    α=log₃2,    β=H₂(α)=−α log₂ α−(1−α)log₂(1−α),
    N=2^(h+1),    R=⌈h^(24/25)⌉,    D=⌊(7/5)log₂ h⌋,
    R+8≤H≤h−⌈h^(49/50)⌉,    G=h−H,    J₀=H+⌊G/2⌋.

Hay al menos **2^(h−(1−β)H−O(R))** índices p≡3 módulo 8 en 7N/8≤p<N tales que, para x=81p+20, se cumple simultáneamente

    Tⁱx ≠ T^J A     para R≤i≤H+2, 0≤J≤J₀
                     y todo otro lado A=9k+2 u 81k+20 con 0≤k<N.               (1)

Se cuentan índices distintos. La constante del O(R) es absoluta y el resultado es uniforme en H. Se excluyen encuentros ordinarios en los relojes indicados. Falta controlar las visitas físicas que se adelantan por las bajadas gratuitas de un visitante y llegan más allá de J₀.

### Una sola ley para x

Fijar p=3^89 n. Prescribir las paridades de x de izquierda a derecha con 1 para impar y 0 para par. Se usa la ley auxiliar siguiente.

    R unos,   0 y siete unos,    H−R−8 bits independientes,    1101.

En el bloque libre cada uno tiene probabilidad α. Tras obtener la palabra elegir uniformemente uno de los índices admisibles. Existen porque cada palabra de H+4 paridades fija una clase de p módulo 2^(H+4) por la biyección de paridades, y la condición ternaria es coprima. Para cada palabra quedan Θ(2^G) candidatos, con constantes absolutas que incluyen la reserva. Los n son una progresión de paso 2^(H+4).

Exigir que el número de unos en cada prefijo libre de longitud t se aparte de αt a lo sumo h^(3/4). El fallo tiene masa o(1) por la desigualdad maximal de segundo momento. Llamar regulares a las palabras retenidas. Escribiendo Xᵢ=Tⁱx y usando [Lᵢ y mᵢ](RELOJES_ENTRANTES.md#c271--un-encuentro-después-de-la-racha), en ellas se cumple

    Lᵢ ≥ (3/2)^R 3^(−h^(3/4)−5) ≥ 2^(R/2)        para R≤i≤H+2,
    mᵢ ≤ h 2^(−R/2)                                en el mismo intervalo.     (2)

En la segunda cota no hay pares antes de R. Además A+2^J≤6(x+1)/5 por el corte y J≤h. Cada entero regular tiene masa a lo sumo 2^(−h+(1−β)H+O(R)), al multiplicar las probabilidades de sus bits y dividir por los candidatos de la palabra. Bastará conservar una masa positiva de enteros regulares.

## B263 · Tres cuentas sobre los mismos índices

### 1. La parte anterior a la sincronización

Aplicar [C271](RELOJES_ENTRANTES.md) a una coincidencia contraria a (1). Para d≥0 se obtuvo un entero C con

    T^d C=B=3^g(x+1)−M,    u_d(C)=q+g,    |M|≤4h·3^g,
    g,q≥0,    4/5<2^d/3^q≤33/16,    d≤J₀.                                    (3)

Aquí se amplió el extremo 6/5 para usar también la frontera de C269. Sólo hay un número acotado de q por d. Para una palabra fija de d entradas y peso q+g, con aditivo b en 2^d T^d C=3^(q+g) C+b, es necesario que

    2^d(3^g(x+1)−M) ≡ b  módulo 3^(q+g).                                    (4)

M queda fijado módulo 3^g, luego tiene O(h) posibilidades. Fijar también M determina x módulo 3^q. Para d≤G/3 cada condición compatible cuesta a lo sumo una constante por 3^(−q) en la ley auxiliar **incluso fijada toda la palabra de x**. En efecto 3^q=O(2^d) y x=3^93 n+20. La progresión de n cubre muchas veces cada período necesario. La constante puede contener 3^93.

Cuando además un suceso sobre la palabra de x tiene probabilidad P, la intersección cuesta O(P·3^(−q)) para estos d. Es una cota por condicionamiento. No se presupone independencia entre el competidor y la palabra.

**Descartar d grandes.** Para cada d, las palabras de (3) tienen peso ≥αd−O(1). Hay O(2^(βd)) de ellas, al sumar sus probabilidades bajo la ley de parámetro α. Escribir L=⌊(log₂ h)²⌋. Para L<d≤G/3, la masa total es O(h Σ_{d>L} 2^(−(1−β)d))=o(1).

Para G/3<d≤J₀ ya no se usa la uniformidad de n condicionada a toda la palabra. Tomar l=min(H,h−d). Los prefijos de x de longitud l compatibles con la regularidad tienen peso αl+O(R). Los hay a lo sumo 2^(βl+O(R)), de nuevo por la masa de cada uno bajo bits de parámetro α. Cada prefijo da una condición binaria. Cada palabra de (3) y M da una condición ternaria de período comparable a 2^d salvo constantes. En la franja hay O(2^(h−l−d)) enteros por pareja de condiciones, pues l+d≤h. Por tanto el número total de índices regulares excluidos en esta parte es a lo sumo

    Σ_d O(h) · 2^(h−(1−β)(l+d)+O(R)).

Como l+d≥H+⌊G/3⌋ y R=o(G), al multiplicar por la masa máxima de un índice regular se obtiene o(1). Este recorte paga el error de los períodos incompletos.

**Los casos con 1≤M≤2^g.** Usar una vez la [proyección en 20](RELOJES_ENTRANTES.md#los-casos-con-m-pequeño) aplicada al lado original A. La primera llegada bajo 33/16 después de agotar las 93 cifras proyectadas ocurre a una profundidad d'≤J−i≤J₀ medida desde B. En esa posición se cumplen (3) y (4) con d' en lugar de d y la misma pareja g,M. Los d'>G/3 ya se descontaron. Para los demás, usar las clases de n de [C269](RESERVA_FIJA.md#la-primera-pendiente-pequeña). Cada período es 3^(q−93)=O(2^d') para el q de esa posición. El error relativo al contar la clase en cada progresión de Θ(2^G) enteros es uniformemente o(1). La suma de densidades de las clases es menor que 1/2. Se pierde a lo sumo **1/2+o(1)**, con todos los solapes incluidos.

### 2. Conservar una diferencia positiva

En cualquier tramo sincronizado con diferencia de pesos j>0, el visitante Z tiene la forma X=3^j Z+c con c entero. El valor de c está fijado por el estado de partida y las paridades ya leídas. Si difieren las próximas entradas, se sabe **antes** de observar la de X, pues 3^j es impar. El nuevo j suma la paridad de X y resta la de Z. El estado se actualiza con las dos ramas de T. El nuevo c sigue siendo entero. Para una partida fijada que sólo dé algunos representantes, basta que la relación sea entera al comienzo. La paridad de Z se deduce de X y c y la división por dos de los aditivos es exacta. Esto extiende la comparación a todo el árbol de paridades libres, sin condicionar esos bits a que el visitante sea admisible.

Poner θ=3/5. Desde j, la probabilidad de tocar cero en el tramo libre es ≤θ^j. En una discordancia θ^j se multiplica por θ con probabilidad α y por 1/θ con probabilidad 1−α. Su media no aumenta porque α>5/8. En concordancia no cambia. Parar en cero y sumar en el árbol finito da la cota. Las dos posiciones prescritas tras H son impares y no pueden reducir j.

**Una sola familia al llegar a −1.** En la [evaluación negativa](RELOJES_ENTRANTES.md#los-demás-casos-y-la-evaluación-negativa), si la magnitud termina en uno, en fecha R se comparan y=X_R y (y+1)/3^j−1 con j≥1. Cada j se paga una sola vez, cualquiera que sea el desfase anterior. Las dos entradas son pares. En las siete fechas siguientes la entrada de x es impar. En y≡254 módulo 256, las primeras ocho diferencias iniciales dan

| j inicial | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Visitante módulo 256 | 84 | 198 | 236 | 78 | 196 | 150 | 220 | 158 |
| Diferencia en R+8 | 7 | 7 | 6 | 6 | 10 | 10 | 10 | 10 |

No se puede tocar cero antes del bloque libre. Sumando θ elevado a los valores de la última fila y Σ_{j≥9}θ^j se paga a lo sumo 3880467/19531250, **menor que 1/5**. Se incluyen incluso los j que no den un visitante entero.

### 3. Los demás visitantes

**d≥0, d≤L.** Para g fijado, sumar (4) sobre las palabras de peso q+g cuesta a lo sumo

    O(h) binom(d,q+g) 3^(−q) ≤ O(h)·3^(−g)                                   (5)

por d y q. Para la desigualdad usar binom(d,q+g)3^(q+g)≤4^d y 2^d/3^q≤33/16. Para g≥D, sumar (5) da O((L+1)h·3^(−D))=o(1).

Si g<D, entonces 3^g mᵢ<1 por (2). Ya se retiraron 1≤M≤2^g. Para M>2^g sólo queda la evaluación negativa que termina con magnitud mayor que uno. El tamaño de M es polinomial en h y el número de pares es al menos D por B262. En R la diferencia es al menos D−g. Tras el único par forzado puede perder a lo sumo uno y luego no disminuye hasta R+8. Para **cada** g,M esta condición sobre la trayectoria sincronizada tiene probabilidad ≤θ^(D−g−1) de tocar cero entre R y H+2. Con exponente cero se usa la cota trivial. Se trata del mismo visitante en R para todos los i, pues se comenzó en B=3^g(x+1)−M.

Aplicar a (5) el condicionamiento de la primera cuenta. La suma en estos g,d es

    O((L+1) h θ^D) Σ_{g≥0}(3θ)^(−g) = o(1).

En efecto 3θ>1 y 2^5·3^7<5^7. Esto descuenta las reuniones incluso si ocurren antes de terminar la parte aleatoria.

**d<0, a=−d≤R/2.** Para cada a sólo hay O(1) valores b y O(h) valores M de C271. Si la magnitud negativa no termina en uno, la diferencia en R es al menos D+a−b. Se pierde a lo sumo

    O(h θ^(D−1)) Σ_{a≥1} θ^((1−α)a−1)=o(1),

pues b≤αa+1. No se necesita ningún factor ternario en esta parte.

**d<0, a>R/2.** Fijar los a primeros bits de x. Para una palabra regular j=uₐ−b≥R/7 para h grande, por b≤αa+1, α<2/3 y el comienzo de R impares. En efecto hasta R se usa a−b y desde R se tiene uₐ≥R+α(a−R)−h^(3/4)−5. Descartar únicamente los prefijos que por sí mismos ya incumplan ese margen. Xₐ queda fijado módulo 3^j porque j≤uₐ. Por C271, C+1 se aparta de (Xₐ+1)/3^j a lo sumo 4h. Quedan O(h) aditivos posibles, determinados antes de leer los bits siguientes. La sincronización se inicia en a y aún puede quedar un par prescrito en R. La unión sobre los a,b y los aditivos cuesta O(h² θ^(R/7−1))=o(1). Se aplica la ley de los bits futuros sin condicionar a que sigan regulares.

Al sumar, sobreviven al menos 1−1/2−1/5−o(1)>1/4 de masa. Esto prueba (1) y la afirmación de cardinalidad. [PesoVisitantes](PesoVisitantes.lean) comprueba las paridades, el factor en discordancia, las primeras ocho comparaciones, la suma, el corte y el presupuesto de dígitos. [Axiomas](evidencia_lean_peso_visitantes.txt). La prueba probabilística y las uniones sobre clases son escritas.

## A262 · Tocar cero y encontrarse

El [control](control_peso_visitantes.py) usa 16 bits libres y las ocho diferencias de la tabla. Para un contraste racional da peso cinco al impar y tres al par, el extremo 5/8 del argumento. Sobre un peso de 281474976710656, se toca cero para al menos una de las comparaciones con peso 1793469659211. Ninguna de las ocho se reúne físicamente en ese tramo con esos representantes. La cuenta superior sólo necesitaba la implicación de reunión con el desfase elegido hacia diferencia cero.

En h=180, R=4 y H=19 se contrastan las 128 palabras libres. Para cada una se elige el primer p de la zona en la clase binaria y el primero imponiendo además 3^89 divisor de p. Se invierte desde todos los sitios de R a 21 con presupuesto de 25 pasos desde el visitante. En 26 pares se encuentra otro lado sólo en el primer brazo, en 102 se excluye en ambos. Son 1693452 estados examinados. Es una prueba corta de las dos decisiones, fuera del régimen asintótico de los parámetros. [Evidencia](evidencia_peso_visitantes.txt).

Desde esta carpeta se reproduce con

```sh
lean --version
lean PesoVisitantes.lean
python3 -B control_peso_visitantes.py --libres 16 --niveles 8 --altura 180 --racha 4 --plazo 19 --tope 25 --reserva 89
```
