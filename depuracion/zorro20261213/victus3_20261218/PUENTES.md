# Ratón, Leonas, Cigarras y Vicuñas · Puentes con dos sitios protegidos

18 de diciembre de 2026 · [Uso en los 6800 padres](PLAZO.md) · [Términos en −1](../SALIDAS_LARGAS.md) · [Controles](CONTROL_PLAZO.md)

Éste es el lema de selección para la prueba de [Plazo](PLAZO.md). Se combinan la elección de peso máximo del laboratorio, el veto de [Weaver 176, §5.4](https://rstation.ai/problems/collatz/papers/176/v1) y la cuenta de cuadrados de [Weaver 178, §3](https://rstation.ai/problems/collatz/papers/178/v1). Necesitamos **dos** sitios ligados, un término en −1 controlado y dos controles de cola de los competidores. Detallamos las estimaciones que permiten exigirlo todo en el mismo conjunto.

## 1. Palabras y objetivo

Las letras P e I actúan por x/2 y (3x+1)/2. Formalmente se pueden evaluar también en un racional sin imponer su paridad. En un entero positivo se exige siempre P para par e I para impar al seguir su órbita. Una palabra W de longitud k y peso r (cantidad de I) actúa por

    W(x) = (3ʳx+e)/2ᵏ = g(x+q),     g=3ʳ/2ᵏ,    q=e/3ʳ,
    C(W) = 2ᵏW(−1) = e−3ʳ.

Al fijar k,r,e la palabra es única. En efecto, la integridad del resultado fija x módulo 2ᵏ y permite recuperar cada bit por avance, ya que un denominador 2 adquirido por una elección errónea sólo puede duplicarse. Cada palabra ocurre en una clase módulo 2ᵏ. Para r>0 se tiene 3∤C(W), por la última I. Con r=0 resulta C=−1.

La inversión usa y↦2y o y↦(2y−1)/3. Para una palabra con b impares la legalidad es una clase de y módulo 3ᵇ. La da la divisibilidad de 2^longitud y−e, suficiente también para todas las divisibilidades intermedias. Se admite y con denominador potencia de dos en estas pruebas de restos. La ganancia de la inversión es el g de la palabra hacia delante. Se multiplica por 1/2 o 3/2 en cada letra leída hacia atrás.

Sean λ=log₂3, α=1/λ, p=1−α, δ=−α log₂α−p log₂p, ρ=2^(δ−1), F(k)=ρᵏ/(k+1)^(3/2) y r=⌈αk⌉. Las constantes siguientes son absolutas, independientes de k. Los signos ≪ y ≫ permiten una constante multiplicativa.

**Lema.** Para todo k suficientemente grande se pueden elegir ≫2ᵏF(k) palabras distintas de longitud k. A cada una se asignan un entero C, un c en {1,2} con C≡c2ᵏ módulo 3, y dos pares

    (C,b),    (R,b+1),      R=3C+c2ᵏ,      r≤b≤r+D.

La palabra elegida representa uno de los pares (V,a), o sea C(W)=V y su peso es a. Ambos pares, incluido el que no se exige representable, cumplen lo siguiente.

1. |V|/2ᵏ≤D y toda palabra de longitud k con término V tiene peso ≤a.
2. En y*=V/2ᵏ toda inversión legal con ≤a impares tiene ganancia ≤D.
3. Para las inversiones en y* detenidas justo en el impar a, con largo k+j y ganancias sucesivas Gᵢ, se tiene

       Σ 4^(−j) [(4/3)^max(0,j) + Σᵢ Gᵢ] ≤ D.                    (1)

El mismo D se obtiene al final aumentando las constantes. No se usa D de la conclusión para definir el conjunto inicial.

## 2. Cuántas palabras de partida hay

Con bits independientes de probabilidad impar α, Sᵢ=λKᵢ−i es un paseo centrado, donde Kᵢ cuenta los impares en i letras. Para este paseo y su opuesto, la probabilidad de ir de u≥0 a una altura exacta v≥0 en t pasos, sin bajar de cero, está acotada por

    A (1+u)(1+v) (t+1)^(−3/2).                                (2)

Una prueba breve sigue el [puente de alturas](../../revision20261210/CUARTO_PROTEGIDO_HASTA_EL_DESCENSO.md). Al parar en el primer cruce por debajo de cero o en t, la esperanza de la altura final restringida a supervivencia es ≤u+O(1), por el tamaño acotado del salto. Supervivencia y desplazamiento ≥√t son crecientes en los incrementos independientes, luego su intersección tiene probabilidad al menos el producto (condicionar sucesivamente en cada bit). La segunda probabilidad queda separada de cero para t grande por el límite central. De ahí supervivencia ≪(1+u)/√(t+1). Partir en tercios, pedir supervivencia desde ambos extremos y una suma exacta en el medio. El máximo átomo binomial es ≪(t+1)^(−1/2) por Stirling, lo que da (2).

El suceso Sᵢ≥0 hasta k, Kₖ=r, tiene probabilidad ≫(k+1)^(−3/2). Basta girar una palabra de peso r tras un mínimo de las sumas parciales y usar Stirling. En ese suceso

    q = (1/3) Σ_{i<k, letra i+1 impar} 2^(−Sᵢ)

tiene integral sin normalizar ≪(k+1)^(−3/2). Para cada i unir dos estimaciones (2) en altura u, con Sₖ en [0,λ). Sumar (1+u)²2^(−u) sobre una malla de paso λ y después (i+1)^(−3/2)(k−i+1)^(−3/2) sobre i. La última suma es ≪(k+1)^(−3/2) por partición en mitades. Se retiene la misma cota inferior de masa exigiendo q≤Q para una constante Q. Cada palabra pesa αʳp^(k−r) ≍2^(−δk).

## 3. Veto simultáneo en el centro y en la derecha

Para cada palabra de partida se toman C=C(W), R como arriba y los blancos formales C/2ᵏ, R/2ᵏ. Los dos son acotados por la fórmula para q. Descartar una palabra si en uno de los dos hay una inversión con ≤r impares y ganancia >2ᴬ, donde A grande se fijará antes de pasar a otros pesos.

Para cada número l de impares entre 1 y r, elegir por cada resto infractor módulo 3ˡ una inversión que supere A en logaritmo binario por primera vez precisamente en el impar l. Su largo H′ cumple λl−H′∈(A,A+λ−1]. La suma de αˡp^(H′−l) sobre los restos elegidos es ≪(1+A)(l+1)^(−3/2). En efecto, cada palabra determina su resto, la última letra es impar y hasta la penúltima se aplica (2) al paseo reflejado desde A hasta [0,λ−1]. Hay un número acotado de longitudes.

Un resto infractor del centro determina un resto del centro. **Un resto infractor de la derecha da a lo sumo seis restos del centro**, pues hay dos c posibles y el coeficiente 3 pierde una cifra. Para cada uno de ellos separar el sufijo que incluye exactamente los l últimos impares, cortando justo antes del primero de ellos. Escribir H para su longitud, m=k−H, w=λ(r−l)−m≥0 y d=λr−k∈[0,λ). Se tiene H−λl=w−d. El q del sufijo es ≤Q2ʷ y su e pertenece a una sola clase módulo 3ˡ por el resto del centro. Hay ≪2ʷ sufijos para estos datos. Cada uno pesa como máximo p^(A+w−d) veces lo que pesa la inversión elegida. El prefijo independiente cuesta ≪(1+w)(m+1)^(−3/2) por (2).

En total la masa vetada es a lo sumo una constante por

    (1+A)pᴬ Σ_{l=1}^r (l+1)^(−3/2)
                 Σ_{0≤m≤λ(r−l)} (1+w)(2p)ʷ (m+1)^(−3/2).

Como 2p<1, la suma interior es ≪(r−l+1)^(−3/2), separando en mitades. La exterior da ≪(k+1)^(−3/2). Fijado A grande quedan ≫2ᵏF(k) palabras. Sus C son distintos por unicidad a peso fijo.

## 4. Elegir la palabra del centro real

Para cada término V, llamar U(V) al máximo peso en longitud k, o −∞ si no es representable. Si V=C o R y U(V)≥r, invertir esa representación hasta el impar r da ganancia al menos 2^(U(V)−r). En efecto, se quitan del largo k al menos U(V)−r letras y 3ʳ/2ᵏ≥1. Por el veto U(V)≤r+A.

Tomar b=max(U(C),U(R)−1). Si b=U(C), elegir una palabra de peso b para C. En otro caso elegir la de peso b+1 para R. Quedan protegidos los dos términos por maximalidad. Para ≤b+1 impares el veto por ganancia sigue valiendo con la constante D₀=2ᴬ(3/2)^(⌈A⌉+1). Una palabra elegida determina como máximo tres C de partida, pues su término es C o es R=3C+c2ᵏ. Se puede descartar la repetición.

## 5. Dos controles adicionales de las inversiones

Sea a cualquiera de los pesos r,…,r+⌈A⌉+1. Tomar y uniforme módulo 3ᵃ y restringir a los restos con todas las ganancias hasta el impar a acotadas por D₀. La esperanza, sin renormalizar, del lado izquierdo de (1) es ≪F(k).

Para verlo, una inversión de longitud n=k+j detenida en el impar a cuesta en esa media

    3^(−a) 4^(−j) ≪ 3ᵃ 4^(−n)
                    ≪ ρᵏ (4p)^(−j) αᵃp^(n−a).

La primera comparación usa 3ᵃ≍2ᵏ. La segunda usa a−αk=O(1). El lado derecho permite sumar con bits de probabilidad impar α. La trayectoria log₂D₀−log₂Gᵢ se mantiene no negativa, empieza a altura fija y termina a altura v=j+O(1)≥0. Por (2) su masa a largo n es ≪(1+max(j,0))(n+1)^(−3/2). La misma cota vale para la integral de Σᵢ Gᵢ en esas trayectorias, aplicando (2) a las dos partes en i y sumando como en el apartado 2. Aquí Gᵢ=D₀2^(−altura). Hay una cota inferior fija para j y 4p>4/3. La serie con el factor adicional (4/3)^max(j,0) sigue convergiendo. Esto prueba la estimación.

En cada peso, cada resto del centro o de la derecha módulo 3ᵃ recoge O(1) de las C iniciales. Valen |C|≪2ᵏ, 3ᵃ≥2ᵏ y la multiplicidad a lo sumo seis de la transformación de restos. Así, por Markov, exigir (1) con una constante suficientemente grande en **ambos** sitios conserva ≫2ᵏF(k) palabras. Esto termina la selección.

En particular, a j acotado también lo es el aditivo normalizado de cualquier inversión detenida en el impar a. En lectura inversa, si el resultado tras i pasos se escribe y/Gᵢ−qᵢ, la cantidad Gᵢqᵢ aumenta en Gᵢ/3 en los pasos impares y en cero en los pares. Por tanto q_final=(Σ_{i impar en la palabra inversa} Gᵢ)/(3G_final), con G_final=3ᵃ/2^(k+j) acotado inferiormente en este intervalo de j.
