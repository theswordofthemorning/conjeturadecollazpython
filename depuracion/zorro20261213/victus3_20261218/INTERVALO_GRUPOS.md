# Ratón y Vicuñas · Del ensayo de salidas a un único intervalo por clase

18 de diciembre de 2026 · [Ley de grupos, fórmula (5)](LEY_GRUPOS.md#3-integración-de-los-mínimos) · [Fronteras físicas](VENTANA.md)

## 1. Escala, recorte y candidato

Probar (5) de Ley de grupos bajo su condición (1). El mapa T divide por dos en par y lleva el impar a (3n+1)/2. Se continúa tras 1. En G59(N) se usan las listas desde X(i)=x₀+s i, con x₀=574085, s=1594323, 0≤i<N. E_N recorta las listas a 0,…,58. Sea k=⌊log₂ N⌋. Fijar 0<l<r y poner

    R=N/g,    lR≤n<rR,    u=n/R,    t=n/N=u/g,    H₀=⌈6 log₂ g⌉,
    k′=⌊log₂ R⌋,    L′=k′−⌈log₂(k′+1)⌉,
    w₀=⌊α(k−⌈log₂(k+1)⌉)⌋.

Las letras de paridad de n determinan las pendientes Gᵢ=3^wᵢ/2ⁱ. De (1), log₂ g≤0,034k para todo k grande. Se tiene H₀<L′ y, para todo D fijo,

    g (k+1)^D F(k′) → 0.                                              (1)

En efecto 0,034<(1−0,034)(1−δ). En todo el argumento los errores en número de grupos se miden en unidades de R/g=N/g².

Por [Fragmentos, §2](FRAGMENTOS.md#2-geometría-finita) todo mínimo visible n en esta franja es impar para N grande, T(n) pertenece a E_N y determina el grupo. A la inversa, para cualquier n impar de la franja, T(n) está cubierto por ser unidad pequeña. Se usa el grupo de T(n), que exhibe a n por la inversa impar, y se sigue la órbita desde n. Llamar τⁿ a la primera fecha i≥1 con Tⁱn fuera de E_N, o ∞ si no existe. Se cuenta en el reloj desde n.

Con etiqueta pendiente en esta franja se tiene exactamente n≡212383 módulo 589824 si n es el mínimo. En efecto, si P(a)≤n para la raíz a del grupo, T(P(a)) y los sitios hasta X(a) son unidades pequeñas. Por ello P(a) es visible y n=P(a). En sentido inverso, si n=P(b), entonces b<N, el mismo segmento da X(b) en el grupo y P(a)≤n.

## 2. Fechas ignoradas

### 2.1. Mínimos de salida tardía

Un mínimo n con τⁿ>k′ permanece ≥n hasta k′ por la cobertura de su trayectoria. Hay O(R F(k′)) de éstos por [Ventana, §2](VENTANA.md#2-una-cota-con-desplazamiento-incluido), incluyendo las ausencias de salida. Para H₀<τⁿ≤k′, se tiene

    G_(H₀) ≤ C₁g,    G_(τⁿ) ≥ c₁g

con constantes positivas de la franja. El primer sitio sigue en E_N y el segundo lo supera como unidad. Usar las cotas de [Fragmentos](FRAGMENTOS.md#2-geometría-finita) y el aditivo ≤(3/2)^k′=o(N). Detener en el primer precio ≥c₁g **desde H₀ inclusive**. Cada palabra detenida hasta k′ representa O(R/2^largo) enteros del intervalo. Cambiar de paridades justas a P★ desde cero aporta un factor ≤1/(c₁g) a la masa de cada palabra. El conteo está acotado por

    O(R/g) P★(G_(H₀)≤C₁g) = o(R/g),

porque 6((3/4)log₂3−1)>1. Con ello se puede exigir τⁿ≤H₀.

### 2.2. Votos no regulares

Un índice del grupo se llama regular si la trayectoria desde X hasta la primera salida tiene largo ≤k y peso ≤w₀. La suma de los votos no regulares en grupos de la franja es o(N/g). En [Fragmentos, §4](FRAGMENTOS.md#4-mínimos-altos) basta usar el piso lN/g y cambiar el límite de impares. Para pesos por encima de w₀, completar las palabras hasta k y usar la cola de la binomial desde w₀+1. Bajar el corte en O(log k) letras cuesta un factor polinómico en k, por las razones de coeficientes en torno a αk. Por (1) el coste adicional es o(N/g). El coste de las trayectorias más largas o sin salida sigue siendo O_l(N(1+ln g)g^θ F(k))=o(N/g).

Para η fijo en (0,1), los grupos que pierden más de ηg votos son por tanto o(N/g²). Así, en la cota superior para tamaño ≥g basta contar con (1−η)g votos regulares. Para la inferior se pueden pedir (1+η)g regulares. No se necesita una cota de error pequeña en **cada** componente.

## 3. Dos condiciones para ser el mínimo

Para τⁿ=h≤H₀, una condición suficiente es que no haya visita al centro Tʰn desde un positivo menor a ninguna fecha. Todos los candidatos visibles llegan a ese valor de salida. En el otro sentido, para cualquier q fijo, es necesario que no haya reunión con ambos relojes ≤q si n es el mínimo. Esas rutas tendrían pico ≤(3/2)^q(n+1)=o(N), en contradicción con la cota para h(n) de [Fragmentos, §2](FRAGMENTOS.md#2-geometría-finita). A q fijo este último test se decide por finitísimas progresiones y comparaciones afines, iguales a las físicas para n suficientemente grande.

Para la condición suficiente basta ensayar ausencia de visita **afín** en h con reloj de visitante ≤L′, a coste o(R/g) excepciones en toda la franja. Damos el detalle porque la fecha elegida varía con n.

* A fecha h fija entre 1 y H₀, la diferencia de los ensayos físicos con reloj libre y con reloj ≤L′ tiene cardinal O(R(1+L′)F(L′)) por [Ventana, §3](VENTANA.md#3-cuánto-cuesta-no-ver-una-visita-larga). Cubrir la franja por un número fijo de octavas diádicas, de exponente k′+O_{l,r}(1). En todas cabe L′. Se usa el ensayo central en todos los enteros.
* Para esos mismos plazos, en la discrepancia de signos entre el ensayo afín y el físico la ruta que se conserva tiene precio de prefijo ≥1/2 y desplazamiento ≤2h/3 en el origen. Una visita física mínima tiene también desplazamiento ≤2L′/3 por el argumento de [Ventana, §5](VENTANA.md#5-pasar-del-signo-de-la-pendiente-al-signo-físico-con-kk). En igualdad de precios los signos coinciden. En otro caso uno de esos desplazamientos debe ser al menos n·2^(−1−|d−h|), con d≤L′ el reloj de visita. En las llegadas relevantes G_h≍g, como en §2.1, así que h→∞. Si d≥h la cota inferior es ≫_{l,r} 2^(k′−L′+h) y supera 2L′/3 para N grande. Si d<h es ≫_{l,r} 2^(k′−H₀), también suficiente. El caso de reloj cero en el visitante físico usa desplazamiento cero. Estas comparaciones valen sólo para los candidatos a salida considerados, lo cual basta aquí.

Sumar el primer error sobre las H₀ fechas cuesta o(R/g) por (1), incluso sin aprovechar el primer cruce. Por ello para la cota inferior se cuentan n impares con el ensayo afín corto y el requisito de votos regulares. Cada uno que pasa el test físico es un mínimo y corresponde a un grupo distinto. Para la cota superior basta el ensayo necesario de ambos relojes hasta q. Un falso mínimo que sobreviva a ese ensayo sólo agranda la cota superior.

## 4. Intervalo físico a fecha y restos fijados

Para un entero positivo y de trits z, la pertenencia a E_N es exactamente

    y ≤ H_N(z),   H_N(z)=max_V [G(V)X(N−1)+B(V)],

donde V recorre las inversiones de largo ≤58 legales en z con fuente de resto x₀ módulo s y la palabra hacia delante actúa por w↦G(V)w+B(V). El máximo vacío es cero. Toda fuente legal obtenida de un positivo es positiva, luego el resto x₀ ya garantiza índice no negativo. Por [Entradas, §1](ENTRADAS.md#1-el-corte-en-coordenadas-de-altura-y-restos),

    H_N(z)=N H(z)+O(1)

uniformemente en z. La identidad para H_N incluye las desigualdades de borde.

Fijar una palabra de n de largo h≤H₀, que empieza en I y termina a precio G_h≍g. Sólo se necesitan precios en [c₂g,C₂g] con constantes fijas suficientemente amplias para todas las salidas del modelo y las físicas en la franja. Fijar también los restos que se enumeran en §5. Se tiene Tⁱn=Gᵢ n+Bᵢ. Las condiciones τⁿ=h son

    Gᵢn+Bᵢ≤H_N(ξᵢ)   para 1≤i<h,     G_h n+B_h>H_N(ξ_h).

Son un intervalo en n. Al pasar a u=n/R y reemplazar H_N por NH y los Bᵢ por cero, cada umbral cambia por un factor 1+O((3/2)^k/N) pues las ξᵢ son unidades y H≥c. Al recortar a [l,r], cada extremo se mueve O_{l,r}((3/2)^k/N), incluso al tomar mínimos sobre las fechas.

Sea y=Tʰn el valor de salida. Una palabra inversa admisible V de largo d≤k y peso ≤w₀ que parte de y representa un índice regular precisamente si satisface las condiciones siguientes. La fuente tiene trits x₀ módulo s, su valor no supera X(N−1) y todas las posiciones a distancia i de y hacia atrás, 1≤i≤d, pertenecen a E_N. Estas condiciones se escriben

    y ≤ G(V) X(N−1)+B(V),    y ≤ G(V_i) H_N(z_i)+B(V_i),

con V_i el prefijo inverso y z_i los trits de su extremo. Se comprueba primero la legalidad y el resto final. Todas las demás coordenadas son entonces unidades. Cada palabra aporta **un solo** índice y dos palabras admisibles distintas no pueden representar el mismo índice, pues la llegada a y es la primera salida de su órbita y el mapa es determinista. A la inversa, todo índice que llega así a y es del mismo grupo, por la conexión en las listas recortadas.

Al pasar al modelo con y reemplazado por G_h n, X(N−1) por s N, H_N por NH y sin aditivos, el error absoluto en cada umbral para y es O((3/2)^k). Al dividir por G_h R≍N el error en u es O((3/2)^k/N). Cada inversión impone una **cota superior** a u. Pedir que al menos q′ inversiones se admitan equivale a usar la q′-ésima mayor cota, redondeando q′ hacia arriba. Si no hay tantas inversiones posibles ambas condiciones fallan. En otro caso el orden estadístico cambia a lo sumo el máximo error individual. No se multiplica por el número de palabras. El test de mínimo de §3 es constante en la progresión. Queda por tanto un intervalo, quizá vacío, cuya longitud en u difiere de la del modelo en O((3/2)^k/N).

## 5. Coste de los restos y del redondeo

A palabra de origen dada, el máximo de las precisiones ternarias necesarias se paga una sola vez.

1. Las fechas de salida piden ≤71 trits de origen. La etiqueta particular pide 16 bits y dos trits. Para h relevante y N grande ya h≥16.
2. Todas las inversiones regulares juntas piden a lo sumo w₀+71 trits del destino. En efecto, al cortar tras b impares se pierden sólo b cifras y se necesitan ≤71 adicionales. La palabra binaria de n ya fija w_h cifras del destino.
3. Para el ensayo suficiente de §3, una visita afín de reloj mínimo d≤L′ y peso j satisface j−w_h≤α(L′−h)+1−α por [Ventana, §4](VENTANA.md#4-ensayo-por-residuos-y-coste-de-una-cifra). De ahí que como máximo hagan falta ⌊α(L′−h)+1−α⌋ trits de origen adicionales. Para el ensayo necesario de ambos relojes hasta q, basta un módulo fijo dependiente de q y la palabra de h letras que ya incluye q bits cuando N es grande.

Por el teorema chino del resto el módulo común M_h es, entonces, a lo sumo una constante por

    2ʰ + 2ʰ 3^(w₀−w_h) + 2^L′
      = 2ʰ + 3^w₀/G_h + 2^L′
      ≪ g⁶ + R/(k+1) + R/(k′+1) = o(R).

El número de enteros por clase es la longitud del intervalo del modelo por R/M_h con error O(1+(R/M_h)(3/2)^k/N). Esto vale también en bordes abiertos y para intervalos degenerados. A palabra fija se suman M_h/2ʰ clases ternarias, incluidas las descartadas. En total las palabras pertinentes cumplen

    Σ_{h≤H₀} P(G_h∈[c₂g,C₂g]) ≤ (c₂g)^(−1)
         Σ_{h≤H₀} P★(G_h∈[c₂g,C₂g]) ≪ 1/g

por la [ocupación de un intervalo de longitud fija en logaritmos](CILINDROS.md#2-multiplicidad-del-primer-cruce-ascendente). P usa bits justos desde la fecha cero. Esto evita una pérdida proporcional a H₀ incluso si g crece despacio. Los errores acumulados son o(R/g). Se ha comparado el conteo físico con R veces la integral en u del ensayo del modelo, bajo bits justos y trits de Haar independientes.

## 6. Cambio de ley y conclusión

En el modelo, τ=τ_t es la salida definida en [Ley de grupos](LEY_GRUPOS.md#2-factor-de-la-salida). Se integra en l≤u<r, t=u/g. Restringir τ≤H₀ y la primera letra a I. En la cota inferior el ensayo de ausencia de visita afín con plazo de visitante L′ en τ incluye a A. En la superior se exige ausencia de reunión con ambos relojes ≤q. En cada caso la prueba usada **antes de sustituir por A** depende sólo de las primeras τ letras y los trits, pues τ≥q para g grande. El número de votos regulares del modelo es precisamente D(t) de Ley de grupos. Aplicar a cada palabra detenida P=P★/G_τ. Al dividir el conteo por R/g, el factor es

    g/G_τ = u/(t G_τ).

Este factor permanece acotado en la franja. Ahora en la cota inferior se puede restringir a A y en la superior se puede sustituir el ensayo necesario por A a coste acotado por una constante por

    P★(hay reunión afín finita pero ninguna con ambos relojes ≤q).

Esta última probabilidad tiende a cero al hacer q→∞, sin depender de N. En la franja la etiqueta de pendiente equivale a la del piloto para mínimos físicos. Para las cotas que incluyen candidatos todavía sin comprobar se utiliza directamente el resto, que clasifica todos los mínimos considerados. Se obtienen las dos cotas de [Ley de grupos, (5)](LEY_GRUPOS.md#3-integración-de-los-mínimos).
