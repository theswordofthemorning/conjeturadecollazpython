# Ratón, Leonas, Cigarras y Vicuñas · La misma dependencia del plazo en los 6800 padres

18 de diciembre de 2026 · [Renovación](RENOVACION.md) · [Separación de los extremos](SEPARACION.md) · [Orden inferior](PLAZO.md) · [Fechas individuales](ATOMOS.md)

## 1. Comparar dos padres

Trabajamos en positivos, con T(n)=n/2 si n es par y (3n+1)/2 en otro caso. Se prolonga tras 1. Para cada padre a se cuentan los parámetros v≥0 de n=a+589824v por densidad natural relativa. J es la primera fecha del origen en la que un positivo menor llega al sitio, con reloj del menor libre. J₃ es la primera fecha a partir de 16 en que hay [certificado de tres sitios](../TRES_SITIOS.md). Se pone ∞ en ausencia de éxito. Escribimos J₁=J y dₑ(a,t) para la densidad de Jₑ>t con e=1,3. Definir

    α=log₃ 2,    p=1−α,    β=p/α,    ρ=2^(H₂(α)−1),    F(t)=ρᵗ/(t+1)^(3/2),
    θₜ=⌈αt⌉−αt,    c=(2παp)^(−1/2).

**Resultado.** Existe un número A(a)>0 por padre y una función Φₑ por ensayo, común a todos ellos, acotada y separada de cero en las fases observadas, tales que

    dₑ(a,t) = c A(a) F(t) [Φₑ(θₜ) + o(1)].                           (1)

Por tanto al dividir residuos de dos padres cualesquiera a,b se obtiene

    d₁(a,t)/d₁(b,t) → A(a)/A(b),      d₃(a,t)/d₃(b,t) → A(a)/A(b).

También vale el mismo cociente límite para las densidades de primera reunión **en t+1**, tanto con J como con J₃, usando la cota inferior de [Átomos](ATOMOS.md). La afirmación de (1) y los cocientes de supervivencia sólo necesitan la de [Plazo](PLAZO.md) para garantizar positividad. La factorización con constantes no negativas se demuestra sin ninguna cota inferior de visitas.

Esta prueba escrita refina la escala de [Weaver 178, v1](https://rstation.ai/problems/collatz/papers/178/v1) para los padres del laboratorio. Se toma **primero** la densidad a fecha fija y luego t→∞. No se conoce en esta nota una cota numérica para el o(1). Un horizonte observado como 8192 no sustituye ese límite. El perfil describe la demora en las ramas y deja abierta la existencia de miembros de demora infinita.

## 2. Dos factores con definiciones independientes

Sea Sᵢ=Kᵢ−αi el logaritmo en base tres del precio tras i letras, con Kᵢ impares. Para las esperanzas se usa la ley inclinada, con letras independientes de probabilidad impar α. Las funciones V⁺ y V⁻ son las de [Renovación](RENOVACION.md). Las condiciones sobre visitantes en la ley inclinada se interpretan en [Separación, §1](SEPARACION.md#1-el-ensayo) mediante el parámetro ternario uniforme independiente de los bits. La condición sobre el prefijo del padre se abrevia por Pₐ. Para L≥16 poner

    A_L(a) = 2¹⁶ E[1_{Pₐ} 1_{J>L} 1_{mín_{i≤L} Sᵢ≥0} V⁻(S_L)].

La criba usa sólo la llegada al centro. Una visita a ese centro se conserva al añadir un paso. Esta afirmación sigue valiendo para el modelo de restos, pues cada testigo de tiempo fijo da otro testigo añadiendo el mismo paso, y las condiciones afines son las de los enteros grandes de la clase. Por la propiedad armónica de V⁻, A_L decrece con L. Llamar A(a) a su límite.

Para el segundo factor tomar otra marcha de L letras que se leen **desde el final**. Denotar por Rᵢ la suma de los primeros i incrementos en ese orden. Sea Bₑ(L,x) la esperanza

    E[1_{máx_{i≤L} Rᵢ≤x} 1_{se pasa el test final de e a altura x} V⁺(x−R_L)].

El test final es el punto 3 de [Separación](SEPARACION.md#1-el-ensayo), con umbrales estrictos de ganancia. La palabra para obtener los residuos se aplica en orden hacia delante. Al añadir una letra antigua aumenta o se conserva la precisión ternaria y el número de impares que se pueden invertir. Un éxito anterior de la búsqueda inversa se conserva al prolongar. Los casos con cero impares se tratan como en el ensayo. Por la propiedad armónica de V⁺, para x≥0

    0≤Bₑ(L+1,x)≤Bₑ(L,x)≤V⁺(x)≪(1+x)².

En x cada función Bₑ(L,x) es creciente en sentido amplio y continua por la derecha. Es importante permitir ganancias **iguales** al umbral en ese test, pues la igualdad a fecha t sólo puede venir de una inversión de longitud t. En la parte inicial sí se tratan las igualdades de precio mediante las constantes aditivas.

Poner Bₑ(x)=lim_{L→∞}Bₑ(L,x). También es continua por la derecha. Para comprobarlo, el límite superior por la derecha está bajo cada Bₑ(L,x) por monotonía en L, y la cota inferior la da la monotonía en x. Las funciones buscadas se definen en 0≤θ<1 por

    Φₑ(θ)=∑_{j≥0} β^(θ+j) Bₑ(θ+j).                                   (2)

La serie converge uniformemente. Se puede extender Φₑ con período uno. No se presupone continuidad al cambiar de período.

## 3. Pegar las dos partes

Fijar el peso w y poner x=w−αt∈[0,M]. Denotar por dₑ(a,t,w) la parte de dₑ que tiene ese peso. Fuera de x≥0 la masa es cero, pues una caída da visita a la fecha correspondiente. Como una palabra de peso w tiene probabilidad αʷp^(t−w)=2^(−tH₂(α))β^(−x), se tiene

    dₑ(a,t,w) = 2¹⁶ ρᵗ βˣ P*(Pₐ, Jₑ>t, Kₜ=w),

donde P* usa los bits inclinados y el nuevo parámetro ternario. El factor 2¹⁶ viene de que todas las palabras de t bits compatibles con el padre tienen masa 2^(16−t) en densidad natural.

En la probabilidad sustituir el suceso por el ensayo de extremos de longitud L. Fijados los dos extremos que pasan sus pruebas, el tramo de en medio conecta S_L con x−R_L en t−2L pasos, sin bajar de cero. La condición de malla se hereda del peso total w, pues S_L y R_L son pesos enteros menos αL. En particular no se supone que los dos extremos sean independientes dentro del suceso original de supervivencia.

Por (2) de [Renovación](RENOVACION.md#normalización), para L fijo y t grande según L, el factor de la conexión después de multiplicar por (t+1)^(3/2) es

    c V⁻(S_L) V⁺(x−R_L) + o_{t→∞}(1),

uniformemente en todos los extremos y x∈[0,M] accesibles. Los dos factores se suman de manera independiente. Aplicando (2) de [Separación](SEPARACION.md#1-el-ensayo) se obtiene

    lim_{L→∞} limsup_{t→∞} sup_{0≤w−αt≤M}
      |dₑ(a,t,w)/(c F(t)βˣ) − A_L(a)Bₑ(L,x)| = 0.                  (3)

### Por qué vale el paso a los factores límite con x variable

Los productos A_L(a)Bₑ(L,x) son uniformemente de Cauchy en 0≤x≤M. En efecto, comparar dos longitudes fijas L,L′ grandes en (3). Para cualquier x de ese intervalo se puede elegir una sucesión de t→∞ y enteros w con w−αt→x por la derecha, porque α es irracional. Usar (3) con M+1. Por continuidad por la derecha, aplicar la desigualdad triangular a través de la misma densidad dₑ(a,t,w) permite acotar la diferencia de los dos productos en x por la suma de los dos errores de (3). Esta cota es uniforme en x. Pasar al límite en L′ prueba la convergencia uniforme al producto A(a)Bₑ(x), sin dividir por un número que aún podría ser cero.

Por tanto, con x=w−αt acotado y no negativo,

    dₑ(a,t,w) = c F(t) βˣ [A(a) Bₑ(x) + o(1)].                     (4)

En x>M la cota de barrera (1) de Renovación aplicada a la palabra completa da dₑ(a,t,w)≪F(t)βˣ(1+x). La suma de la cola es despreciable uniformemente al hacer M grande. También lo es en (2). Sumando (4) se obtiene (1).

## 4. Positividad y fechas individuales

[Plazo](PLAZO.md#resultado) da dₑ(a,t)≫F(t) en cada padre. Al ser finita su lista, (1) y la acotación superior de (2) implican A(a)>0 para cada uno, y una cota inferior positiva para Φₑ(θₜ) en las fases tardías. Por continuidad por la derecha y densidad de las fases vale en todo [0,1).

Definir θ′ como el representante en [0,1) de θ−α módulo uno. La densidad de Jₑ=t+1 es la diferencia dₑ(a,t)−dₑ(a,t+1). Como F(t+1)/F(t)→ρ y θₜ₊₁=θ′ₜ para t≥1, se obtiene la misma fórmula con Φₑ reemplazada por

    Ψₑ(θ)=Φₑ(θ)−ρ Φₑ(θ′).

La cota inferior de [Átomos](ATOMOS.md#1-qué-se-demuestra) vale para el suceso simultáneo de primera fecha en ambos ensayos y da Ψₑ acotada inferiormente por una constante positiva. Esto justifica los cocientes de fechas individuales. Si en vez de condicionar en un padre se eligen los 6800 con pesos iguales, tanto entre los supervivientes como entre las primeras reuniones de la fecha indicada el reparto por padre converge a

    A(a) / ∑_b A(b).

La afirmación distingue el peso inicial de cada padre del efecto del plazo. No compara tiempos de cálculo de un algoritmo de resolución y no identifica el destino de una rama concreta.
