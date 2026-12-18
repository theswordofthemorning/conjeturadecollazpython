# Cigarras · Cifras de origen conservando los bloques bajos

18 de diciembre de 2026 · [Aplicación a los visitantes](DESFASE.md) · [Barrera de la marcha](RENOVACION.md)

## 1. Qué se puede dejar fijo

T divide por dos en los pares y lleva un impar a (3n+1)/2. En una palabra binaria U de l letras, una letra 1 representa una entrada impar. X(U) es el único resto módulo 2ˡ que produce U. Con A(i) el peso hasta i, usar

    λ=log₂3,   α=1/λ,   p=1−α,   Hᵢ=λA(i)−i,
    ρ=2^(H₂(α)−1),   F(l)=ρˡ/(l+1)^(3/2),   f(l)=(log l)²/log log l.

H₂ es la entropía en bits. Los logaritmos sin base son naturales. Aquí H es la altura en base **dos**, igual a λ veces la de [Renovación](RENOVACION.md). E es el conjunto de palabras de longitud l con Hᵢ>0 para 1≤i≤l. Su ley es la uniforme. Es la ley que se obtiene en E_{l+1} de [Weaver y Wren, artículo 91, versión 1](https://rstation.ai/problems/collatz/papers/91) suprimiendo el último bit libre.

Registrar toda la palabra exactamente, salvo esta ambigüedad en bloques alineados de cuatro posiciones. En el bloque que empieza tras 4j bits, identificar 1101 con 1110 sólo si

    l^(1/4) ≤ j ≤ l/32,     H_{4j} ≥ l^(1/64).

Llamar ℛ al registro. La altura de cada extremo de bloque se lee en ℛ. La condición de intercambio es invariante. Los dos bloques son admisibles desde cualquier altura no negativa y tienen el mismo peso.

**Lema.** Hay c,C>0 tales que, a l grande,

    E_E sup_I |P_E(X(U)/2ˡ ∈ I | ℛ) − |I|| ≤ C exp(−c f(l)).           (1)

I recorre intervalos del círculo de longitud uno, con extremos semiabiertos. Se permite elegir el intervalo según el registro. Las esperanzas son sobre el registro bajo la ley uniforme de E. No se afirma un resultado para **cada** registro.

El artículo citado prueba esta escala de equidistribución permitiendo intercambios también cerca del piso. Ese enunciado por sí solo no da (1) al revelar más bits. Usaremos su proposición 5 y su entrada aritmética (16), en intervalos disjuntos y con un solo reloj seleccionado por intervalo. Explicamos todos los cambios. Es una deducción escrita que depende de esas dos estimaciones externas.

## 2. Frecuencias y fases

Sea 1≤h≤exp((log l)³), h=2^(l−m)b con b impar. Entonces m∼l y log b≤(log l)³. Con Aⱼ=A(4j), en el rango de intercambio poner

    dⱼ=m−2−4j,    rⱼ=representante centrado de b·3^(−Aⱼ−3) módulo 2^dⱼ.

Llamar buena la fase si 98|rⱼ|>2^dⱼ, negra en otro caso. La identidad

    X(U) = −∑_{i=0}^{l−1} U_{i+1} 2ⁱ 3^(−A(i+1))   mod 2ˡ

se obtiene despejando el origen de la composición afín. Dos elecciones en un bloque ambiguo cambian hX(U)/2ˡ en ±rⱼ/2^dⱼ módulo uno. Las elecciones son equiprobables e independientes dado ℛ, por invariancia de la barrera y del peso. Cada éxito de la ambigüedad en una fase buena multiplica el módulo de la esperanza condicional de la exponencial por un factor ≤cos(π/98).

Sea W el número de fases buenas en los índices donde el registro permite la ambigüedad por tiempo y altura, independientemente de las cuatro letras efectivamente leídas. Se tiene

    E_E |E_E(exp(2πih X(U)/2ˡ) | ℛ)| ≤ θᵍ + P_E(W<g),
    θ=1−(1−cos(π/98))/64.                                            (2)

En efecto, en cada uno de esos índices, antes de leer el bloque, la probabilidad de obtener una de las dos palabras intercambiables es al menos 1/64. De las dieciséis opciones 1111 deja la mayor altura. Cada una de 1101 y 1110 deja una unidad menos de peso, o sea λ menos de altura. Para compensar λ en el resto de la palabra bastan tres unos iniciales, ya que 3(λ−1)>λ. Anteponerlos a una continuación legal de 1111 y quitar las tres últimas letras da multiplicidad ≤8. Si quedan menos de tres letras basta comparar con la continuación de unos. El bloque 1101 pasa la barrera ya que 2λ>3. Esto prueba el minorante 2/(16·8). Multiplicar los descuentos en los primeros g índices buenos elegibles y parar si no hay más prueba (2) por esperanza condicional, dando valor cero al producto que no alcanza g pruebas. La selección de cada índice se conoce antes de leer su bloque.

## 3. Dos estimaciones externas y su uso

Pasar a letras independientes con probabilidad α de uno, llamada ley inclinada. Se mata la marcha al primer i≥1 con Hᵢ≤0. El proceso (1+Hᵢ) en supervivencia y cero tras muerte es una supermartingala. El salto hacia abajo es −1, por lo que la masa que se quita al matar es no negativa. En toda la palabra, la densidad de la ley uniforme de E respecto de esta ley independiente es a lo sumo C(l+1)^(3/2). En efecto el factor de cambio tras retirar ρˡ es (p/α)^(H_l/λ)≤1 y el normalizador es ≍(1+l)^(−3/2), por [Renovación, (1) y (2)](RENOVACION.md#normalización) en una altura final acotada accesible y sumando sobre el resto. Usaremos esa pérdida polinómica una sola vez.

En un vértice negro de entrada j la etiqueta impar es K=3^(Aⱼ+3) rⱼ, con hueco s=v₃(K)−3−Aⱼ≥0. Dos vértices negros consecutivos conservan K. En efecto, con k=A_{j+1}−Aⱼ, la diferencia 3ᵏr_{j+1}−rⱼ es múltiplo de 2^d_{j+1} y su módulo no alcanza esa potencia, pues 81+16<98. Una racha negra sólo puede ganar s unos hasta su último vértice negro.

Usamos las siguientes consecuencias de [Weaver y Wren, §§2–4, (16) y (24)](https://rstation.ai/problems/collatz/papers/91).

1. En j≤m/64 sobre prefijos supervivientes,

       s ≤ C (log m)² (Aⱼ + m^(1/4)).                                  (3)

   En (16) se usa Y₀=Aⱼ+log b+5≤Aⱼ+m^(1/4). El lift (K−b)/2^dⱼ tiene módulo <14·3^Aⱼ porque |rⱼ|≤2^dⱼ/2, b≤exp((log l)³) y dⱼ≥m−2−m/16. Además Aⱼ≤4j<m y dⱼ≥1.
2. En una entrada negra mirar hasta superar s unos adicionales en tiempos de bloque. El reloj σ de (23) termina al superar s o tras observar a lo sumo C log(s+2) bloques más. Es un tiempo de parada. Si T₀ es un tope en bloques con j+T₀<⌊(m−3)/4⌋, y G cuenta las fases buenas desde j hasta j+σ, inclusive, se tiene para algún c₀>0

       E_*[(1+H_{4(j+σ)}) exp(−G) ; vivo hasta entonces, σ≤T₀ | pasado]
            ≤ C(1+H_{4j})(s+1)^(−c₀).                               (4)

   Aquí (24) se aplica con descuento de parámetro uno. El reloj observa la cuenta de unos incluso después de salirse lateralmente del conjunto negro inicial. Todo lo necesario para definirlo al entrar, salvo las letras futuras, es medible en ese momento. Las hipótesis sólo usan el vértice negro factible de partida. Se puede iniciar el análisis en el primer vértice de una ventana aunque hubiese negro en el bloque anterior. Su altura y su cuenta son las reales, sin reiniciar los exponentes.

## 4. Una sola entrada grande si hay pocas fases buenas

Escoger L=⌈(log m)⁸⌉ y tomar intervalos disjuntos de índices de bloque [a,q], empezando por a=⌈m^(1/3)⌉, con q=La−1 y siguiente a igual a q+1. Detenerse antes de rebasar ⌊m/64⌋. Hay J≍log m/log log m intervalos, todos en el rango de (1).

Fijar uno y suponer que contiene menos de τ log m fases buenas **de cualquier altura** y que A_q≥2q. La constante τ>0 será pequeña. Desde a buscar el primer vértice negro con s≥a. Antes de encontrarlo cada racha negra incorpora <a unos y salir de ella añade a lo sumo cuatro. Los demás saltos parten de una fase buena. Por tanto la cuenta al encontrarlo es O(a log m), incluyendo Aₐ≤4a. Si no se encontrara, A_q tendría la misma cota, lo que es imposible para m grande. El vértice j elegido es tiempo de parada y por (3) su hueco es ≤C a(log m)³.

Antes de q hay necesariamente suficientes unos para cruzar ese hueco y completar también las observaciones posteriores. De lo contrario,

    A_q ≤ Aⱼ+s+4+O(log(s+2)) ≤ C a(log m)³,

en contradicción con A_q≥2q. En particular σ≤q−j y G≤τ log m. Aplicar (4) con T₀=q−j, sin restringir el futuro durante la aplicación. Restringir después a G≤τ log m cuesta a lo sumo m^τ. El descuento por elegir s≥a es ≤C m^(−c₀/3). Al tomar τ<c₀/6 y usar la supermartingala hasta la búsqueda y desde el extremo del reloj hasta q, resulta para algún c₁>0

    E_*[(1+H_{4q}) ; supervivencia, <τ log m buenas, A_q≥2q | pasado en 4a]
        ≤ m^(−c₁) (1+H_{4a})                                         (5)

en supervivencia inicial. Para el tramo posterior al reloj basta retener el suceso medible de que se completó a tiempo y con G pequeño. No se condiciona en la futura cuenta A_q. La misma prueba permite la entrada al principio de un intervalo. Componer (5) sobre cualquier lista determinista de intervalos elegidos pierde un factor m^(−c₁) por intervalo, usando sólo la supermartingala entre ellos.

## 5. Las ventanas que se acercan al piso

Poner D=l^(1/64). Llamar bajo a un intervalo si hay en él un vértice con altura <D. Sobre las trayectorias vivas, la probabilidad inclinada de que al menos J/3 intervalos sean bajos es ≤C exp(−c f(l)).

En efecto, se pueden elegir al menos ⌊J/6⌋ de los intervalos bajos sin vecinos inmediatos. Fijar sus índices. En cada uno parar al primer vértice bajo. Entre el anterior y el principio a de éste median ≥a/2 bloques, también para el primero contando desde cero. Desde altura inicial ≤D por la parada anterior, sumar la cota del puente hasta altura final ≤D en los posibles tiempos de llegada. Por [Renovación, (1)](RENOVACION.md#normalización) el coste es a lo sumo

    C(1+D)³ ∑_{u≥a/2} u^(−3/2) ≤ C′(1+D)³ a^(−1/2) ≤ m^(−c₂)

con c₂>0, porque 3/64<1/6. Se usa la propiedad de Markov en los tiempos elegidos y se suman a lo sumo 2ᴶ elecciones. Como J log m≍f(l), resulta la afirmación.

Con coste exponencialmente pequeño en m^(1/3) se pueden excluir también todas las excepciones A_q<2q, por la cota binomial de la ley inclinada y α>1/2. Si W<⌊τ J log m/4⌋ y menos de J/3 intervalos son bajos, al menos ⌊J/3⌋ intervalos tienen menos de τ log m fases buenas de cualquier altura. En ellos todas las alturas eran elegibles. Componer (5) y sumar sobre a lo sumo 2ᴶ elecciones da C exp(−c f(l)). El cambio a E cuesta sólo C(l+1)^(3/2), absorbido al reducir c.

Finalmente usar (2) con g=⌊τ J log m/4⌋. El módulo medio condicional es O(exp(−c f(l))) para todas las frecuencias indicadas. La desigualdad de Erdős y Turán para intervalos, aplicada a cada ley condicional y luego promediada, con corte ⌊exp(f(l))⌋ sólo pierde un factor O(1+f(l)) en la suma armónica. Esto da (1).

## 6. Una aplicación a progresiones

Sea U de longitud t y α su probabilidad impar en la ley inclinada, como arriba. Fijar Q≥0, un resto r módulo 3^Q y un conjunto ℬ de palabras U. Suponer que se puede elegir u≥Q tal que, al anteponer u unos, el conjunto de palabras 1ᵘU con U∈ℬ pertenece a E de longitud l=t+u y es unión de clases de ℛ. En un intervalo de enteros I se tiene

    #{n∈I : n≡r mod 3^Q, palabra inicial en ℬ}
       = |I| · #ℬ / (2ᵗ 3^Q) + O(3^(u−Q) 2ˡ F(l) exp(−c f(l))).         (6)

Aquí |I| es el número de enteros del intervalo y se trabaja con positivos. Para probarlo levantar r a cada resto r′ módulo 3ᵘ. Las fuentes n=r′+3ᵘv que realizan U satisfacen

    v ≡ 3^(−u)(X(U)−r′) mod 2ᵗ.
    X(1ᵘU) ≡ 2ᵘ3^(−u)(X(U)+1)−1 mod 2ˡ.

La segunda identidad usa Tᵘ(2ᵘb−1)=3ᵘb−1. Así v/2ᵗ módulo uno se lee en X(1ᵘU)/2ˡ mediante una traslación fija que depende de r′. El intervalo de valores de v puede contarse con longitudes reales tomando I semiabierto de extremos enteros y dividiendo por 3ᵘ **sin redondear**. Cada período entero contribuye exactamente. En la parte fraccionaria se aplica (1) multiplicado por #E=O(2ˡF(l)), restringiendo a las clases de interés. Sumar sobre r′ da (6). También se puede elegir un conjunto diferente ℬ por resto r. La suma total de los errores sobre los 3^Q restos queda acotada por C·3ᵘ2ˡF(l) exp(−c f(l)).
