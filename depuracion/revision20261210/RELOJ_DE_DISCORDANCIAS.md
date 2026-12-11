# Cigarras y Vicuñas. Qué parte del reloj cambia realmente el nivel

En la cadena de dos trayectorias, observe sólo los pasos de paridades opuestas, que cambian en uno el desfase de las cuentas. En una excursión larga de nivel positivo, los niveles impares consumen en promedio **dos pasos físicos por visita procedente de un nivel par**, con una ley exacta independiente de la historia anterior a la partida. Esto limita el ritmo del reloj en la escala crítica de los grupos visitantes.

Sea α=ln(9/8)/(ln 2−(ln 3)/2). Para λ>0 fijo, sea fᵦ(λ) la fracción de semillas en que falta el grupo b+⌊λ√b⌋ antes del descenso de m=8ᵇu−5 (vale también para el signo menos). Con Φ la distribución normal estándar,

    2Φ(√(3/2) λ/√α)−1 ≤ liminf fᵦ(λ)
        ≤ limsup fᵦ(λ) ≤ 2Φ(√(13/4) λ/√α)−1.

En particular para **cualquier** distribución límite subsecuencial W de la anchura (Uᵦ−Lᵦ)/√b se tiene

    √(3/(πα)) ≤ E[1/W] ≤ √(13/(2πα)).

El extremo superior se mejora a 2/√(πα) si se admite el equivalente de Leen para cada pareja fija. La media inversa de la anchura macroscópica y la media inversa de la longitud finita del tramo central tienen comportamientos diferentes.

## Ley exacta en los niveles impares

Al cambiar desde un nivel par i≥2 con aditivo impar d, la coordenada del hijo en nivel i+1 es (3d+1)/2 y en nivel i−1 es (d−3^(i−1))/2. Sus paridades son opuestas, pues 3^(i−1)≡3 módulo cuatro. Se entra así en un nivel impar con aditivo par exactamente con probabilidad 1/2, cualquiera que fuese el estado al salir. Si el aditivo llegó impar, basta un paso físico para volver a cambiar de nivel. Si llegó par, v₂(3ʲ−1)=1 en el nivel impar j; cada preparación tiene una rama que deja aditivo impar y otra que lo mantiene par. La duración, incluida la transición de salida, es 1+G, para G geométrica de parámetro 1/2 en 1,2,…. Por tanto la duración de esa visita impar tiene, vista **antes** de elegir el signo en el nivel par anterior, la ley

    1 con probabilidad 1/2,       1+G con probabilidad 1/2.

Es exactamente la geométrica de parámetro 1/2, ya que P(duración>k)=2^(−k) para k≥1. La media es dos y existe momento exponencial cerca de cero. Esta ley condicional constante da duraciones impares independientes entre sí en la sucesión que se prolonga artificialmente con copias de esa ley después de matar al paseo en cero. Pueden estar correlacionadas con las direcciones del propio paseo. Si se parte de un nivel impar, la primera visita se descarta para la cota inferior y tiene cola geométrica uniforme para la superior.

Sea σ el número de cambios hasta alcanzar cero, y τ el tiempo físico que éstos ocupan. Sobre σ>n hay n visitas, alternadamente pares e impares. Cada visita par dura al menos uno. Por concentración exponencial de la suma de las duraciones impares, para todo ε>0 la probabilidad de que σ>n y esos n cambios ocupen menos de (3/2−ε)n pasos es O_ε(exp(−c_ε n)), uniformemente en el estado inicial positivo. Esta cota no condiciona la ley independiente de las duraciones a la supervivencia.

## Comparación superior del tiempo físico

En un nivel par i>0 sea eᵢ=2+v₂(i). La duración física está dominada por eᵢ+G: si v₂(d)<eᵢ es ≤eᵢ y en el otro caso tiene exactamente la ley eᵢ+G. Se pueden completar las visitas donde la cota es determinista con una geométrica auxiliar independiente. Las geométricas de las visitas pares tienen ley condicional constante, y al completar el paseo tras la parada su suma dividida por n tiende a uno, contando n/2+O(1) visitas. Las duraciones impares aportan también uno en esta escala.

Queda la suma de los eᵢ pares. Extienda las direcciones justas del paseo a toda la recta y defina el coste en cero como cero; para i negativo par use 2+v₂(|i|). Hasta la parada sólo se cuentan términos del paseo extendido y son no negativos. Si el nivel inicial es O(√n), el coste extendido en n cambios, dividido por n, tiende en probabilidad a **dos**. Para comprobarlo, el número de visitas a índices pares es n/2+O(1) y el coste fijo dos por esos índices aporta uno (las visitas a cero son O(√n) en esperanza). Para la valoración se utiliza Σ_{k≥1}1_{2ᵏ|i, i≠0}. Al truncar en k≤K fijo, las frecuencias temporales del paseo simple módulo 2ᴷ tienden a la uniforme, también en período dos; la afirmación es uniforme sobre el número finito de residuos iniciales. La contribución límite truncada es Σ_{k≤K}2^(−k).

Para el resto, en el paso j la probabilidad de estar en un residuo dado módulo 2ᵏ es ≤2^(1−k)+C/√(1+j). La distribución binomial vive en una paridad y es unimodal: en cada lado de su modo, los términos espaciados en 2^(k−1) lugares se mayoran por los bloques intermedios más el término máximo. Hasta n pasos sólo hay O(ln n) niveles k con algún múltiplo no nulo visitable. La esperanza del resto normalizado es O(2^(−K)+(ln n)/√n). Se hace crecer K. Esto prueba la afirmación por truncación y Markov.

En consecuencia, para cada ε>0 y nivel inicial O(√n), la probabilidad de que σ≤n y τ>(4+ε)n tiende a cero. Se han sumado los costes extendidos sin condicionar a que el paseo sobreviva; basta su dominación del coste efectivamente gastado.

Se puede mejorar 4 a **13/4** aprovechando que las dos direcciones al salir de un nivel impar i no pueden producir a la vez estancias pares largas. Para d impar los dos aditivos hijos u,v cumplen

    u=(3d+1)/2,   v=(d−3^(i−1))/2,   u−3v=(1+3ⁱ)/2≡2 (mod 4).

Por tanto ambos son impares, o bien ambos son pares y exactamente uno tiene valoración uno. En el primer caso las duraciones pares son uno; en el segundo, una dura exactamente dos y la otra tiene media ≤max(e_(i−1),e_(i+1))+2. En i=1 la llegada a cero se cuenta con duración cero. Así, antes de elegir el signo en un nivel impar positivo, la siguiente duración par tiene media a lo sumo

    A(i)=3+max(v₂(|i−1|),v₂(|i+1|))/2,

tomando aquí la valoración de cero **igual a cero sólo para definir A(±1)**. En el horizonte de n cambios partiendo de O(√n), sus segundos momentos condicionales son O((1+ln n)²), por la dominación geométrica y el tamaño máximo del nivel. Las duraciones pares menos sus medias condicionales suman o(n) en probabilidad: son diferencias de martingala entre partidas impares sucesivas, de varianza total O(n(1+ln n)²). Se ponen en cero los costes posteriores a la parada. Un posible primer coste par anterior a la primera partida impar aporta o(n).

La suma de los mayorantes A(i) se domina añadiendo las visitas impares de la caminata prolongada. Aparte de i=±1, para cada i impar el máximo de las dos valoraciones es su suma menos uno, pues exactamente un vecino es múltiplo de cuatro y el otro tiene valoración uno. La media de cada valoración vecina sobre los índices impares es dos, por la misma truncación en módulos que antes (la traslación por una unidad conserva la cota de los restos). Las visitas a ±1 son O(√n) en esperanza. En n cambios la mitad de los índices son impares; la suma de A(i) dividida por n tiende por tanto a (3+3/2)/2=9/4. Con la contribución uno de las estancias impares resulta 13/4 para el reloj superior.

## Aplicación a la altura de la rampa

En el corte de la rampa el grupo e=b±⌊λ√b⌋ y el candidato empiezan con nivel g=⌊λ√b⌋. Sus interceptos respecto al parámetro común son −1 y −5, de modo que, salvo O(1/b), ambos tienen módulo ≤b⁴ en todas las O(b) fechas relevantes. Al primer empate de pesos la distancia física es entonces ≤2b⁴. Si ese empate precedió al horizonte h por una fracción fija de b, la [cota de Cigarras](CIGARRAS_ORDEN_DE_LA_COLA.md) da probabilidad o(1) de que siga sin fusión en h, usando la ley fresca en el momento del empate. Por la [concentración del descenso](INTERVALO_DE_VISITANTES.md) se puede tomar h entre (α−η)b y (α+η)b con η arbitrariamente pequeño.

Para el paseo simple desde g, P(σ>n)=P(−g<S_n≤g) por reflexión. Si g/√n→z≥0, esta probabilidad tiende a 2Φ(z)−1. La cota inferior del reloj aplica primero n≈h/(3/2−ε); la superior usa n≈h/(13/4+ε) y deja la pequeña holgura posterior al empate. Redondear al entero vecino y después enviar ε,η a cero demuestra las dos cotas del enunciado.

La [ley uniforme de la posición central](POSICION_EN_EL_INTERVALO.md) expresa cualquier límite del fallo en λ como E[min(λ/W,1)] para la misma subsucesión. Al dividir por λ y hacer λ↓0 se obtiene E[1/W] por convergencia monótona, con las cotas anunciadas. Para la mejora condicional, en el horizonte determinista H=⌊αb⌋ se puede comparar directamente el grupo central y el grupo a distancia j=⌊λ√b⌋. El [traslado al descenso](POSICION_EN_EL_INTERVALO.md#transferencia-de-los-tramos-al-primer-descenso) permite hacerlo con error o(1). Para un ancho auxiliar r fijo, encadene ⌊j/r⌋ parejas de distancia r y una última de distancia <r. La estacionariedad da la cota de fallo por suma aunque las parejas se solapen. La pareja separada r tiene nivel r y aditivo 3ʳ−1. Su supervivencia a H es equivalente, bajo Leen, a 2[r+f(r,3ʳ−1)]/√(πH), con f la media de salidas. Esta media está uniformemente acotada en r por la [barrera de capacidades](../revision20261209/COTAS_CAPACIDADES.md), pues (3ʳ−1)/3ʳ≤1. Primero b→∞ y luego r→∞ dan E[min(λ/W,1)]≤2λ/√(πα).

## Cuánta media inversa queda en tramos pequeños

Para un estado fijo vivo (g,d), la cota inferior del reloj tiene un error exponencial. Por reflexión y la asintótica binomial con g fijo da liminf √h p_(g,d)(h)≥√(3/π)g (trivial para g=0). Aplique primero esta cota desde cada estado alcanzado en un plazo fijo j. La esperanza del nivel en j es g+E[Mⱼ], porque el nivel tiene deriva cero cuando es positivo y sólo se incrementa en media por las salidas de cero. Dejando crecer j,

    liminf √h p_(g,d)(h) ≥ √(3/π)[g+f(g,d)].

Para el tramo S_H a plazo H se conoce exactamente E[1/S_H]=p_(1,2)(H). En el estado (1,2) una rama lleva a (1,1) y otra vuelve al mismo estado, ambas sin recompensa, por lo que f(1,2)=f(1,1)≥3. De ahí

    liminf √b E[1/S_H] ≥ √(3/(πα))[1+f(1,1)].

En cambio, para cada η>0 la contribución de S_H≥η√b a esa media reescalada tiene límite superior ≤√(13/(2πα)). En efecto, tome una subsucesión débil donde S_H/√b tienda a W (tiene la misma ley límite que la anchura); x↦1_{x≥η}/x es acotada y semicontinua superiormente en [0,∞), poniendo cero bajo η. Por tanto la contribución límite es ≤E[1/W]. Resulta que **al menos la fracción 1−√(13/6)/4>63 %** de la media de 1/S_H se concentra en S_H<η√b en límite inferior, para cada η>0. Bajo Leen, la media total multiplicada por √b tiende a 2[1+f(1,1)]/√(πα) y la mejora anterior eleva la fracción garantizada al **75 %**. Se trata de una fracción de la media inversa, no de la población de semillas.

[Verificador de las esperas y ocupaciones](cotejar_reloj_discordancias.py) · [Lemas Lean](CigarrasOrdenCola.lean) · [Evidencia](evidencia_reloj_discordancias.txt). La ley de la caminata, las comparaciones en probabilidad y la extracción del momento macroscópico tienen prueba escrita.
