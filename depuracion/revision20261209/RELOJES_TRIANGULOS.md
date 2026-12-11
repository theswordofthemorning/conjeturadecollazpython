# Cigarras. Umbrales exactos de sincronización en los triángulos de Cerdá

Para el mapa abreviado T(x)=x/2 si x es par y T(x)=(3x+1)/2 si es impar, partimos de la pareja (X,9X+D). X tiene ley uniforme 2-ádica y el contador de impares del segundo punto empieza dos por delante. D=+1 corresponde al terminal inicial par de Cerdá y D=−1 al impar. La pareja se absorbe en el primer paso A en que coinciden tanto sus posiciones como sus contadores. Sea Mₜ el número de pasos de índices 0,…,t−1 que separan dos contadores empatados. Se congela el proceso al absorber. Escribimos pₑ(t)=Pₑ(A>t), gₜ(e)=Eₑ Mₜ y g(e)=Eₑ M. En diferencias, el orden de los signos es siempre **familia impar menos familia par**.

## Resultados para todos los plazos

| Magnitud | Empate | Signo negativo | Signo positivo |
|---|---|---|---|
| Diferencia de probabilidades de seguir sin sincronizarse a tiempo t | t=0,…,4 | Ningún t | Cada t≥5 |
| Diferencia en las salidas acumuladas en promedio hasta t | t=0,1,2 | t=3,…,16 | Cada t≥17 |

Para cada entero t≥5 la primera diferencia es **mayor que 1/(1000√t)**. La segunda diferencia también es la de los niveles medios a tiempo t: en un paso el aumento esperado del nivel es el indicador de salida y ambos niveles iniciales son dos.

En la [reducción exacta de los triángulos](VECINDADES_Y_TRIANGULOS.md), la profundidad N de los certificados vecinos corresponde a t=N−1. Por tanto **N=6 es la primera profundidad que distingue las fracciones, y las distingue para siempre**. A N=6, coinciden los certificados en una de 32 clases en la familia par y en ninguna de las 32 en la impar. A N=16 coinciden en 3829 y 3053 clases de 32768, respectivamente. Las dos leyes del tiempo A quedan ordenadas por dominancia estocástica. El teorema 7.2 de Leen identifica además el límite de √t por la diferencia de supervivencias con 2Δ/√π. La [brecha de medias](BRECHA_TRIANGULOS.md) da 0,1092 < 2Δ/√π < 0,3758. La prueba del signo para todo t que sigue emplea el núcleo, las esperas de Leen y las [cotas globales para g](COTAS_CAPACIDADES.md); prescinde de una tasa de convergencia al límite. [Cerdá Bennassar, §§6–8](https://doi.org/10.5281/zenodo.24944215). [Leen, §§2 y 7](https://doi.org/10.5281/zenodo.23268751).

## Certificado firmado con el tiempo de llegada

El estado orientado es e=(s,D) para la pareja (X,3ˢX+D). En nivel cero se identifica D con |D| por intercambio de las coordenadas. El núcleo elige dos sucesores equiprobables. La recompensa r vale uno si s=0 y D es impar, cero en otro caso. En tiempo cero iniciamos con Q=2³⁴ unidades en (2,−1) y −Q en (2,+1). En cada capa se mandan w unidades a cada hijo de una masa 2w, y se anotan 2wr en la recompensa firmada R. Cualquier resto de signo ±1 se reserva en el estado y tiempo originales. Al salir del recinto s≤18, |D|≤12000000 y |D|≤512·3ˢ se reserva la masa íntegra en el hijo y tiempo reales. La masa que llega a la absorción contribuye cero. Las transferencias restantes avanzan hasta T=300.

Para un estado vivo e llamemos aᵢ a la masa reservada allí en el tiempo i. Sean Sᵢ=Σⱼ₌₀ⁱ aⱼ, u=max(0,maxᵢ Sᵢ), l=min(0,minᵢ Sᵢ). Si xᵢ es creciente en sentido amplio,

    Σ aᵢ xᵢ = S_T x_T − Σᵢ₌₀ᵀ⁻¹ Sᵢ(xᵢ₊₁−xᵢ) ≥ u x₀ − (u−S_T)x_T.

Si xᵢ decrece y 0≤xᵢ≤32, la misma identidad da 32l≤Σ aᵢxᵢ≤32u. Para supervivencia se toma xᵢ=pₑ(t−i), creciente en i. Para salidas se toma xᵢ=gₜ₋ᵢ(e), decreciente en i. Todos los estados usados tienen s≤19 y |D|/3ˢ≤769; la barrera g≤28+[min(17s,167)+√(4+|D|/3ˢ)]/64 da g<32.

En cada capa t≤T se evalúa la masa activa en el plazo actual, con pₑ(0)=1 y g₀(e)=0. Sea m la suma activa. Para supervivencia los numeradores inferior y superior son m+Σ(Sₜ−u) y m+Σ(Sₜ−l); para salidas, R+32Σl y R+32Σu. A tiempo T se añade a las reservas la masa que seguía activa. Para t≥T la diferencia de supervivencias queda entonces acotada inferiormente por

    Q⁻¹ Σₑ [uₑ pₑ(t) − vₑ pₑ(t−T)],      vₑ=uₑ−S_T(e) ≥ 0.

Esto conserva la dirección de la desigualdad cuando dos masas de signo opuesto llegan al mismo estado en pasos distintos. Para las salidas, R+32Σl es ahora una cota inferior simultánea para todo t≥T en unidades de 1/Q.

| Cantidad entera verificada | Numerador sobre Q |
|---|---:|
| Cota mínima de supervivencia en t=5,…,300 | 15399552 |
| Cota mínima de salidas en t=17,…,300 | 47972352 |
| Cota inferior de salidas simultánea en t≥300 | 1063330610 |
| a=Σs uₑ /Q | 1500055139 |
| b=Σ(s+32)vₑ /Q | 237391889 |
| c=Σvₑ /Q | 5167939 |

En particular a>87/1000, b<14/1000 y c<301/1000000. Las 131072 clases de X módulo 2¹⁷ se recorren además por los dos mapas físicos con sus contadores en el orden original. A t=16, las diferencias exactas de supervivientes y de salidas son 1471/65536 y −134/65536. A t=17 la diferencia de salidas es 366/131072 por la cuenta directa de esa profundidad. Estos controles distinguen los dos relojes.

## Cota superior efectiva para cada estado reservado

Ponga h=s+g(e). Para H>s, detenga el proceso cuando llega al nivel H o se absorbe. La probabilidad de llegar a H es ≤h/H. En efecto, la primera caminata de direcciones tiene probabilidad s/H de llegar; cada salida desde cero inicia otra en uno con probabilidad 1/H. Se suma sobre las salidas usando la ley condicional al iniciarlas.

Antes de tocar 0 o H, la caminata simple que empieza en i visita un nivel j positivo en media 2min(i,j)(H−max(i,j))/H veces. Esta expresión resuelve la ecuación de diferencias con fronteras nulas. Una visita a j dura en media a lo sumo eⱼ+2 pasos físicos incluida la transición final. Aquí eⱼ=v₂(3ʲ−1), igual a 1 en j impar y a 2+v₂(j) en j par. Es la cota de esperas de Leen. Sumando la primera caminata y las que empiezan tras las salidas, el coste físico esperado en niveles positivos antes de la parada es como máximo

    2h Σ_{j=1}^{H−1} (1−j/H)(eⱼ+2) ≤ (9/2)h(H−1).

En efecto, Σⱼ₌₁ⁿ(eⱼ+2)≤3n+⌊n/2⌋+Σⱼ₌₁ⁿv₂(j)≤9n/2. Sumar estas cotas parciales con peso 1/H da la desigualdad.

Para el coste en nivel cero usamos V(d)=√(4+|d|), con valor cero en el cementerio. La [deriva de retorno](COTAS_CAPACIDADES.md) antes de la espera en cero da E[V en el primer retorno bruto]≤min(17s,167)+√(4+|D|/3ˢ)≤196. Si s=0 se empieza en el estado actual. Desde un desplazamiento impar d de salida, la media de V en el siguiente retorno bruto es ≤(16/25)V(d)+19. En efecto, después del primer paso la coordenada normalizada vale ±d/2+1/6; se aplica la deriva del retorno desde uno. Los tramos pares en nivel cero tampoco aumentan V en media, por concavidad. Si L es la suma esperada de V en los retornos brutos, incluido el inicial, resulta

    L ≤ (25/9)(196+19g(e)).

Para justificar la suma, corte en m retornos. Las V en los estados de salida correspondientes tienen suma esperada a lo sumo la de los estados brutos anteriores. La desigualdad finita es Lₘ≤196+(16/25)Lₘ+19g(e); se pasa al límite por monotonía. Desde un d bruto no nulo hay exactamente v₂(d) pasos pares antes de salir. Si v₂(d)=k, k²≤4+2ᵏ≤4+|d| (se comprueba hasta k=4 y se induce). Por tanto la espera total en cero, contando además los pasos de salida, tiene media ≤L+g(e)<2300.

Dividiendo el coste esperado hasta la parada por n y sumando la probabilidad de alcanzar H, obtenemos para n≥32100, con H=⌈√(2n)/3⌉>19,

    pₑ(n) ≤ h/H + [(9/2)h(H−1)+2300]/n ≤ 17(s+32)/(4√n) + 2300/n.

Aquí 3√2<17/4. La cota es uniforme en todo el soporte concreto del certificado.

## Cota inferior y empalme de plazos

Al nivel positivo s, la caminata simple de direcciones puede efectuar a lo sumo una transición por paso físico. La probabilidad de que siga por encima de cero tras sus primeras n direcciones y no haya tocado cero es qₛ(n), una cota inferior para pₑ(n). Para s=0 se usa q₀=0. Por reflexión qₛ(n)=P(1−s≤Sₙ≤s), donde Sₙ es la caminata simétrica desde cero; exactamente s de esos enteros tienen la paridad de n.

Si n≥32400 y 0≤s≤19, qₛ(n)≥3s/(4√n). Para verlo, la masa central en 2m pasos es Cₘ=binom(2m,m)/4ᵐ. La sucesión √(2m)Cₘ aumenta porque el cuadrado del cociente de dos términos sucesivos es (2m+1)²/[4m(m+1)]>1. En 2m−1 pasos la masa central también es Cₘ. La cuenta en m=50 da por tanto masa central ≥0,79/√(n+1) en todo el intervalo necesario. Para llegar a cualquiera de los s sitios bastan diez cocientes de masas contiguas de la paridad correcta. Cada cociente hacia afuera es (n−k)/(n+k+2)≥1−40/32400. Por Bernoulli su producto es ≥1−400/32400. Multiplicando por √(n/(n+1))≥0,99 queda un coeficiente mayor que 3/4.

Para 300≤t≤32400 se toma la supervivencia positiva al plazo 32400 y se usa uno para cada probabilidad negativa. Así la diferencia es ≥(3/4)a/180−c>1/17000. Como √300>17, también supera 1/(1000√t). Para t≥32400, t/(t−300)≤101/100. La desigualdad del certificado y las dos cotas de esta nota dan

    √t [p₋(t)−p₊(t)] ≥ (3/4)a − (101/100)[(17/4)b+2300c/180] > 1/1000.

Para 5≤t≤300 el mínimo tabulado supera 1/2000 y √t>2. Esto cubre todos los enteros.

**Bloques de comparaciones.** Para cada N≥6 y dos bloques de m índices vecinos con orígenes arbitrarios, la familia impar tiene más fallos si m≥115000·2^(N−1). En efecto, sea J=2^(N−1) el período, q=⌊m/J⌋ y f₊, f₋ las fracciones de fallo por período. En el bloque impar hay al menos qJf₋ fallos y en el par a lo sumo (q+1)Jf₊. Basta q(f₋−f₊)>f₊. En los primeros 300 pasos la diferencia supera 1/2000 desde t=5, y entre 300 y 32400 supera 1/17000. Más allá, para la familia par h<24 por las cotas individuales y la cota de salida da √t f₊≤102+2300/180<115, mientras que √t(f₋−f₊)>1/1000. La constante 115000 es suficiente; la [cota de 256 períodos](BRECHA_TRIANGULOS.md) vale para profundidades suficientemente grandes.

Sigue abierto el coeficiente del sesgo al truncar M y el siguiente término de la diferencia de supervivencias. Todo el resultado se refiere a la ley de parejas y a las proporciones de certificados; la convergencia de cada trayectoria entera de Collatz sigue abierta.

## Reproducción y alcance de la formalización

    g++ -std=c++17 -O3 certificar_relojes.cpp -o /tmp/certificar_relojes
    /tmp/certificar_relojes completo
    python3 -B cotejar_relojes.py completo /tmp/certificar_relojes

Los comandos se ejecutan en la carpeta de la nota. El [programa C++](certificar_relojes.cpp) emplea aritmética entera con signo; la masa absoluta total emitida en una capa es ≤2Q y el contador acumulado es ≤2QT. El [verificador NumPy](cotejar_relojes.py) comprueba cada arista usada evaluando T(X) y T(3ˢX+D) para X=0,1. Reconstruye las 300 capas, sus sumas por estado y los cinco números de cierre con acumulación vectorial entera. Ambos usan el mismo índice de estados, creado temporalmente y comprobado contra las coordenadas físicas. El cotejo incluye 10779061 estados y la enumeración literal para el borde inicial. El perfil miniatura ejercita el algoritmo con una caja de prueba. [Capas exactas](evidencia_relojes_capas.txt) · [Cotejo y axiomas](evidencia_relojes.txt).

[Lean](RelojesCigarras.lean) cubre sumación por partes y su desigualdad firmada, las comparaciones numéricas y el empalme escalar. El núcleo, la caminata, la deriva y la interpretación del plazo tienen pruebas escritas. La tabla completa se verifica por los dos programas.

Los [tres alumnos de una rampa](ALUMNO_MENOS_TRES.md) realizan ambos relojes en cuatro enteros consecutivos.
