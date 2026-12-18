# Cigarras y Vicuñas · Primeras reuniones algo más allá de la longitud binaria

18 de diciembre de 2026 · [Ventana](VENTANA.md) · [Bloques altos](BLOQUES_ALTOS.md) · [Reloj del socio](RELOJ_SOCIO.md) · [Exceso](EXCESO.md)

## 1. Plazo del origen

En positivos usar T, mitad en los pares y (3n+1)/2 en los impares, continuando tras 1. En cada padre A={a+Mv | v≥0}, M=589824, se miden los [dos ensayos](PERFIL.md). Un visitante es un m entero, 0<m<n, que llega al sitio a un reloj propio d≥0. J₁ es la primera fecha j≥0 con visita al centro y=Tʲn. Para J₃ se empieza en 16 y se admite además tener visita a ambos lados (y−c)/3 y 3y+c, c=y mod 3, con visitantes posiblemente distintos. Sin éxito la fecha es infinita. Sea dₑ(a,t) la densidad relativa en el padre de Jₑ>t, para e=1,3.

    α=log₃2,   λ=log₂3,   p=1−α,   ρ=2^(H₂(α)−1),
    F(t)=ρᵗ/(1+t)^(3/2),    f(t)=(log t)²/log log t.

H₂ es la entropía en bits y log sin base es natural. Hay b,c>0 tales que, para t grande y log₂ X≥t−b f(t), en cada padre y cada ensayo,

    #{n≤X : n∈A, Jₑ(n)>t} = X dₑ(a,t)/M + O(X F(t) exp(−c f(t))).    (1)

Reduciendo b, lo mismo vale para la primera fecha t+1 con dₑ(a,t)−dₑ(a,t+1). Por [Átomos](ATOMOS.md) y [Perfil](PERFIL.md) esto conserva el cociente límite A(a)/A(a′) entre padres tanto para supervivientes como para primeras fechas. Es una prueba escrita con constantes sin evaluar. No alcanza un múltiplo fijo mayor que uno del número de bits.

## 2. Dos límites de reloj diferentes

L y D son enteros no negativos. Primero limitar el reloj del visitante a **d≤j+L** en cada fecha j del origen. Una visita al centro avanza junto a éste. Con los dos lados se obtiene un encuentro directo al paso siguiente o la misma terna con ambos visitantes un paso más tarde, por [Conservación](../Conservacion.lean). El plazo relativo se respeta. Por tanto se puede preguntar sólo en t, con d≤K=t+L. Se llama E_L a la supervivencia con este límite. También en las comparaciones afines vale la conservación, por realización de cada testigo en enteros arbitrariamente grandes de la misma progresión.

El ensayo afín usa las inversiones legales de un sitio 3^δ y+η, donde (δ,η) es (0,0), (−1,−c/3) o (1,c). Si w y r son los pesos, números de entradas impares, de los tramos del origen y del visitante, se admite

    G=3^(r−w−δ) 2^(j−d) > 1,

o bien G=1 con desempate por origen estrictamente menor según las constantes. Ver [Ventana, §4](VENTANA.md#4-ensayo-por-residuos-y-coste-de-una-cifra). La respuesta a plazo limitado se lee con t bits de n y Q=max(2,⌊αL+p⌋) cifras ternarias, incluyendo la pertenencia al padre. En efecto, si hay visita en un sitio se toma el reloj mínimo d. Para d>0, antes del último paso inverso no se superó el precio exigido, y ese último paso fue impar, de donde r−w−δ≤αL+p. Para d=0 basta la inversión vacía. Una inversión pide r cifras del sitio y ya se conocen w+δ. El resto c en los lados se lee con la palabra porque w≥1 allí.

Introducir además el límite absoluto **r≤D**, conservando el límite relativo. Ahora las visitas se prueban en **cada j**, pues avanzarlas puede aumentar r. Escribir E_(L,D) para esta supervivencia afín. Al escoger un visitante con cualquiera de los dos límites se puede tomar el de menor d entre las visitas con el límite relativo. En efecto, si el más rápido, de peso r₀, incumple el límite de peso, no hay uno más lento de peso r≤D. Por (3) de [Reloj del socio](RELOJ_SOCIO.md#3-preparar-el-testigo), r₀≤w+δ+α(d₀−j)+p, mientras r≥w+δ+α(d−j), con p<α. A igualdad de tiempos se usa asimismo p<1. En particular bastan las mismas Q cifras para E_(L,D).

Uniformemente en L y D,

    dens_A(E_(L,D) ∖ E_L) ≤ C F(t) exp(−c₁ D^(1/3)).                 (2)

Aquí y en el resto de la prueba de (2) se usan comparaciones afines. Se aplica la demostración de [Reloj del socio, §§3–6](RELOJ_SOCIO.md#3-preparar-el-testigo) a la primera fecha de éxito con límite relativo. Detallamos la conservación de sus hipótesis. El camino del origen está sobre la barrera de precio uno hasta t porque la caída da el visitante de reloj cero. En la primera fecha j se escoge un sitio indispensable sin solución de peso ≤D y su visita de menor d. La minimalidad se extiende a todos los tiempos porque d≤j+L. La estimación por altura final, la última letra y el precio de los prefijos inversos son los mismos. Una sincronización previa en el centro a i<j daría reloj i+d−j≤i+L, en el tramo comparado en que ese reloj es no negativo. Si i<16<j en el ensayo de tres sitios, prolongar a 16. Para j=16 en ese ensayo se trata el extremo fijo sin pedir ausencia previa, como en la estimación para j acotado. En los lados el estado final impide la sincronización previa. Las cotas para los dos casos de inversión, de masa inclinada ≤C(j+1)^(−3/2) exp(−c₂r^(1/3)) a r fijo, olvidan el límite relativo. Queda la misma barrera hasta t y se suman j y r>D como en el §6 citado. Esto prueba (2).

## 3. Qué decisiones dejan intactos los intercambios

Sea L≤ε f(t) y D=⌈f(t)³⌉. Para cada resto r₀ de n módulo 3^Q usar el [registro ℛ y la fórmula (6) de Bloques altos](BLOQUES_ALTOS.md#6-una-aplicación-a-progresiones), con u=Q unos antepuestos. El conjunto de palabras de E_(L,D) en ese resto satisface las dos hipótesis de la fórmula.

* Los precios de todos los prefijos son al menos uno. Desde el primer paso las alturas Hᵢ=λwᵢ−i son estrictamente positivas por independencia de las potencias de dos y tres. El tramo antepuesto eleva la barrera.
* Las primeras 16 letras quedan fijas. Los cambios 1101↔1110 no alteran la altura tras el bloque. Dentro de él y durante los R+4 pasos siguientes, con R=⌈(log t)¹²⌉, la altura del origen es al menos (t+u)^(1/64)−u(λ−1)−R−8. En ese rango no puede haber visita de peso ≤D ni siquiera al lado de precio menor, pues el precio del visitante es a lo sumo (3/2)^D. Tampoco se rompe la barrera. Para consultas posteriores se excluye primero un conjunto de excepción.

Si desde el bloque hasta la consulta se han leído D+1 entradas impares, se han borrado las diferencias de trits del sitio. Las divisibilidades, c y el precio son comunes. En empate G=1 se tendría d=j, r=w+δ y por tanto w≤D+1, imposible tan tarde en una palabra sobre la barrera. Si desde el final del bloque se han leído menos de D+1 impares y la altura ha podido volver a ser pequeña, se debe controlar una excepción de palabras. Excluir **tramos de bloques completos alineados** de longitud 4⌊R/4⌋ con ≤D+5 impares. Su peso se conserva en cada clase del registro. Mientras no quepa el primer tramo completo posterior, la altura sigue siendo mayor que (λ−1)D+λ. Después se usan sus D+1 impares. Así, fuera de la excepción, el ensayo reducido es unión de clases de ℛ.

La excepción en palabras sobre la barrera tiene masa binaria ≤C F(t) exp(−c₃ R). En la ley inclinada de probabilidad impar α, la cota binomial en un tramo y la unión sobre a lo sumo t inicios dan O(t exp(−c₄R)). El cambio de ley cuesta a lo sumo ρᵗ en supervivencia y se absorben los factores polinómicos. Los tramos usados para definir la excepción están enteros dentro de la palabra del origen y alineados en la palabra con u unos antepuestos.

## 4. La comparación en una octava

Sea N=2ᵏ con k≥t−b₀ f(t), I cualquier intervalo de enteros en [N,2N). El ensayo E_L usa el mismo orden físico y afín a t grande en esta región. Basta considerar una diferencia entre supervivencias. La ruta del origen permanece ≥n hasta t en cualquiera de las dos supervivencias. La física porque una caída da visita y la afín por la barrera de precios. Sobre un piso de orden N, el cociente entre la posición real y la predicción multiplicativa en ≤K pasos está entre 1 y exp(O(K/N)), por el producto de los factores 1+1/(3x) en los impares.

Para precios distintos de uno, 3ⁱ2⁻ʲ con |i|,|j|=O(t), la distancia a uno es ≥t^(−C₀) a t grande. Se usa la [cota de formas logarítmicas, teorema 12.2.1](https://maths.dur.ac.uk/users/herbert.gangl/ch.pdf#page=435) en el caso próximo a uno, tomando recíprocos si es preciso. Se deduce que la ruta del origen satisface la barrera de precios también en supervivencia física. En cualquier diferencia, un sitio que decide entre los dos tests tiene la forma 3^δy+η, con |η|≤2. El caso G=1 en la identidad

    G (m+q_V) = n+q_U+η/3^(w−αt+δ)

da el mismo desempate. Aquí q_U y q_V son los desplazamientos de entrada, no negativos, de las dos palabras. Para una visita afín rechazada físicamente, G>1 y q_U≤t/3, por la barrera. Sería preciso n(G−1)≤t/3+6. Para una visita física rechazada en el ensayo afín, G<1 y se escoge d mínimo. Si d>0 todos los sitios desde el primer paso del visitante están por encima o a la altura de n, y m≥N/2 para N grande. Por el mismo control del producto y de cada precio, q_V≤2K/3, también para d=0. Haría falta n(1−G)≤2K/3+6. Ambas desigualdades contradicen la separación. Sólo se ha usado el precio en el sitio discordante y se admiten ambos lados.

Contar E_(L,D) libre de excepciones mediante [Bloques altos, (6)](BLOQUES_ALTOS.md#6-una-aplicación-a-progresiones). El error total en I tras sumar restos está acotado por

    C 3^Q 2^(t+Q) F(t+Q) exp(−c₅ f(t)).

La excepción y la diferencia con E_L son uniones de clases módulo 2ᵗ3^Q. Para cada una, su densidad absoluta multiplicada por |I|+2ᵗ3^Q acota el conteo físico según las comparaciones afines. Basta aplicar (2) y la cota binomial anterior. Al tomar ε,b₀ suficientemente pequeños respecto de las constantes fijas, las tres pérdidas son O(N F(t) exp(−c₆ f(t))). En consecuencia

    #E_L(I) = |I| dens_A(E_L)/M + O(N F(t) exp(−c₆ f(t)))            (3)

para el ensayo físico y simultáneamente para 0≤L≤ε f(t).

## 5. Visitantes sin tope

Fijar L=⌊ε f(t)⌋. En [Ventana, §3](VENTANA.md#3-cuánto-cuesta-no-ver-una-visita-larga) el ensayo E_L concede d≤K en la última fecha. La prueba de su cota de recorte usa K≤k al contar dos conjuntos de palabras. Damos los dos conteos para K posiblemente mayor que k.

* El visitante de reloj mínimo d>K viene de m entre N/2 y 2N, y se mantiene ≥n hasta K desde el primer paso. Por la separación anterior su palabra de K letras está sobre la barrera. Aplicar (6) de Bloques altos sin prefijo y sin condición ternaria. Hay O(N F(K)) posibilidades, absorbiendo 2ᴷ exp(−c f(K)) en N.
* Si el sitio elegido permanece ≥N en las L fechas siguientes, su palabra W de longitud L, concatenada con U del origen, respeta una barrera de altura constante −C₇ por el producto relativo en ambos caminos. En efecto el sitio es a lo sumo C N·2^Hₜ. En total hay O(2ᴷ F(K)) palabras concatenadas, por [Ventana, (2)](VENTANA.md#2-una-cota-con-desplazamiento-incluido). **Para contar orígenes se necesita la palabra central UV** de K letras. Dada U, el residuo de y módulo 2ᴸ y el del sitio se corresponden biyectivamente por la transformación afín de pendiente 3^δ y término η. Así V y W están en biyección. El resto c de y módulo tres se conoce por la última entrada impar de U y las mitades siguientes.

Para precisar el segundo punto se cuenta un superconjunto definido por U sobre la barrera, las 16 letras iniciales del padre y UW sobre la barrera −C₇, con el sitio δ fijado. Al anteponer u=⌈(L+2)/(λ−1)⌉ unos, la palabra 1ᵘUV es estrictamente positiva en altura, incluso si V sólo tiene ceros. Las ambigüedades del registro están dentro de U, lejos de ambos extremos. No cambian el peso de U ni las barreras, ya que su altura inicial supera u(λ−1)+4. Tampoco cambian c. Para verlo se puede excluir que las últimas ⌊t/2⌋ letras de U carezcan de impares. Esa excepción es incompatible con la barrera, porque λ/2<1. No cambia V, luego no cambia W. Por tanto la restricción es unión de clases del registro. Aplicar (6) sin condición ternaria con este u da un error O(3ᵘ2^(K+u) F(K+u) exp(−c₈ f(t))), también absorbido en N F(K) para ε,b₀ suficientemente pequeños.

Si, en cambio, el sitio sale bajo N dentro de L pasos, cada m de la primera lista tiene a lo sumo L fechas candidatas, inmediatamente antes de su primera salida posterior al inicio. En E_L cada centro corresponde a un origen, pues el menor de dos sería visitante del mayor en t pasos. Como máximo dos orígenes dan el mismo sitio lateral. Se pierde por tanto O((1+L) N F(K)) en el recorte total, que es O(N F(t) exp(−c₉ f(t))). La pérdida en la densidad correspondiente está controlada por [Ventana, (5)](VENTANA.md#4-ensayo-por-residuos-y-coste-de-una-cifra). Esto pasa (3) al reloj libre en I.

## 6. Suma y primera reunión

Sumar las octavas hasta X desde k≥t−b₀ f(t). Para las anteriores basta la condición de no caída en los primeros k pasos, que cuesta O(2ᵏ F(k)) por Ventana, también con límite relativo. La suma hasta k₀=⌈t−b₀ f(t)⌉ es O(2^k₀ F(k₀)), pues 2ρ>1. Lo mismo basta para la predicción de densidad en esa región. Elegir 0<b<b₀ log₂(2ρ) absorbe esta suma en el error de (1). Las primeras fechas resultan restando las dos supervivencias sucesivas, con b reducido para admitir también t+1. El mismo argumento de octavas sirve en (3) sin abrir el reloj.

La transferencia trata conteos agregados por padre. No presupone ni demuestra que la supervivencia se vacíe a una fecha común. Las [primeras visitas con reloj de impares](DESFASE_IMPAR.md) corresponden a una pregunta distinta.
