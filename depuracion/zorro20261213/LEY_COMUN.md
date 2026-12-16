# Ratón, Leonas y Cigarras · Una ley para todos los saltos del mismo origen

15 de diciembre de 2026 · [Barrera anterior](SALTOS_SIMULTANEOS.md) · [Un solo salto](PLAZO_QUINTO.md) · [Lean](LeyComun.lean) · [Control](control_ley_comun.py) · [Evidencia](evidencia_ley_comun.txt)

**El plazo de un 7,9 % adicional deja al menos c·2^(0,918h) orígenes sin reunión con ningún sitio posterior de su rama**, con c>0 para todo h suficientemente grande. La cota anterior en este mismo plazo tenía exponente 0,841. Por tanto la obstrucción persiste al admitir un exponente de excepciones de 0,907 y hasta 0,91.

Usamos T(n)=n/2 para pares y (3n+1)/2 para impares, en positivos, continuando tras 1. Tomar R(x)=9x+2, x=9k+r, r fijo en {2,8}, 2ʰ≤k<2^(h+1) y H=h+⌊79h/1000⌋. Se cuenta un origen una vez si para **todos** los d≥1 e i,j de 0 a H se cumple Tⁱ(x)≠Tʲ(Rᵈ(x)). Es una obstrucción de plazo. La reunión posterior sigue abierta.

## 1. Una sola elección para el origen

Las paridades de las h entradas de x recorren cada palabra binaria una vez. Poner sobre ellas la ley auxiliar de bits independientes con probabilidad 1/3 de impar. Al final contaremos palabras sin pesos. Para estudiar un tiempo de parada se pueden prolongar los bits auxiliares de x. Sólo los h primeros describen necesariamente la órbita física.

Para cada d sea y=Rᵈ(x), sea wₜ el peso hasta t sin incluir la entrada t y escribir

    Iₜ = 2d + wₜ(y) − wₜ(x).

Hasta alcanzar cero, Tᵗ(y)=3^Iₜ Tᵗ(x)+a con a entero. El aditivo inicial es (9ᵈ−1)/4. Las paridades de y se determinan a partir de los mismos bits de x. Si a es impar hay discordancia y el nivel i=Iₜ sube con probabilidad 2/3 o baja con 1/3. Los dos aditivos posibles son

    u=(3a+1)/2 al subir,     v=(a−3^(i−1))/2 al bajar.

Si a es par, las paridades coinciden, el nivel no cambia y el aditivo pasa a a/2 o a (3a+1−3ⁱ)/2 según x entre par o impar. La palabra de x se elige **una vez para todos los d**. Para cada d por separado los signos en las discordancias son elecciones frescas, pues se sabe si habrá discordancia antes de leer el bit.

En el reloj de las discordancias, desde nivel s la probabilidad de llegar a un nivel inferior t es a lo sumo 2^(t−s). Se obtiene parando 2 elevado al opuesto del nivel, de media condicional constante, al llegar a t o al agotar un número finito de signos y pasando al límite. En particular la suma de probabilidades de tocar cero desde todos los 2d es a lo sumo Σ 4^(−d)=1/3.

## 2. Cobrar la espera antes de conocer el signo

Sea W el número de pasos desde que se entra a nivel i hasta la siguiente discordancia inclusive. Para e=ν₂(3ⁱ−1) se tiene

    E(W | estado de entrada) ≤ L(i)=3+e,
    L(i)=4 en impares,      L(i)=5+ν₂(i) en pares positivos.

En efecto, si ν₂(a)<e, la valoración baja de uno en uno y W=1+ν₂(a). En el resto de los casos, incluido a=0, una de las dos paridades deja valoración e−1. Su probabilidad es al menos 1/3. El tiempo hasta esa salida está dominado por una geométrica de media tres, a la que se suman e pasos. La fórmula de e se obtiene por diferencias de cuadrados. Esta prueba da también una cota de orden (1+log M)⁴ para el cuarto momento condicional de W cuando 1≤i≤M.

Fijar M=⌊159h/2000⌋ y detenerse en 0 o M. En esos extremos la espera nueva se define como cero. Se mantiene L(M) y se pone L(0)=10. Justo antes de la discordancia en i, llamar J al nivel siguiente y W' a la espera nueva. El ahorro b(i) satisface

    E(W'−L(J) | pasado antes del signo) ≤ −b(i),
    b(i)=1 en pares,
    b(i)=1+min(ν₂(i−1),5)/3 en impares,   ν₂(0)=∞.

Para i par, u y v tienen paridades opuestas. Una espera cuesta a lo sumo uno en lugar de cuatro y la probabilidad de tomarla es al menos 1/3. Para i impar, u−3v=(1+3ⁱ)/2≡2 módulo 4. Uno de los dos aditivos no es múltiplo de cuatro. En el nivel par siguiente su espera es a lo sumo dos. Si ocurre al bajar ahorra en media al menos (3+min(ν₂(i−1),5))/3. Si ocurre al subir ahorra al menos 2·(6−2)/3, suficiente incluso en el extremo. [LeyComun.lean](LeyComun.lean) comprueba ambas comparaciones usando los restos de [PlazoQuinto](PlazoQuinto.lean).

## 3. Concentrar el tiempo hasta M

Poner F(i)=L(i)−b(i) para i positivo, g₀=0, gᵢ=(3F(i)+gᵢ₋₁)/2 y V(j)=Σ_{1≤i≤j} gᵢ. Antes de cada signo, el incremento esperado de V es (2gᵢ₊₁−gᵢ)/3 al estar en i. Para que sea exactamente F(i) se usa el potencial desplazado

    P(j)=Σ_{0≤i<j} gᵢ,     E(P(J)−P(i) | pasado)=F(i).

Se cumple 0≤P(j)≤V(j)≤3Σ_{i≤j}F(i). En la suma de L hasta M, los términos 4 y 5 aportan a lo sumo 9M/2 y la suma de ν₂ en los pares es a lo sumo M. En la suma de b, además de M aparecen un tercio de las cuentas de i≡1 módulo 2ˡ para l de 1 a 5, todas en impares. Suman al menos 31M/32 antes de dividir por tres. Por tanto

    P(M) ≤ (401/32)M < 0,997h.

Para 0<2d<M, considerar hasta h discordancias, poniendo incrementos cero tras la parada. Para una transición i→J usar

    Z=W'−L(J)+L(i)−(P(J)−P(i)).

Su media condicional es no positiva. Se revela primero el signo y después los pasos comunes hasta quedar justo antes del siguiente signo. Así W' ya está determinada al llegar a la siguiente decisión. Los incrementos de P son O(log M) por la recurrencia de g. Los momentos condicionales de orden k≤4 de los valores absolutos de Z y de Z centrado por su media condicional son O((1+log M)ᵏ), uniformes en d.

La suma S de h incrementos centrados tiene cuarto momento O(h²(1+log M)⁴). En efecto la segunda potencia tiene media O(h(1+log M)²) por cancelación cruzada. Al expandir (Sᵣ+Δ)⁴ para la suma parcial de r términos se anula el término lineal en Δ. Los términos restantes añadidos tienen medias en valor absoluto acotadas por O((r+√r+1)(1+log M)⁴) usando los momentos condicionales y Cauchy. Se suma en r.

Al sumar Z, los dos términos de L y los de P se cancelan en el interior. Si aún no se ha salido en h pasos físicos, la espera inicial W₀ más la suma de las h esperas nuevas alcanza al menos h. Esto también vale si el reloj de signos se detuvo en menos de h discordancias pero la última tardó más de lo disponible. Por tanto en ese suceso

    h ≤ W₀ + S + O(1+log M) + P(M).

Por el cuarto momento de W₀ y S, la probabilidad es O((1+log h)⁴/h²). Se puede sumar esta cota para todas las distancias d≤H y queda o(1).

## 4. Volver a las palabras y a los dos relojes

Basta d≤H porque y≥9ᵈx y cada paso multiplica por un factor entre 1/2 y 2. Descartar los casos que tocan cero antes de M y los que agotan el tiempo. Desde M, o desde el inicio si 2d≥M, el riesgo de volver hasta ⌊79h/1000⌋ es a lo sumo 2^(⌊79h/1000⌋−M). Sumado sobre d≤H tiende a cero. Así, con probabilidad al menos 2/3−o(1), para **todo** d≤H queda Iₕ>⌊79h/1000⌋. El desfase pierde a lo sumo una unidad por paso. Una reunión equilibrada anterior se habría conservado. Se excluyen todas hasta H.

Salvo o(1) de la masa, wₕ(x)≥1999h/6000 por la varianza binomial. Cada palabra así pesa 2^(h−wₕ(x))/3ʰ<2^(−0,918h), usando 3^10000>2^15849. Quedan al menos c₀·2^(0,918h) palabras distintas.

Bajo el recuento uniforme cada sitio por separado recorre todas las palabras de longitud h porque su pendiente en k es impar. Descartar pesos en h menores que h/4 en cualquiera de los H+1 sitios cuesta a lo sumo (H+1)·2^(5h/6), despreciable. El [argumento de pesos altos](PLAZO_QUINTO.md#4-permitir-que-los-relojes-sean-distintos), con el mismo [ajuste para cualquier d](SALTOS_SIMULTANEOS.md#incluso-con-tiempo-adicional), obliga a que cualquier encuentro físico admita relojes iguales y desfase cero. Esto contradice la separación ya demostrada. El último paso usa la estimación externa de formas lineales allí citada.

## 5. Alcance y comprobación

El control enumera ambas clases en los bloques indicados. Cada palabra pesa exactamente 2^(h−w) unidades sobre 3ʰ. Se reconstruyen los niveles por los aditivos y por las órbitas, además de intersectar las trayectorias con relojes libres. Las columnas de masa son sumas ponderadas, no porcentajes de la población original. En h=15, para cada clase, 10 893 968 unidades de 14 348 907 mantienen el margen hasta h y ninguna de ellas presenta reunión hasta 16. El control del potencial usa fracciones exactas hasta 4096 niveles. Lean verifica ahorros, identidad local del potencial, márgenes y persistencia de pesos. La concentración, el recuento asintótico y la separación física son pruebas escritas.

    lean LeyComun.lean
    python3 -B control_ley_comun.py --niveles 4096 --alturas 1 2 6 11 12 13 14 15

Para la [clase estable](TRES_DESDE_ONCE.md) queda averiguar si un certificado distinto, con tiempo adicional o por pasos indirectos, puede alcanzar la cota suficiente. La cuenta de este texto no excluye esas vías.
