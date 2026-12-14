# El último representante de cada grupo

[Plazos y criterio E](MARGEN_VARIABLE.md) · [Comprobación](ultimo_representante.py) · [Recuentos](evidencia_ultimo_representante.txt) · [Pareja en Lean](MargenVariable.lean)

**Resultado para la copa.** En la familia x=786427+8⁶u con v₂(1594319+9⁶u)=a, a≥10R+4B+6, el origen dispone de 18+a+R pasos de T y el visitante de a+B. Sean F la densidad relativa en esos u sin encuentro con un menor y θ(B,R) la probabilidad del criterio binario. Para M=min(B,R) tendiendo a infinito,

    1−θ(B,R) = Θ(1/√M),     F = Θ(1/√M),
    lim inf √M (1−θ(B,R)) ≥ √(π/2),
    lim inf √M F ≥ 0,441874254 √(π/2).

Se permite variar a con B y R. Primero se toma la densidad de cada familia a parámetros fijos. Con 3^(a+B+6) dividiendo u, la fracción sin encuentro vale exactamente 1−θ(B,R). Cada margen B fijo deja además una fracción positiva sin encuentro, por grande que se tome R con a admisible. El resultado cuantifica la resistencia a estos plazos. Cada miembro concreto podría tener otra reunión más tarde.

## Una partición con pares inseparables

Fijar una altura común h≥2. Tomar Q impar uniforme módulo 2ʰ. Para cada t entero elegir un representante positivo zₜ de Q·3^(−t) módulo 2ʰ. En las firmas se permite T(0)=0. Poner

    sₜ = Sₕ(zₜ−1),       cₜ = 2ʰ Tʰ(zₜ−1) − 3^(sₜ) zₜ.

Agrupar los índices t por igualdad de (sₜ−t,cₜ). La traslación de los caminos por 2ʰ deja sₜ y cₜ intactos. Para comparar 0 y d≥1, elegir z₀=3ᵈz_d. Estar en la misma clase equivale al encuentro en h con la diferencia de pesos d del criterio E, sin imponer aún el precio λ. Todos los sₜ están entre 0 y h−1 por la primera entrada par. Cada clase tiene diámetro ≤h−1.

Aquí aparece una V que se preserva en todas las alturas. Si zₜ≡1 módulo cuatro se puede escoger zₜ=12n+9 y zₜ₊₁=4n+3, con n≥0. Entonces

    12n+8 → 6n+4 → 3n+2,
     4n+2 → 2n+1 → 3n+2.

La segunda ruta tiene un impar más. [Lean](MargenVariable.lean) verifica el par de igualdades. Si zₜ≡3 módulo cuatro, es el índice anterior el que empieza la pareja, porque multiplicar por tres intercambia los dos restos impares. Así cada grupo es una unión de pares consecutivos disjuntos. El último par existe porque el grupo es finito.

## Contar los extremos

Sea C la clase de cero. La partición es estacionaria bajo traslaciones de los índices. En efecto, sustituir Q por Q·3^(−j) conserva la ley uniforme y mueve todos los primeros componentes de las firmas en la misma cantidad. Por tanto,

    Pr(0 es el último de C) = E[1/|C|],
    fₕ = Pr(C no contiene d≥2) = 2 E[1/|C|].

Para la primera igualdad, cada índice envía 1/tamaño de su clase a su último índice. La esperanza enviada por cero coincide con la recibida en cero al trasladar cada sumando. Sólo se suman desplazamientos de módulo inferior a h. Para la segunda se envía esa cantidad a **cada** miembro del último par. Esos dos y sólo esos dos carecen de un compañero al menos dos puestos más a la derecha. Con plazo común también basta buscar distancias pares positivas, pues toda pareja posterior contiene una. Con plazos que dependen de d hay que conservar el precio de cada distancia.

## La cota inferior con plazo común

Por la desigualdad de Cauchy y la estacionariedad,

    fₕ ≥ 2/E|C|,      E|C| = 1 + 2 ∑_{d=1}^{h−1} Pr(d∈C).

Para que d pertenezca a C, la diferencia de pesos de las trayectorias debe llegar a d. Después del primer paso par quedan h−1 pasos. Condicionados los bits anteriores, cada paridad siguiente es un bit justo porque el coeficiente sobre el siguiente bit libre es impar para cada camino. La coincidencia o discordancia de las dos paridades se conoce antes de leer ese bit. En las discordancias la diferencia aumenta o disminuye en uno con igual probabilidad. Se puede suministrar una sucesión de signos justos para esos cambios y prolongarla con signos frescos si faltan cambios.

Sea Wⱼ el paseo simple simétrico desde cero y Aₙ su máximo hasta n. Entonces Pr(d∈C)≤Pr(A_{h−1}≥d). Se suman las colas y se obtiene

    E|C| ≤ 1+2 E A_{h−1}.

Por reflexión en la primera llegada a d, Pr(Aₙ≥d)=Pr(Wₙ=d)+2Pr(Wₙ>d). Sumando en d≥1 resulta E Aₙ=E|Wₙ|−Pr(Wₙ>0). Para n≥1, al sumar los términos binomiales positivos se obtiene

    E|Wₙ| = n · binom(n−1,⌊(n−1)/2⌋) / 2^(n−1) ∼ √(2n/π).

La última relación sigue de Stirling. Queda lim inf √h fₕ ≥ √(π/2). La presencia de dos índices en el último par duplica la cota que daría contar sólo el último.

## De una altura común a los dos relojes

Si R≤B, todos los plazos min(R,L_B(d)) valen R. Para R>B tomar h=min(R,B+⌈B^(2/3)⌉). En ambos casos h∼M. Todo acierto a tiempo ≤h persiste al llegar a h. Si h<R, un acierto con plazo posterior requiere d>(h−B)/3 ya que L_B(d)<B+3d. Su probabilidad para cada d está acotada por

    2 exp(−d²/[2(B+3d)]).

En efecto, se usa reflexión y el momento exponencial del paseo con cosh(t)≤exp(t²/2), eligiendo t=d/(B+3d). Para d≤B en esa cola se suman a lo sumo B términos de tamaño ≤2 exp(−B^(1/3)/72). Para d>B se suma 2 exp(−d/8). El coste total es o(1/√M). Por lo tanto 1−θ(B,R)≥fₕ−o(1/√M).

Para la otra dirección basta la distancia dos. Su plazo es min(R,B+3), al menos M. Antes del primer paso el mayor de los dos argumentos es nueve veces el menor más ocho. Tras el paso par forzado, el menor es uniforme en residuos binarios y el mayor es nueve veces ese valor más cuatro. La [cota uniforme de Cigarras](../revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md) con estado (2,4) da probabilidad O(1/√M) de seguir sin encuentro equilibrado al vencer el plazo. Se obtiene el orden afirmado. La [doble cota para F](MARGEN_VARIABLE.md#el-resultado-conjunto) transfiere ambas desigualdades a la familia sin condición ternaria.

Finalmente, para B fijo, θ(B,R) es creciente en sentido amplio y tiene límite θ(B,∞) en el espacio de bits. La cota inferior uniforme anterior impide θ(B,∞)=1 para B suficientemente grande. La monotonía en B lo impide también para cada B menor. Esta conclusión usa medidas de bits y densidades a plazos fijos.

## Comprobaciones y límite

El [control](ultimo_representante.py) compara las clases por firmas con caminos enteros y con el contador de estados de [la ventana de seis](ALCANCE_DOCE.md). Comprueba las traslaciones, el último par, las dos esperanzas y la cota por reflexión hasta h=14. Por ejemplo, en 8192 residuos impares hay 3765 últimos y 7530 sin d≥2. También compara el primer acierto con la inversión física de los sitios posteriores para los 256 residuos impares a R=9 y cinco márgenes, incluidos B=13 sin condición ternaria y B=18 con 3⁵ dividiendo u. El argumento de orden asintótico es escrito.

```sh
python3 -B ultimo_representante.py --altura 14 --fisico 9
```

Para avanzar en la base X conviene distinguir cuántos grupos se forman y cuánto mide el mayor hueco entre sus índices. El recuento medio admite grupos excepcionales. La misión global exige controlar también a cada miembro que queda sin menor.
