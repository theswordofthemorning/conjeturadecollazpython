# Cigarras, Ratón, Leonas y Vicuñas · Las tres ramas hasta el plazo largo

17 de diciembre de 2026 · C249, B240 y A239 · [Peso fijo](SUFIJO_VISITANTE.md) · [Tres grupos](TRES_RAMAS.md) · [Cigarras](../revision20261210/RELOJ_DE_DISCORDANCIAS.md) · [Lean](RelojSesgado.lean)

**Se puede sustituir el plazo conjunto ⌊0,038h⌋ por H en A238, manteniendo la exclusión de visitantes hasta r+1 impares y el orden Θ(2^(E₀h)/√h).** Vale incluso para todas las rutas 0≤d≤⌊h/5000⌋ a la vez, para h=5n suficientemente grande. Es una obstrucción a los certificados por esos encuentros en fechas acotadas. No demuestra separación permanente.

## Población y enunciado

En positivos T divide el par por dos y lleva el impar x a (3x+1)/2. Se continúa tras el 1. Las fechas enteras se cuentan desde cero y pueden diferir en cada encuentro. Una reunión hasta un plazo exige que ambas fechas estén dentro de él. Escribimos wᵢ para el número de entradas impares en los primeros i pasos. Para h=5n, n entero positivo, tomamos

    s=⌈2h/125⌉,    H=⌊122(h+5)/125⌋+1,    r=⌊3(h+5)/200⌋+1,
    16·2ʰ≤24t+19<32·2ʰ,    3^(r+4)∣t,
    z=9t+8=2ˢv,    v impar,    X=3ˢv−1,    2³⁰∣X+2.

Sea uᵢ=9i+7, yᵢ=81i+64. Para 0≤d≤s−7 poner a=s−d−1, m=3ᵈz/2^(d+7), K_d=64m−1 y L_d=384m−2. Contamos los t de esa población que cumplen simultáneamente las siguientes condiciones.

1. No se reúnen uₜ e yₜ hasta H ni u_{K_d} e y_{K_d} hasta H−d−1 para **todo** d admisible.
2. Para **todas juntas** las rutas 0≤d≤⌊h/5000⌋, las tres uniones de sitios de la tabla son disjuntas dos a dos, incluyendo desde el origen hasta H en cada trayectoria. Dentro de cada grupo se permiten igualdades.
3. Para i∈[R de A231](CRUCE_SIETE.md#a231--eliminar-también-el-relevo), i<K₀ y A igual a uᵢ o yᵢ, no hay Tʲ(A)=Tᵏ(u_{K₀}) con k≤H−1 y wⱼ(A)≤bₕ. La fecha j es libre. R excluye exactamente la unión de las clases 0 módulo 36, 56 módulo 128 y 3842 módulo 8192 entre los índices no negativos.

| Grupo | Orígenes | Fechas de alineación | Sitio a esa fecha |
|---|---|---|---|
| X | uₜ y todos los u_K | s y a | X=3ˢv−1 |
| Y | yₜ y todos los u_L | s y a+1 | Y=3^(s−1)v−1 |
| Z | todos los y_K y los y_L | a y a+1 | Zₐ=3^(s+3−eₐ)v−gₐ |

En la [alineación](TRES_RAMAS.md#variables-y-fechas), gₐ=|Tᵃ(−17)| y eₐ cuenta las entradas pares de ese tramo, extendiendo la fórmula a los enteros. Se tiene eₐ≥4⌊a/11⌋. Poner

    L=log₂3,    p₀=(0,976/L−0,016)/0,960,
    H₂(p)=−p log₂p−(1−p)log₂(1−p),
    E₀=0,024−0,015L+0,960 H₂(p₀) ≈ 0,9166387102.

El orden indicado es uniforme para todo presupuesto entero 0≤bₕ≤r+1, sin hipótesis de convergencia. La mejora consiste en controlar Y frente a Zₐ restando los dos relojes que comparten X. Para ello hace falta medir el tiempo que cada par pasa sin cambiar de nivel.

## C249 · Propagar la esperanza del signo por residuos y acotar los levantamientos

Una pareja a la misma fecha relativa satisface x=3ᴶy+c con J>0, c entero, cuando las pendientes en v tienen razón 3ᴶ. La relación sigue por cancelación y evaluación en un representante entero. Para este cálculo elegimos los bits sucesivos de paridad de x independientes, con probabilidad p de impar. Se supone |p−p★|≤10⁻⁵, p★=31239/50000. El segundo bit lo determina el primero. Con u y v′ los bits respectivos,

    v′=(u−c) mod 2,   J′=J+u−v′,   c′=(3ᵘc+u−3^J′·v′)/2.

La discordancia equivale a c impar y se conoce antes de leer u. Sea f=+1 en discordancia y −1 en concordancia, y Pₚ el operador de esperanza de la transición. Para poder mirar 27 pasos hacia delante incluso cerca de cero, extendemos la fórmula a J entero y c racional de denominador impar, usando el inverso del denominador módulo cada potencia de dos. El numerador de c′ es par en este sentido. La interpretación como desnivel positivo sólo se utiliza hasta la primera llegada a cero.

**Tabla con signo.** Fₙ=P★^(n−1)f depende de c módulo 2ⁿ y de J módulo kₙ, con k₁=1, k₂=2, kₙ=2^(n−2) para n≥3. En efecto 3^kₙ≡1 módulo 2ⁿ por cuadrados desde 3²≡1 módulo 8, y la división exacta sólo pierde un bit. Además

    Fₙ(J,c+2^(n−1)) = −Fₙ(J,c).

Para n=1 es la definición. Para n≥2 el cambio no altera v′ y desplaza ambas columnas hijas en un múltiplo impar de 2^(n−2). Se aplica la identidad anterior en cada hijo.

Se calcula hasta n=15 en escala S=10⁷, empezando en ±S. En cada paso se trunca hacia cero la media con pesos 31239 y 18761 dividida por 50000. Por convexidad, en la ronda n el error acumulado en unidades enteras es ≤n−1. Tomamos valor absoluto y sumamos 14, conservando c módulo 2¹⁴, J módulo 8192.

**Trece pasos de cotas.** Dada una columna c módulo 2¹⁴ hay dos posibilidades módulo 2¹⁵. Para cada posibilidad se toma la media de las dos cotas hijas, y se redondea hacia arriba el máximo de las dos medias. La segunda posibilidad cambia el bit 2¹³ en ambas columnas hijas a la vez. Esto basta por la desigualdad triangular, incluso si los máximos sucesivos usaran levantamientos incompatibles. Así, al maximizar por fila, la [tabla W](cotas_reloj_sesgado.txt) de 8192 enteros cumple

    |P★²⁷ f(J,c)| ≤ W[J mod 8192]/S.

Acoplando 27 bits con uniformes comunes, la probabilidad de alguna diferencia es ≤27|p−p★|. Como |f|=1 obtenemos

    |Pₚ²⁷ f(J,c)| ≤ 0,01954 + g(J),
    g(j)=max(0,W[j mod 8192]−190000)/S.

**Coste de un nivel positivo.** Escribir e(j)=ν₂(3ʲ−1). Para j impar vale 1 por reducción módulo 4. Si j=2u con u impar vale 3 por la suma geométrica en base 9. Cada nuevo cuadrado añade uno porque la potencia anterior es 1 módulo 8. Luego e(j)=2+ν₂(j) para j par. Definir w(j)=g(j)(e(j)+3), distinto del peso wᵢ de una trayectoria. El cálculo entero da

    ρ = 468860077 / (8192·10⁷) < 0,006,
    ∑_{j=1}^N (w(j)−ρ) = O(log(N+2)).

Para comprobarlo multiplicamos el exceso entero por 4 en filas impares, por 5+ν₂(j) en las pares no nulas y por 19 en la fila cero. Allí j=8192t con t≥1 y ν₂(j)=13+ν₂(t). El promedio de ν₂(t) es 1 con error acumulado O(log(N+2)), pues sumar ⌊m/2ⁱ⌋ para i≥1 da m menos el número de unos binarios de m. El resto de la suma es periódico.

## B240 · Cobrar las estancias al cambiar de nivel

Para J₀ positivo O(h) y cualquier c inicial, denotar por Dᵢ el número de discordancias en los primeros i pasos. Para todo horizonte ≤Ch con C fijo, simultáneamente en los prefijos hasta la primera llegada a cero inclusive, salvo probabilidad o(h⁻³),

    |2Dᵢ−i| ≤ 0,023i + o(h),      Jᵢ=J₀+(2p−1)Dᵢ+o(h).

Los errores son uniformes en el estado inicial y en el intervalo de p de C249. Usamos varias veces el siguiente argumento. Para diferencias de martingala acotadas en valor absoluto por b, la media condicional de su exponencial con parámetro λ es ≤cosh(λb)≤exp(λ²b²/2) por convexidad y desarrollo en serie. Iterando y optimizando λ, la probabilidad de desviación ≥t en valor absoluto tras n términos es ≤2exp(−t²/(2nb²)). Con b=O(log h), n=O(h), t=h^(4/5) se pueden sumar incluso polinómicamente muchos fallos. Para una parada basta anular las diferencias posteriores.

**Pronóstico.** Sea ℱₖ la información antes del bit k, con el primero numerado 0. Para el proceso extendido, la media de f en k+27 dada ℱₖ es Pₚ²⁷f en el estado k. Restarla produce diferencias de martingala separando k en 27 progresiones de paso 27. Sumamos las cotas sobre todos los prefijos deterministas y luego restringimos a los que preceden o terminan en la parada. Los extremos del desplazamiento cuestan a lo sumo 54. C249 da

    |2Dᵢ−i| ≤ 0,01954 i + ∑_{k<i}g(Jₖ) + o(h).

La fórmula de Jᵢ se obtiene centrando el signo del movimiento por 2p−1 cada vez que se sabe que habrá discordancia. La decisión de moverse es anterior al bit.

**Duración.** Una estancia en j empieza al llegar al nivel o en el instante inicial y cuenta hasta el paso de salida incluido. Sea Tⱼ su duración en esa visita concreta. Condicionalmente al prefijo de entrada,

    Pr(Tⱼ>l) ≤ p^max(0,l−e(j)),       E Tⱼ ≤ e(j)+1/(1−p) < e(j)+3.

En efecto l concordancias implican x≡y módulo 2ˡ por la biyección entre residuos y palabras de paridad. Junto con la relación afín esto exige (3ʲ−1)x≡−c módulo 2ˡ y fija, si es posible, x módulo 2^max(0,l−e(j)). Cada bit prescrito cuesta a lo sumo p. El razonamiento sólo requiere representantes para palabras finitas, pues para cada prolongación se puede elegir x en su clase y resolver para y módulo 2ˡ al ser 3ʲ impar. Se pueden prolongar los bits para terminar la última estancia.

En las primeras ⌈Ch⌉+1 visitas anteriores a la parada, j≤J₀+⌈Ch⌉+1 y e(j)≤log₂h+O(1). Por la cola anterior, truncar cada duración a ⌈100 log₂h⌉ cambia alguna de ellas con probabilidad o(h⁻³). Se centra el producto de la duración truncada por g(j) respecto al prefijo de entrada. La cota de martingala sobre las visitas completas y el coste O(log h) de una posible estancia incompleta dan, con jₘ el nivel antes del movimiento m, empezando en m=0,

    ∑_{k<i}g(Jₖ) ≤ ∑_{m<Dᵢ} w(jₘ)+o(h).

**Niveles visitados.** En la cadena de movimientos la probabilidad condicional de subir en cada visita es p. En efecto la salida ocurre casi seguramente y, para cada fecha posible de salida, su decisión ya se conoce antes del bit que da el signo. Esto no requiere independencia entre la duración y los estados futuros.

Poner G(0)=G(1)=0, dⱼ=G(j)−G(j−1), y definir sucesivamente

    p d_{j+1} − (1−p)dⱼ = w(j)−ρ,     j≥1.

Hasta j=O(h) se tiene dⱼ=O(log h) por la contracción (1−p)/p<1 uniforme. Al sumar hasta N, el lado izquierdo vale (2p−1)G(N)+p d_{N+1}, así que G(N)=O(log h) por la discrepancia de C249. El incremento de G en un movimiento tiene media condicional w(j)−ρ y magnitud O(log h). Centrar, parar en cero y sumar sobre todos los prefijos de movimientos da por telescopía

    ∑_{m<Dᵢ} w(jₘ) = ρ Dᵢ + o(h).

Finalmente |2Dᵢ−i|≤0,01954i+0,006Dᵢ+o(h). Sustituir 2Dᵢ≤i+|2Dᵢ−i| en la derecha da el coeficiente 1127/49850<0,023.

## A239 · Restar los dos relojes y prolongar todos los bits finales

En la fecha relativa i desde la alineación, los desniveles de exponentes de tres de las pendientes son

    J_XY=1+wᵢ(X)−wᵢ(Y),   J_XZ=eₐ−3+wᵢ(X)−wᵢ(Zₐ),
    J_YZ=J_XZ−J_XY=eₐ−4+wᵢ(Y)−wᵢ(Zₐ).

**Capa.** Fijar los treinta pasos desde X y luego usar M=H−s−30=0,960h+O(1) bits independientes de X con parámetro p₀. La traslación por un bit alterna la siguiente paridad de cada sitio alineado, lo que identifica las palabras de X con las clases de t módulo 2ᴴ bajo el prefijo. Para p₀ se cumple la hipótesis de C249 por 2^79247<3^50000<2^79249. Condicionar al peso libre

    mₕ=⌈H/L⌉−s−29+C=p₀M+O(1),

con C entero fijo suficientemente grande. Por [A238](SUFIJO_VISITANTE.md#a238--el-mismo-orden-en-los-dos-extremos-del-presupuesto) queda una fracción positiva de esta capa donde se excluyen los visitantes con bₕ=r+1 y los niveles X frente a Y y X frente a todos los Zₐ evitan el cero durante los M pasos libres. Sólo se usa esa parte de A238, anterior al descarte de representantes. El [prefijo de C242](SALIDA_CRUCE.md#c242--controlar-en-conjunto-la-salida-de-17) ya trata los posibles empates iniciales de las rutas de a pequeño y da salida positiva en todos los casos.

**Un mismo bit para las dos comparaciones.** Antes de condicionar, aplicar B240 a cada comparación por separado. El coste conjunto para O(h) comparaciones sigue siendo o(1) tras el factor O(√h) de condicionar al peso. En las palabras conservadas no hubo parada. Desde el final del prefijo de treinta pasos, para 0≤i≤M las dos cuentas de discordancias difieren en ≤0,023i+o(h). Restando los incrementos de J para las dos comparaciones con X, se obtiene

    J_YZ(30+i) ≥ 4⌊(s−d−1)/11⌋−4−30 − (2p₀−1)·0,023i − o(h).

Aquí el primer término usa la vuelta de −17 y la posible pérdida de un nivel por paso en el prefijo. En esos treinta pasos Y frente a Zₐ tiene margen lineal para todas las rutas retenidas, y X frente a Y no llega a cero por [C246](TRES_RAMAS.md#c246--una-cuenta-común-para-todos-los-cruces). Cada uno de los dos desniveles con X gana al menos (2p₀−1)·0,4885M−o(h) en el tramo libre.

**Hasta el plazo común.** Con d₀=⌊h/5000⌋ usar B=H+d₀+1 bits de t. Prolongar arbitrariamente después de H, perdiendo a lo sumo d₀+1 niveles. Los dos desniveles con X tienen de sobra por p₀>0,624. Para Y frente a Zₐ, con 2p₀−1<1/4, el margen inferior por h, salvo o(1), es

    (4/11)(0,016−0,0002)−(1/4)·0,023·0,960−0,0002 = 7/275000 > 0.

Llegamos así a la fecha relativa B−s. Los términos de t, K_d y L_d están determinados en paridad hasta B, B−d−1 y B−d respectivamente, por [C246](TRES_RAMAS.md#c246--una-cuenta-común-para-todos-los-cruces). Cada uno de esos plazos es ≥H para d≤d₀. Para d>d₀ sólo se exige el par directo de K_d hasta H−d−1, cubierto ya por los M bits.

**Encuentros con relojes libres.** Fijada una palabra prolongada, a fecha i desde un origen de alineación α la pendiente en v es 2^(α−i) por una potencia de tres. El empate de pendientes requiere igual fecha relativa. Si ésta es negativa, una igualdad física se prolongaría hasta la alineación, donde las pendientes entre grupos son distintas. Desde la alineación el desnivel positivo impide el empate. Así cada igualdad posible entre grupos elimina a lo sumo un representante por [B237](TRES_RAMAS.md#b237--de-las-pendientes-a-los-tres-grupos-de-sitios). Para las consultas directas restantes se usa [B233](SALIDA_CRUCE.md#b233--de-los-empates-de-pendiente-a-los-encuentros-físicos), incluido el tramo anterior a la alineación. Entre O(h) orígenes con O(h) fechas cada uno se retiran O(h⁴) representantes como máximo por clase.

Por el teorema chino del resto, cada palabra prolongada aporta

    (2/3)·2^(h−B)·3^(−r−4) + O(1)

representantes antes del descarte. El coeficiente exponencial 1−0,976−0,0002−0,015L es positivo. El coste polinómico queda absorbido y las 2^(B−H) prolongaciones por palabra compensan el módulo adicional. Quedan Θ(2^(E₀h)/√h) por Stirling, con la cota superior de A238 que sólo necesita el presupuesto cero. Las inclusiones entre presupuestos dan la uniformidad.

## Evidencia y alcance

El [primer cálculo](reloj_sesgado.cpp) usa exponentes y la antiperiodicidad. El [segundo](contraste_reloj_sesgado.cpp) recorre los multiplicadores 3ᴶ módulo 2ⁿ, representados para n≥3 por los residuos 1 o 3 módulo 8. Son exactamente ésos por la fórmula de e(j). Divide por tres añadiendo múltiplos del módulo y conserva ambos signos antes de plegar. Los índices lineales son menores que 2²⁸, las celdas caben en 32 bits con signo y las sumas ponderadas son menores en magnitud que 10⁵·(10⁷+100), dentro de 64 bits. Los dos cálculos reproducen las 8192 filas byte por byte. Una [tercera implementación](control_reloj_sesgado.py) usa parejas de enteros para veinte tablas pequeñas.

```sh
OMP_NUM_THREADS=4 python3 -B control_reloj_sesgado.py --bits 4 5 6 7 8 --extras 0 1 3 13 --completa
```

[Salida y huella](evidencia_reloj_sesgado.txt) · [Axiomas](evidencia_lean_reloj_sesgado.txt). Lean comprueba la identidad de transición, el desplazamiento de las columnas, el período usado, comparaciones enteras y márgenes bajo las cotas indicadas. La tabla es un cálculo finito externo. El paso probabilístico, el condicionamiento y el conteo son pruebas escritas. La [prolongación posterior](PLAZO_SESGADO.md) permite ampliar también el plazo del blanco de los visitantes.
