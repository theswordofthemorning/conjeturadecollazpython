# Ratón, Leonas y Cigarras · Qué ocurre después de agotar los bits libres

16 de diciembre de 2026 · [Ley común](LEY_COMUN.md) · [Criterio de cierre](UMBRAL_CONOS.md) · [Evidencia](evidencia_continuacion_real.txt)

**Incluso con un cuarto de tiempo adicional quedan Ω(2^(0,918h)) orígenes sin reunión con ningún sitio posterior de su rama.** Esto resuelve en sentido negativo la pregunta sobre 6h/5 para el método de esperar una reunión directa. El mismo conjunto puede escogerse de modo que el origen y sus primeros ⌊h/100⌋ visitantes ya hayan bajado por debajo de 2^(0,99h) en el paso h.

Usar T(n)=n/2 si n es par y (3n+1)/2 si es impar, en positivos y sin parar en 1. Fijar r en {2,8}. Para cada h entero positivo recorrer 2ʰ≤k<2^(h+1), con x=9k+r. Escribir R(x)=9x+2, y=Rᵈ(x), wₜ(z) para los impares de las t entradas de z antes de Tᵗ(z), H=h+⌊h/4⌋. Contamos un origen una vez si para **todo** d≥1 y todos los enteros 0≤i,j≤H se cumple Tⁱ(x)≠Tʲ(y). La constante implícita es positiva para todo h suficientemente grande. No conocemos un umbral efectivo de la prueba completa.

La demostración tiene dos partes. Se acumula un margen de 0,156h en h pasos. Después basta controlar cuántos impares lee **x solo** en el cuarto final. No se impone un mínimo a los impares futuros de y.

## 1. Un margen simultáneo hasta h

Las h paridades de x recorren todas las palabras una vez. En efecto, al fijar las primeras t, cambiar k en 2ᵗ invierte la siguiente por la pendiente impar 9·3^wₜ. Poner la ley auxiliar independiente de probabilidad 1/3 de impar sobre esas h entradas. Cada palabra de peso w tiene masa 2^(h−w)/3ʰ. La continuación desde Tʰ(x) es la del único entero elegido en la franja.

Para cada d por separado escribir Iₜ=2d+wₜ(y)−wₜ(x). Hasta llegar a cero, Tᵗ(y)=3^Iₜ Tᵗ(x)+a con a entero. Se empieza en i=2d, a=(9ᵈ−1)/4. Con el estado (i,a) conocido antes de leer el bit de x, la tabla da el siguiente nivel J y su aditivo A.

| Estado | x entra par, probabilidad 2/3 | x entra impar, probabilidad 1/3 |
|---|---|---|
| a par | (i,a/2) | (i,(3a+1−3ⁱ)/2) |
| a impar | (i+1,(3a+1)/2) | (i−1,(a−3^(i−1))/2) |

Por la [ley común](LEY_COMUN.md#1-una-sola-elección-para-el-origen), el riesgo de tocar un nivel inferior j desde i es a lo sumo 2^(j−i), también tras una parada dentro de h. En efecto, 2^(−I) tiene esperanza condicional constante hasta el contacto. En particular, la suma de los riesgos de tocar cero desde todos los 2d es ≤1/3.

### Las desigualdades locales

Construiremos U(i,a) y Fᵢ con U(0,a)=0, ambos de tamaño O(1+log(i+1)), tales que para i≥1

    1 + E[U(J,A) | i,a] − U(i,a) ≤ 1/10000       si a es par,
    1 + E[U(J,A) | i,a] − U(i,a) ≤ Fᵢ             si a es impar,
    Σ_{i=1}^m Fᵢ = f m + O(1+log(m+1)),           0 < f < 2,13.

Tomar N=512, B=2048, D=10⁸. La [primera tabla](tablas_quinto.cpp) tiene N filas y B columnas. Fuera de i múltiplo de N, U se lee en la fila i módulo N y columna a módulo B, dividiendo por D. En los destinos, tras dividir un numerador par por dos, se toma el mayor de los dos valores con el mismo resto módulo B/2. Esto cubre también los aditivos negativos. Basta 3ᴺ≡1 módulo B.

Para i múltiplo positivo de N usar la fila auxiliar 0 sólo como techo. El valor real es cero en impares. En pares, con e=ν₂(3ⁱ−1)=11+ν₂(i/N), usar U=ν₂(a) si ν₂(a)<e y U=e+2 en el resto, incluido a=0. La fórmula de e sale por diferencias de cuadrados. En el primer caso la valoración baja en uno con ambas decisiones. En el segundo, una decisión deja valoración e−1 y la otra al menos e. La primera tiene probabilidad ≥1/3. Luego 1+E U siguiente ≤U. La fila 0 tiene techo 14 en pares y 0 en impares. Hay que añadir como máximo b(i)=ν₂(i/N) al entrar en esa fila. Poner b=0 en el resto, incluido i=0.

El [control independiente](comprobar_quinto.py) recorre i de 1 a N, todos los aditivos y los dos levantamientos de cada destino. Calcula el máximo de la expresión local en cada fila impar de aditivos, que llamamos cᵢ en unidades de 3D, con periodo N. La fila de origen múltiplo de N usa U=0 en impares. El error máximo en los aditivos pares no excepcionales es 341/(3D). Sirve

    Fᵢ = cᵢ/(3D) + (2b(i+1)+b(i−1))/3,
    f = (326511524293/(3D) + 1)/512 < 2,13.

En efecto, la suma de los cᵢ en un periodo es 326511524293. La suma de b hasta m es m/N+O(1+log(m+1)) al sumar ⌊m/(N·2ʲ)⌋ para j≥1. Desplazar un extremo en uno cuesta O(1+log(m+1)). Algunos cᵢ son negativos y no se requiere monotonía.

### Tiempo de llegada

Poner g₀=0, 2gᵢ−gᵢ₋₁=3Fᵢ, P(j)=Σ_{0≤i<j}gᵢ. Por la recurrencia gᵢ=O(1+log(i+1)) y, sumándola, P(j)=3fj+O(1+log(j+1)). En una discordancia el aumento medio de P es Fᵢ. En un paso común es cero. Así **P(i)−U(i,a) aumenta en media condicional al menos 9999/10000 por paso físico** hasta la parada.

Sea M=⌊1563h/10000⌋. Desde 0<2d<M detener en 0 o M, congelando después. Los incrementos centrados son O(1+log h). Si tras h pasos no se alcanzó ningún borde, el aumento total es a lo sumo

    3·2,13·M + O(1+log h) ≤ 0,998757h + O(1+log h).

Para ello la suma de incrementos centrados debió ser negativa de orden al menos lineal. Su cuarto momento es O(h²(1+log h)⁴), por la [expansión de cuarto momento](LEY_COMUN.md#3-concentrar-el-tiempo-hasta-m) aplicada aquí a pasos físicos con incrementos acotados. Así el riesgo es O((1+log h)⁴/h²), sumable sobre d≤H con total o(1).

Desde M, o desde el inicio si 2d≥M, volver a ⌊0,156h⌋ cuesta a lo sumo 2^(⌊0,156h⌋−M) para h grande. Sumando sobre d≤H y descontando los contactos con cero queda masa al menos 2/3−o(1) con

    Iₜ>0 para 0≤t≤h,    Iₕ>0,156h       simultáneamente para 1≤d≤H.

## 2. La continuación real del origen

Por la varianza binomial podemos restringir w=wₕ(x) a [1999h/6000,334h/1000] perdiendo o(1) de masa. Pondremos l=⌊h/4⌋. Vamos a excluir wₗ(Tʰ(x))>0,156h sin elegir ningún bit nuevo.

Para un destino z sumar sobre todos los enteros n>0 coprimos con 3 tales que Tʰ(n)=z el peso

    (71/100)^(h−wₕ(n)) (87/100)^wₕ(n).

Llamar Bₕ(z) a la suma. La segunda tabla proporciona V de periodo 3¹², nula en múltiplos de tres y de mínimo m>0 en las unidades. Para todo z positivo verifica

    4·[71 V(2z) + 87 · 1_{z≡2 mod 3} V((2z−1)/3)] ≤ 401 V(z).

El segundo término sólo se evalúa si existe la antepasada impar. El control comprueba los 1 062 882 destinos coprimos módulo 3¹³, incluidos los que tienen antepasada impar múltiplo de tres. El margen mínimo es 4105784. Las dos antepasadas son todas las posibles y 3∤n implica 3∤T(n). Por inducción Bₕ(z)≤(401/400)ʰ V(z)/m.

En el peso fijo w, para volver a la ley del apartado 1 multiplicar cada sumando por

    3^(−w) · (200/213)^(h−w) · (100/87)^w.

El factor tras 3^(−w) crece con w. Incluyendo (401/400)ʰ, su valor para w≤0,334h es menor que 2^(21h/2000), por la desigualdad entera en [ContinuacionReal.cambio](ContinuacionReal.lean). Así, para cada destino y peso, la masa de orígenes del bloque es O(3^(−w)·2^(21h/2000)). La elección 71,87 sólo sirve para esta cota inversa.

Por la composición afín de T, z=Tʰ(x)≤3ʷ(x/2ʰ+1)≤19·3ʷ. Para ver la primera desigualdad, dividir por 3ʷ y sumar los aportes de los unos, acotados por la suma geométrica Σ_{t<h}2^(t−h)<1. En la segunda usar x<18·2ʰ. También 3ʷ≥2ˡ. Se cubre el intervalo de destinos con O(3ʷ/2ˡ) bloques de 2ˡ enteros consecutivos. En cada uno las l paridades recorren todas las palabras. La fracción de destinos con más de 0,156h impares es a lo sumo

    (4/3)ˡ (5/3)^(−0,156h) ≤ 2^(−11h/1000),

por suma de (5/3) elevado al peso y 5^156·3^94>2^11·4^250. Se cuentan destinos primero y luego sus antepasadas. El 3ʷ se cancela y la masa descartada, sumando los pesos, es O((h+1)·2^(−h/2000)). Esto vale aunque el prefijo determine la continuación por completo.

## 3. Reunión física y recuento

En los orígenes conservados, I no pierde más que los impares adicionales de x. Por tanto I sigue positivo hasta H para cada d≤H. Para d>H ya es imposible una reunión porque y≥9ᵈx y cada paso de T cambia el tamaño por un factor entre 1/2 y 2.

Para los dos relojes, en ambas trayectorias todos los valores hasta H son ≥2^(h/4) para h grande. En efecto, poner z=x o y y s=0 o 2d respectivamente. Hasta t≤h se tiene Tᵗ(z)≥2^(h−t)3^(s+wₜ(z))≥2^w por s+wₕ(z)≥w. Desde h basta 3ʷ/2ˡ≥2^(h/4). Una igualdad física a tiempos i,j≤H daría

    |(i−j) ln 2 − (wᵢ(x)−2d−wⱼ(y)) ln 3| = O(h·2^(−h/4)).

Se suman los errores ln(1+1/(3n)) en los pasos impares y el error inicial ≤1/(4x). Por la [separación logarítmica del caso alto](DOS_RELOJES_CUARTO.md#3-si-siempre-se-mantuvieron-arriba), con coeficientes de tamaño ≤3H, esto obliga a i=j y a Iᵢ=0, imposible. Se usa sólo la estimación externa del caso alto. En la [prueba del lema 2.2 de Lagarias](https://arxiv.org/pdf/math/0512006#page=11) se recoge la cota de Simons y de Weger para todo k≥1 y a entero, |a ln 2−k ln 3|>k^(−13,3)/484. Si el segundo coeficiente es negativo se cambian ambos signos. Si es cero basta la separación ln 2.

Cada palabra conservada pesa menos de 2^(−0,918h), pues 3^10000>2^15849 y w≥1999h/6000. La masa ≥2/3−o(1) prueba el recuento. En particular 0,918 supera el [exponente suficiente de 0,91](UMBRAL_CONOS.md). La prueba no afirma que el número de fallos permanentes sea positivo.

Incluso sin la estimación externa se obtiene la obstrucción en una sucesión de alturas, suficiente para impedir la cota superior uniforme. Tomar α=ln 3/ln 2 y denominadores Q de fracciones reducidas p/Q con |α−p/Q|≤1/Q², arbitrariamente grandes por el principio del palomar e irracionalidad. Con h=⌊Q/10⌋ todo coeficiente no nulo b de ln 3 satisface |b|≤3H<Q/2. Entonces la distancia de bα a un entero es ≥1/Q−|b|/Q²≥1/(2Q).

## 4. Los mismos orígenes admiten descenso

Para un d fijo, en los h primeros pasos contar las discordancias ν y las entradas V con nivel impar y aditivo par. Detener los conteos en cero. Entre las discordancias hay al menos ν/2 desde nivel par, pues los signos alternan la paridad del nivel empezando en par. Desde cualquiera de ellas se entra en nivel impar y aditivo par con probabilidad ≥1/3, pues los dos aditivos posibles tienen distinta paridad. Desde una entrada contada en V se permanece en ese tipo con probabilidad ≥1/3, pues ν₂(3ⁱ−1)=1 en nivel impar.

La suma de indicadores de alcanzar ese tipo en los pasos 1 a h es ≤V+1. Restar sus medias condicionales y usar la misma cota de cuarto momento con desviación h^(9/10) da, fuera de masa o(1) incluso sumando sobre d≤H,

    V+1 ≥ (ν/2+V)/3 − h^(9/10),    ν+V ≤ h.

Por tanto ν≤4h/5+o(h). Los incrementos de I tienen media condicional 1/3 en las discordancias y cero en los pasos comunes. El mismo cálculo da Iₕ−2d≤ν/3+o(h) en los caminos sin contacto con cero. Como w≤0,334h, para h grande wₕ(y)≤0,602h. Para d≤h/100 se obtiene

    Tʰ(y) ≤ 19·3^(2d+wₕ(y)) ≤ 19·3^(0,622h) < 2^(0,99h).

La primera desigualdad usa y=9ᵈ(x+1/4)−1/4 y x≤18·2ʰ−1. La última se sigue de 3^622<2^990. También Tʰ(x)<2^(0,99h). Hemos conservado masa ≥2/3−o(1). En particular el filtro de reunión directa deja sin decidir muchísimos pares cuyos dos extremos ya disponen de representantes menores que x. Su conexión a la raíz requiere una inducción. Véase [la transferencia a un fallo menor](FALLO_MENOR.md).

## 5. Comprobación y alcance

El [generador](tablas_quinto.cpp) itera en enteros de 64 bits y escribe dos vectores temporales en orden nativo. La validez sólo depende de las filas comprobadas en Python. El [otro control](control_continuacion.py) compara sumas por antepasadas con recorridos hacia adelante y contrasta las trayectorias físicas con el filtro de margen y cola. En h=16, r=2, de 65 536 orígenes pasan el filtro 14 143. Ninguno tiene reunión hasta 20 y en 4432 ambos sitios del par directo ya están bajo x al paso 16. Este filtro finito no exige la restricción asintótica sobre w.

[Lean](ContinuacionReal.lean) verifica las desigualdades locales de deriva, el caso de valoración alta, los márgenes numéricos, la inducción inversa condicionada a las filas y la persistencia del desfase al sumar pesos. Las tablas se controlan externamente. La concentración, el recuento, el paso a relojes libres y el descenso simultáneo son pruebas escritas. Desde esta carpeta, con Lean 4.32.2, ejecutar

    export LEAN_PATH="$(mktemp -d)"
    (cd ../raton20261212 && for f in Salidas PuenteFases Copa TresUnos; do lean -o "$LEAN_PATH/$f.olean" "$f.lean" || exit 1; done)
    for f in PlazoQuinto LeyComun; do lean -o "$LEAN_PATH/$f.olean" "$f.lean" || exit 1; done
    g++ -O3 -Wall -Wextra -std=c++17 tablas_quinto.cpp -o "$LEAN_PATH/tablas"
    "$LEAN_PATH/tablas" 140 100 "$LEAN_PATH/binaria.dat" "$LEAN_PATH/ternaria.dat"
    lean --version
    lean ContinuacionReal.lean
    python3 -B comprobar_quinto.py --binaria "$LEAN_PATH/binaria.dat" --ternaria "$LEAN_PATH/ternaria.dat"
    python3 -B control_continuacion.py --alturas 2 3 4 5 7 8 9 11 12 13 15 16 --arbol 9 --tope 80
