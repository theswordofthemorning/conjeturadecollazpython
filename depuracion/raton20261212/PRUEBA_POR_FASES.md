# Reuniones después de una imitación de longitud variable

[Lectura del laboratorio](LECTURA_INTERNA.md) · [Cálculo reproducible](cotejar_puente.py) · [Salida](evidencia_puente.txt) · [Lean](PuenteFases.lean)

**Resultado.** Las quince clases de los tres fantasmas admiten un test con quince pares de parámetros. Si se exige que tanto el origen como el menor sean 20 módulo 27, bastan dieciocho pares. La longitud de la imitación no está acotada. El test certifica gemelos en densidad relativa tendente a uno al aumentar el plazo adicional. Hay casos individuales en que el test falla para siempre aunque exista reunión.

## Dos elecciones del menor

En los positivos usamos T(n)=n/2 si n es par y (3n+1)/2 si es impar. Escribimos Sₖ(n) para el número de entradas impares en los k pasos de T, desde el tiempo 0 hasta k−1. Cada paso es una pregunta. Para g=1,5,17 fijamos

    a=v₂(n+g)≥16,     n=2ᵃq−g,     q impar positivo.

Sea F(g)=−T(−g). Si h=Fᵃ(g), p es la cuenta impar de la referencia en esos a pasos y e=a−p, entonces

    y=Tᵃ(n)=3ᵖq−h.

La diferencia inicial con −g es múltiplo de 2ᵃ. En cada paso conserva la paridad necesaria, se divide por dos y se multiplica por tres sólo si la entrada es impar. [PuenteFases.traslado](PuenteFases.lean) prueba la identidad. Las tres listas de magnitudes, repetidas cíclicamente, son

    1
    5, 7, 10
    17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34.

**Elección libre.** Es la que se aplica a las [quince clases abiertas](METODOS_PARA_X.md#ensayo-en-las-quince-clases-del-ratón). Poner d=1 para g=1 y d=e para g=5,17. Escribir u=a−d. El candidato m=2ᵘq−1 llega tras u pasos impares a x=3ᵘq−1. Para g=1 se tiene u≥15. Para las otras dos referencias, p≥11 y e≥5, como se ve ya en el paso 16. Se cumple 0<m<n. Cuando a es un múltiplo del período, el candidato coincide con el de la [tabla de salidas anterior](METODOS_PARA_X.md#ensayo-en-las-quince-clases-del-ratón).

**Elección dentro de P.** Suponer ahora n≡20 mod 27. Se trata de una población distinta. Para g=1 tomar d=3, u=a−3 y m=(n−7)/2=4(2ᵘq−1). Este m es 20 módulo 27 y llega a x=3ᵘq−1 en u+2 pasos. Para g=5,17 elegir d igual al menor par ≥e y u=a−d. Poner

    m = 36·2ᵘq−16 = 16(9·2^(u−2)q−1).

Aquí d≥6 y u≥10. Cuatro mitades y luego u−2 impares llevan a x=3ᵘq−1, de nuevo en u+2 pasos. Como d es par y n+g≡1 mod 3, también 2ᵘq≡1 mod 3. Así m≡36−16≡20 mod 27. Además m≤9(n+g)/16−16<9n/16. Para g=1 también 0<m<9n/16. [PuenteFases.interna e interna_uno](PuenteFases.lean) certifican estas condiciones. La construcción entrega un **candidato** menor en P. Para afirmar identidad falta reunir x e y.

## Qué información queda al salir

En ambas elecciones, con δ=d−e y c=3ᵟ−h, vale

    y=3ᵟx+c,     x=3ᵘq−1.

Con candidato libre hay una pareja (δ,c) para −1, tres para −5 y once para −17. Con candidato en P se obtienen una, seis y once. La vuelta de −5 añade un par, cambiando la paridad de e. La de −17 añade cuatro y conserva esa paridad. En las dos elecciones 0≤δ≤3 y |c|≤135.

Tras k pasos adicionales el test exige

    Tᵏ(x)=Tᵏ(y),     Sₖ(x)=δ+Sₖ(y).

δ es el desfase necesario para igualar los coeficientes de q. En la construcción interna m consume dos impares menos que u cuando g=5 o 17. Allí δ no es la diferencia de los pesos físicos totales. El test sólo necesita la primera igualdad para acreditar la reunión. La segunda permite transportarla por una clase entera. La reunión real admite incluso tiempos adicionales distintos.

Por ejemplo, si la elección es interna, cualquier igualdad Tⁱ(y)=Tʲ(x) da T^(a+i)(n)=T^(u+2+j)(m). Los dos tiempos se cuentan desde sus respectivos orígenes. El [lema empalme](PuenteFases.lean) no exige igualdad de relojes.

## Cuánto cubre el test

**Ley.** Fijar g y a. Tomar densidad natural relativa en q positivo impar, con cualquier residuo fijado módulo un entero impar, por ejemplo el inducido por n módulo 9 o 27. A plazo k≥1, x recorre uniformemente los 2^(k−1) residuos pares módulo 2ᵏ porque 3ᵘ es impar. El éxito es periódico en esas cifras. Al cambiar x por x+2ᵏb, los extremos cambian en 3^(Sₖ(x))b y 3^(δ+Sₖ(y))b. Bajo la condición de pesos los cambios se cancelan. Un éxito temprano permanece al avanzar ambos caminos.

**Orden de la fracción que falta.** Para cada pareja, la proporción de fallos del test a plazo k es Θ(1/√k) con constantes comunes a todas las fases. La [cota de Cigarras](../revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md) da la parte superior C(1+δ+√ln(2+|c|))/√k en residuos sin condicionar. Imponer x par cuesta un factor a lo sumo dos. Esto se aplica en el espacio de residuos binarios, donde pueden elegirse representantes positivos arbitrariamente grandes para ambas entradas.

Para la parte inferior, si δ>0 el primer paso, con x par, deja nivel al menos uno. Si δ=0, c≠0 y antes de la primera discordancia las dos entradas no se igualan. Esa discordancia llega tras v₂(c) pasos compartidos y deja nivel uno. A partir de ahí las cifras libres son justas. En cada paso en que las paridades difieren se sube o baja con igual probabilidad, porque la relación tiene multiplicador impar y el siguiente bit elige la orientación. Si el nivel positivo no regresa a cero en k cambios, tampoco puede haber éxito en k pasos físicos. Por [reflexión](../revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md#cota-inferior-y-número-de-salidas), la probabilidad de ese suceso desde nivel uno es binom(k,⌊k/2⌋)/2ᵏ. La cota también vale si aún no hubo discordancia al vencer el plazo. Las constantes no dependen de la longitud a ni del residuo impar impuesto. Esto es una afirmación de densidad. Ninguna afirmación puntual se deduce del límite.

**Conteo exacto a k=20.** Dentro de cada clase con a≥16, la longitud exacta a=16+j tiene peso 2^(−j−1), incluso fijando el residuo ternario. Si el período de la tabla es L y Eⱼ es el número de éxitos sobre 2¹⁹ al tomar a=16+j, la fracción de la clase es

    [Σ_{0≤j<L} Eⱼ/2^(20+j)] / (1−2^(−L)).

La cola desde j=J queda contenida en una progresión de peso 2^(−J). Esto justifica la suma sin suponer independencia entre longitudes.

| Referencia | Salida anterior en cada resto abierto | Libre a 20 pasos adicionales | Dentro de P a 20 pasos adicionales |
|---|---:|---:|---:|
| −1 | 1/2 | 292321/524288 ≈ 55,756 % | 15917/262144 ≈ 6,072 % |
| −5 | 1/112 | 137517/917504 ≈ 14,988 % | 113333/688128 ≈ 16,470 % |
| −17 | 1/8188 | 61400677/1073217536 ≈ 5,721 % | 56868901/1073217536 ≈ 5,299 % |

La columna libre incluye los aciertos anteriores porque usa los mismos candidatos y las reuniones de aquella tabla igualan los pesos de la comparación. Las dos primeras columnas se refieren a cada uno de los cinco restos ρ en la referencia correspondiente. La última condiciona a la vez n≡20 mod 27 y 2¹⁶ | n+g. No se suman las columnas. El reloj total de n es a+20, que carece de cota fija.

**Cotejo.** El [programa](cotejar_puente.py) cuenta los estados (δ,c) por dos extensiones de cada bit libre, intercambiando las entradas si el desfase cambia de signo. Para bit b de x y b′ de y, el nuevo nivel firmado es s=δ+b′−b. Con s≥0 el aditivo pasa a (3^(b′)c+b′−3ˢb)/2. Con s=−1 se invierte la pareja y resulta (1,(1−3c)/2). El estado (0,0) se absorbe. Hasta k=12 se comparó cada fila con la enumeración directa de todos los residuos pares. Se comprobaron además 21384 pares de orígenes por iteración física. Los [conteos](evidencia_puente.txt) y sus fracciones usan enteros y Fraction. La cuenta a 20 y sus límites no están formalizados en Lean.

## Un fallo que no se arregla esperando

Para caminos que llegan a 1, usar D(v)=2S−l, con S impares y l pasos hasta su primera llegada. Una vuelta 1→2→1 no cambia D. Según el [criterio de sitios de unión](../revision20261210/SITIOS_DE_UNION.md#un-encuentro-individual-que-ningún-plazo-convierte-en-identidad-de-nivel), las dos igualdades del test pueden cumplirse a algún plazo si y sólo si D(x)−D(y)=2δ. En efecto, una reunión equilibrada persiste hasta una visita simultánea a 1. En el otro sentido, la igualdad implica que las longitudes hasta 1 tienen la misma paridad y se pueden alinear agregando vueltas.

Con n=196607 y g=1 la elección interna da m=98300, a=16, u=13 y δ=3. Los extremos son x=4782968 e y=129140162. Desde x se llega a 1 en 89 pasos, con 42 impares. Desde y se llega en 127, con 63 impares. Así D(x)−D(y)=−4, distinto de 6. Pese a ello x e y se reúnen en 44 a los 77 y 115 pasos, respectivamente. Al incluir los prefijos, T⁹²(m)=T¹³¹(n)=44. La [evidencia](evidencia_puente.txt) contiene también un fallo permanente para cada una de las otras dos referencias y un acierto para cada referencia.

Por tanto, aumentar únicamente el plazo equilibrado perdería conexiones reales de la copa. La siguiente prueba debe permitir otros relojes o cambiar de visitante.
