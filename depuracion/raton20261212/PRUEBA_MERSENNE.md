# La prueba de Mersenne y la familia de −88

[La segunda imagen de R y la rama de 20](SEGUNDA_IMAGEN.md) · [Plazos con todos los saltos](RELOJES_LIBRES.md)

[Pregunta de Omar](MENSAJES_DE_OMAR.md#la-prueba-de-mersenne) · [Equivalencias](PruebaMersenne.lean) · [Barrera](BarreraMersenne.lean) · [Descensos](OptimoMersenne.lean) · [Control](control_mersenne.py) · [Evidencia](evidencia_mersenne.txt)

[Plazo óptimo tras la subida en exponentes de la forma 56+2^(s+1)t](MARGEN_SEPARACION.md)

## Respuesta

**Sigue abierto si todo 2^B−1, B≥1, llega a 1.** La prueba propuesta por Omar y Claude identifica exactamente el problema de llegada a 1 para 27·2^A−88, A≥8. Hay una igualdad con cuatro pasos de diferencia antes de terminar la subida. Además se pueden retirar quince clases infinitas de exponentes de un criterio equivalente a esta pregunta.

T(n)=n/2 para los pares y (3n+1)/2 para los impares positivos, sin detener el mapa en 1. La relación x∼y significa Tⁱ(x)=Tʲ(y) con i,j enteros no negativos independientes. Escribimos

    M_B=2^B−1,    Z_B=3^B−1,    X_A=27·2^A−88,    R(x)=9x+2.

El dominio de M empieza en B=1, pues M₀=0. La pregunta de llegada para X se distingue del encuentro con alguno de los siete Rᵈ(X). [Retirar X para A≥65](FRANJA_VEINTE.md) del criterio global usa hipótesis sobre los demás números.

## La igualdad exacta

Para 0≤i≤B, Tⁱ(M_B)=3^i·2^(B−i)−1. Cada paso previo a B sale de un impar. Para A≥8, las magnitudes en el prefijo negativo son 88, 44, 22, 11, 16, 8, 4, 2, 1. Hay un paso impar en los primeros ocho. Por tanto

    T⁸(X_A) = 81·2^(A−8)−1 = T⁴(M_(A−4)),
    T^A(X_A) = 3^(A−4)−1 = T^(A−4)(M_(A−4)).

Así se explican los A−8 pasos impares seguidos de Omar. Para A=8 el tramo tiene longitud cero. El valor Z_B da el final de la subida inicial de M_B, sin suponer que sea el máximo de la trayectoria. Como dos órbitas reunidas comparten la llegada a 1 y M₁, M₂, M₃ llegan, las dos preguntas universales son equivalentes. [encuentro, cima88 y cola](PruebaMersenne.lean).

## Cuánto pide el método

En la [franja de 16180](FRANJA_VEINTE.md) tomemos

    Y(n)=27·2^54·9^n−16180,    n≥0.

En 54 pasos, Y(n) llega a Z_(32+2n) y R(Y(n)) llega a Z_(36+2n). Luego

    Todo M_B llega a 1  ⇔  para todo n≥0, Y(n)∼R(Y(n)).

De izquierda a derecha ambos lados del encuentro llegan a 1. De derecha a izquierda, si B≥36 es par, usamos n=(B−36)/2 para reducir B a B−4. Las bases de B=1 a 35 se verifican a los 304 pasos desde Z_B, con resultados 1 o 2. Para B impar se cumple T²(Z_B)=T²(Z_(B+1)) porque 3^B≡3 módulo 4. Se demuestra primero la llegada en todos los pares y después se incorpora cada impar. La reducción conserva t=9^n impar en Y, así que recortar la potencia de dos de t ya no produce descenso. [criterio y nueves](PruebaMersenne.lean).

Éste es el alcance de la prueba de fuego. Suponer resuelto el primer salto en toda esta sucesión ya presupone una afirmación equivalente al objetivo de Mersenne. El criterio general de siete saltos en P y la pregunta de primer salto en Y(n) tienen cuantificadores diferentes.

## Los relojes después de la subida

**Barrera.** Supongamos 3K<B y 2^K divisor de Z_B. Para todo 1≤C≤B−2 son imposibles los encuentros Tⁱ(Z_B)=Tʲ(Z_C) con ambos relojes ≤K. El resultado admite todos los exponentes menores salvo el vecino inmediato. Para cada K hay infinitos B admisibles, por ejemplo B=2^K m con m>3K. [barrera e infinitos](BarreraMersenne.lean).

**Prueba.** Después de j pasos sobre Z_C, con q igual a C más el número de salidas impares, se tiene

    2^j Tʲ(Z_C)+1=3^q+e,    e≥0,    e+2^j≤3^j,    e=0 ⇒ q≤C+1.

Inicialmente e=0. Un paso par conserva e. Un paso impar lo cambia a 3e+2^j−2. El primer paso es par, por lo que sólo un paso impar en j=1 puede mantener e=0. Estas recurrencias también dan la cota superior por inducción.

El lado B empieza por K divisiones exactas. De haber igualdad,

    2^j 3^B+2^i = 2^i 3^q + (2^i e+2^j).

El paréntesis es a lo sumo 3^(2K). Si q≤2K, el lado derecho sería a lo sumo 3^(3K)+3^(2K), menor que 3^B. Luego q>2K. Reducir módulo 3^(2K+1) da 2^i=2^i e+2^j, de donde e=0 e i=j. Queda B=q≤C+1, contradicción.

Los relojes de esta barrera cuentan pasos **desde Z**. Para M_B y M_C se puede añadir B y C al construir encuentros. La cota de exclusión sólo concierne al tramo posterior a las dos subidas.

## Quince clases con encuentro en el paso K+1

Para cada fila se toma B=2^(K−2)(2m+1), m≥0. Entonces ν₂(Z_B)=K. Esto se obtiene de 3^(2(2m+1))≡9 módulo 16 y de elevar al cuadrado sucesivamente. Cada cuadrado incrementa la valuación en uno. Los 17 pares (K,d) de la tabla cumplen

    T^(K+1)(Z_B) = T^(K+1)(Z_(B−d)).

Aquí d es la disminución del exponente. La barrera anterior garantiza que K+1 es el mínimo del mayor de los dos relojes desde Z, incluso admitiendo cualquier otro C≤B−2.

| K | d | K | d | K | d |
|---:|---:|---:|---:|---:|---:|
|7|2|13|4|17|6|
|21|8|28|12|31|10|
|49|22|65|24 o 26|70|36|
|81|44|85|46|91|40|
|101|48 o 50|119|54 o 62| | |

**Cómo se comprueba sin recorrer B.** Buscamos a,r con

    0≤a<2^K,    3^d(a+1)=2^K r+1,
    T^K(a)=3r+1,    número de salidas impares de a en K pasos = d+1.

La primera igualdad fija a como el residuo de 3^(−d)−1 módulo 2^K. Escribimos Z_B=2^K z con z impar. Por la congruencia, Z_(B−d)=a+2^K u para u≥0 y z=r+3^d u. Al trasladar el prefijo de a se obtiene

    T^K(Z_(B−d))=3r+1+3^(d+1)u=3z+1,    T^K(Z_B)=z.

Ésta es la V. En el siguiente paso el impar z y el par 3z+1 se unen en (3z+1)/2. Para K=13 y d=4 bastan a=2224 y r=22. En particular **Y(n)∼R(Y(n)) para n=2048m+1006**, porque 36+2n=2048(2m+1). En esos Y los relojes 54+14=68 funcionan, sin afirmar que sean mínimos desde Y.

[adelanto, altura_exacta, borde y parte_resuelta](OptimoMersenne.lean) certifican el argumento. [reduccion](OptimoMersenne.lean) prueba que en el criterio de Mersenne basta exigir el primer salto para los n cuyo B=36+2n queda fuera de las quince clases. Cada fila reduce B a otro par positivo menor. La inducción permite aplicar tantas reducciones como corresponda. Para los d distintos de cuatro la conclusión es un descenso de exponente, sin exigir una cita directa entre Z_B y Z_(B−4).

El [control](control_mersenne.py) encuentra las 17 fichas buscando d pares con 2≤d<K y 3≤K≤119. Sólo este recuento está limitado por el barrido. Las implicaciones de las 17 fichas valen para todo m. Queda por construir descensos cuando la primera oportunidad falla, en particular para alturas ausentes de la tabla como K=3. Una búsqueda limitada no excluye citas posteriores.

En el [estudio posterior de los dos relojes](RELOJES_MERSENNE.md) se prueba la sincronía hasta el menor exponente y se retira una clase adicional de altura 3. En total quedan dieciséis clases retiradas tras ese paso.

La [caracterización de la primera cita](COMPARAR_ALTURAS.md) demuestra también la necesidad de las fichas. El [vértice de un bloque](VERTICE_MERSENNE.md) conecta Mersenne consecutivos, la familia de −88 y la fila de P en subprogresiones de cualquier clase binaria de índices.

## Medición de los siete saltos desde X

Calculamos cada A entero de 120 a 960 inclusive. L es el primer tiempo en 1 desde X. Para cada d de 1 a 7 seguimos Rᵈ(X) hasta su primera visita a la trayectoria de X, incluida la unidad. Antes de 1 no hubo repeticiones. Por determinismo ésa es también la menor posición i alcanzable en la trayectoria de X por ese candidato. Elegimos al menor i y desempatamos por el menor j del candidato. El límite de 30 000 pasos por trayectoria no se alcanzó. La fracción comparada es i/L.

| Medida | Resultado en 841 exponentes |
|:---|---:|
| i/L ≥ 99 % | 693 |
| Mediana de i/L | 6096/6113 |
| Valor común entre 11 y 35 inclusive | 525 |
| Entre 6 y 14 pasos restantes hasta 1 | 583 |
| Mínimo de i/L | 631/989 en A=274 |
| Máximo de i/L | 2465/2466 en A=844 |

En A=720 se reúnen en 488 con d=2, i=5905, j=4534 y L=5922. En A=274 se reúnen con d=3 e i=j=1262 en un valor de 163 bits. La tendencia a reunirse tarde es clara en el intervalo. El rango de valores de 11 a 35 no es uniforme. La comparación con números típicos de P queda sin evaluar porque requiere especificar la distribución de muestreo.

[Datos y bordes A=8,9,10](evidencia_mersenne.txt). El mismo control compara 50 721 parejas de exponentes hasta B=320. Para reproducir los datos, las tablas y las consultas de axiomas desde un directorio temporal vacío, ejecutar [comprobar_ocho.sh](comprobar_ocho.sh).
