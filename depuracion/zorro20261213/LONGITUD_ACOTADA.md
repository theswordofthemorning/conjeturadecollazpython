# Ratón, Leonas, Cigarras y Vicuñas · Tramos de valores distintos bajo una cota

17 de diciembre de 2026 · C123, B114 y A113 · [Pico ordinario](PICO_ORDINARIO.md) · [Evidencia](evidencia_longitud_acotada.txt)

Sea T sobre positivos, con a/2 en los pares y (3a+1)/2 en los impares, incluso tras 1. Para k≥0 poner h=8k, N=2ʰ y

    U = (3³·5⁵)^k = 84375^k,   B = 128h,
    L(k) = ⌊128·8ʰ/U⌋ + 257B.

**Todo tramo de n valores distintos de una órbita de T, todos menores que N, satisface n≤L(k).** Se cuentan los valores de las fechas 0,…,n−1 desde el comienzo del tramo. La hipótesis de distinción es esencial.

Por tanto, para una cota arbitraria X≥1, tomar el menor k con X<N. Como N≤256X, la longitud de un tramo sin repeticiones bajo X es O(X^α), donde

    α = log₂(8⁸/84375)/8 ≈ 0,954434003.

El paso a la notación asintótica es escrito. Las potencias enteras, las sumas y la cota L son [pruebas en Lean](LongitudAcotada.lean). Los factores constantes son grandes. En la escala N=256^k, la fórmula todavía supera N para k=19.

## Masa de las palabras

Asignar peso 3 a cada entrada par y 5 a cada impar. Sea W(x) el producto durante h pasos desde x. Si hay w impares, W(x)=3^(h−w)5^w. Así W(x)≥U si w≥5k. En cada progresión a+qi de paso impar, para 0≤i<2ʰ, la suma de W es 8ʰ. Se admite a=0 para el conteo auxiliar y se prolonga T por T(0)=0. Al dividir los parámetros por paridad se obtienen dos progresiones de paso impar tras el primer paso, con factores 3 y 5. [MasaParidades](MasaParidades.lean) prueba la identidad por inducción.

Para posiciones distintas dentro de [0,N), la suma de pesos queda acotada por la suma total. [SumaParidades](SumaParidades.lean) prueba esta desigualdad y la suma sobre desplazamientos. No se supone independencia entre tramos solapados.

## Por qué hacen falta bloques ricos en impares

Partir de 0<x<N y considerar B entradas seguidas. Si todas valen al menos 256, un paso impar multiplica por un factor a lo sumo 769/512. Si cada uno de los 128 bloques consecutivos de h pasos tiene a lo sumo 5k impares, hay a lo sumo 640k impares. Entonces

    Tᴮ(x) ≤ x·(769/256)^(640k) / 2^(1024k) < 1,

porque 769^640·256 < 2^1024·256^640. Esto contradice la positividad. Por tanto, o se visita un valor menor que 256 o uno de los bloques tiene más de 5k impares. [ContraccionParidades](ContraccionParidades.lean) certifica el cálculo entero. Para k=0 no hay x en el dominio.

## Sumar sin contar dos veces dentro de un desplazamiento

Si n>B, usar los n−B comienzos i=0,…,n−B−1. En cada uno, sumar W en los 128 puntos de fechas i+jh, 0≤j<128, y añadir U por cada entrada menor que 256 en las B fechas desde i. Por lo anterior el resultado vale al menos U.

Para cada j fijo los puntos son distintos cuando varía i. Por tanto los pesos suman a lo sumo 128·8ʰ, y las entradas pequeñas aportan a lo sumo 256BU contando por separado los B desplazamientos. Resulta

    (n−B)U ≤ 128·8ʰ + 256BU.

La división entera da la cota anunciada. El caso n≤B es inmediato. La [decisión de conexión bajo un techo](RED_FINITA.md) usa la cota con un margen para terminar una racha de impares.

## Segundo cálculo

    python3 -B control_longitud_acotada.py --hasta 16 --escalas 0 1 2 19 20 32 64 128

El [control](control_longitud_acotada.py) reconstruye las multiplicidades binomiales y la masa por pasos ordinarios en tres progresiones. A longitud 16 la suma da 281474976710656 en cada una. Comprueba además la desigualdad de contracción y los márgenes de ocho escalas con enteros.

La [cola binomial](LONGITUD_BINOMIAL.md) ajusta el exponente y la [barrera por prefijos](LONGITUD_PREFIJOS.md) controla además cada cruce intermedio del techo.
