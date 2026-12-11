# Vicuñas. Primer reloj que admite una visita al dejar libres las cifras ternarias

Sea T el atajo de Collatz en los positivos, con salida par n/2 e impar (3n+1)/2. Sea A la progresión 3 módulo 24. Un origen a visita a x si Tʰ(a)=Tʲ(x). Se permite 0≤j≤H y se minimiza h. Para cualquiera de las [dos referencias r/q](OPTIMO_DE_LA_PROGRESION.md), fijamos H≥2, M≥2 y la progresión

    x ≡ −1 mod 2^(H+3),       qx ≡ r mod 3^M.

Distinguimos tres fechas. D₆₄ es el menor h en que para x arbitrariamente grandes puede llegar un a de A inferior a 64x+35. D₂ pide un origen a≤2x fuera de la [lista de cuatro](VENTANAS_SIN_MENORES.md). D₁ exige a<x. En cada fecha, el encuentro vale en una subprogresión infinita a partir de un umbral. Antes de la fecha, todos los x suficientemente grandes de la progresión conservan la exclusión correspondiente. El umbral puede depender de los dos relojes.

| M | D₆₄ | D₂ | D₁ |
|---:|---:|---:|---:|
| 6 | 13 | 15 | 17 |
| 7 | 16 | 16 | 18 |
| 8 | 17 | 21 | 23 |
| 9 | 19 | 23 | 25 |
| 10 | 21 | 27 | 29 |

La tabla usa H=3 y r/q=737902/6385. Para que todos los x suficientemente grandes sigan sin visitante menor hasta h=18 inclusive, bastan y hacen falta **ocho cifras**. El mismo mínimo conserva la lista. Para que también siga ganando 64x+35 en A, hacen falta **nueve**. Las progresiones son anidadas al aumentar M. El ejemplo x=37 478 527 de la [ficha de precisión](PRECISION_DEL_COSTE_OPTIMO.md) exhibe el fallo con siete cifras. Con H=5 y h≤37, el mínimo conjunto en esta referencia es 21, pues D₆₄ pasa de 37 a 41 entre M=20 y 21, con D₂≥45. Las fechas se refieren siempre al visitante.

Cuando H≥D−1, H≥2 y D≥8, las exclusiones acertadas por la clase valen [desde el primer entero positivo](UMBRAL_DE_LA_RAMPA.md).

## Dónde deja de decidir el prefijo ternario

Leamos la palabra al revés desde y=Tʲ(x)=(3/2)ʲ(x+1)−1. E duplica y O aplica (2y−1)/3 cuando da un entero. Cada O gasta una cifra. Las primeras M+j cifras de y quedan fijadas. Si se usan menos de M+j inversiones impares, funciona el inventario de la [prueba del coste](PRECISION_DEL_COSTE_OPTIMO.md), también bajo la condición final 3∣a. Para h<j las cotas del tramo firmado de las fichas del coste y de los cuatro orígenes dan la misma exclusión. Para h≥j, tras las primeras j inversiones, con v pares, quedan M+v cifras al comparar con el corte racional. La pendiente y las paridades se conservan en cada paso de esa comparación.

Llamamos frontera al instante en que el número de O llega por primera vez a M+j. Denotemos por e los E hasta allí. Su hora es h₀=j+M+e y la pendiente del origen de frontera respecto de x vale R₀=2^(M+e)/3ᴹ. El corte positivo del inventario racional sigue siendo alcanzado desde un entero positivo, incluso al gastar la última cifra. Ninguna pendiente ≤2 del inventario libre tiene denominador reducido 3ᴹ. Por tanto R₀>2.

Al sustituir x por x+2^(H+3)3ᴹ, el origen de frontera aumenta exactamente en 2^(H+3+M+e), que es una unidad módulo tres. Desde ahí se puede imponer cualquier sucesión finita de inversiones. Cada nueva O fija una de las tres cifras siguientes, y el incremento del origen al pasar al siguiente representante admisible sigue siendo coprimo con tres. Se puede exigir además 3∣a al final. El prefijo directo OOE equivale a a≡3 mod 8. Junto con 3∣a caracteriza A. Los representantes grandes garantizan positividad. Como la pendiente final tiene denominador reducido ≥9, jamás coincide con 1, 2, 64 ni con las pendientes de los cuatro orígenes. En una ventana finita hay finitas rectas afines, así que para x suficientemente grande basta comparar pendientes estrictas.

## Cómo se obtiene el mínimo

Para K=1,2 la mejor continuación de longitud k es Oᵏ. Se toma el menor k≥0 con 2^(M+e+k)<K·3^(M+k). Para K=64 se exige OOE al leer hacia delante. Con cero letras nuevas puede ya estar OOE. Con una letra sólo sirve añadir O a un comienzo OE. Con dos se requeriría una E al comienzo de la frontera, que empieza por O. Con k≥3 la continuación inversa óptima es O^(k−3)EOO, cuya pendiente es 2^(M+e+k)/3^(M+k−1). En cada uno de los tres tipos de frontera basta la menor e.

Para cada j se inicia el estado (k,z) en k=M+j y z=y mod 3ᵏ. La arista E lleva a (k,2z mod 3ᵏ) con coste uno. La arista O baja a (k−1,(2z−1)/3 mod 3^(k−1)) con coste cero si es legal. Antes de la última O sólo interesan resultados coprimos con tres, pues un múltiplo de tres sólo puede duplicarse. Hasta k=2 se calculan distancias mínimas con una cola de doble extremo. Las dos últimas O tienen forma EᵈOEᶠO. Dado el tipo de comienzo directo, basta 0≤d≤6 y 0≤f≤2 por los períodos de 2 módulo nueve y tres, conservando la distinción entre un bloque vacío y uno positivo. La elección de tipo sólo depende del final de esta palabra. Se minimiza h₀+k sobre las fronteras. Una cota inferior j+M+e, con e el mínimo que permite R₀>2, permite cerrar también la búsqueda sobre j cuando H crece.

El [programa](cotejar_reloj_del_primer_trit_libre.py) levanta cada palabra ganadora a dos parejas físicas consecutivas y recorre T hacia delante. La [salida](evidencia_reloj_del_primer_trit_libre.txt) incluye distintas ventanas. La [enumeración por congruencias](DENSIDAD_DEL_PRIMER_FALLO.md) reconstruye por separado las fechas y las proporciones. La prueba de optimalidad del algoritmo es escrita. Para cada subclase ganadora la construcción hacia una potencia de dos de la ficha de las cuatro visitas da también infinitos x que sabemos convergentes.
