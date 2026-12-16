# Ratón, Leonas, Cigarras y Vicuñas · Las dos primeras fechas tras las huellas

16 de diciembre de 2026 · C49 · [Inducción por huellas](INDUCCION_HUELLAS.md) · [Enlaces interiores](PESO_INTERIOR.md)

## La primera visita posible

Toma T(n)=n/2 para pares y (3n+1)/2 para impares positivos, también después de 1. En la pareja k≥0 con xₖ=9k+2 e yₖ=81k+20, un inicio anterior es un xₘ o yₘ con 0≤m<k. Para cualquier valor b, la condición es

    Pₖ(b) = (b≡2 módulo 9 y b<xₖ) o (b≡20 módulo 81 y b<yₖ).

Supongamos que un lado a carece de [apoyo por huellas](HUELLAS_PREFIJO.md) en el plazo H. Es decir, su huella no intersecta la de ningún inicio anterior, calculadas todas con ese plazo. Queremos la primera fecha i con Pₖ(Tⁱ(a)). **Es necesario i≥H+4.** Para las dos primeras fechas hay criterios exactos en el último valor z=Tᴴ(a). Cada fila exige r≥0 entero y Pₖ(b).

| Fecha i | z | b=Tⁱ(a) | Paridades a partir de z |
|---|---|---|---|
| H+4 | 16r+11 | 27r+20 | 1101 |
| H+5 | 32r+22 | 27r+20 | 01101 |
| H+5 | 32r+7 | 81r+20 | 11101 |
| H+5 | 32r+23 | 27r+20 | 11100 |

El 1 denota impar. Las cuatro condiciones sobre z son disjuntas. Cada acierto da la primera visita. Que un valor final pertenezca a la tabla sólo requiere cálculo entero. La necesidad de estas formas presupone la falta de apoyo.

## Demostración

Toda visita hasta H ya pertenece a la huella. Desde z se incluye T(z), mediante una bajada o mediante la última operación. Si T²(u)≡2 módulo 9, u es par, como se verifica separando las paridades de u y T(u). De aquí que una visita en dos pasos se obtenga con la bajada u/2 seguida del paso final. En tres pasos T(z) debe ser par. Si z es par se reduce al caso de dos pasos, si z>1 es impar se usa la bajada de dos pasos (3z+1)/4 y para z=1 basta T(1).

Para cuatro pasos se absorben de nuevo z par y z≡1 módulo 4. Si z≡3 módulo 4, escribir z=4u−1. Se tiene T²(z)=9u−1, que debe ser par. Si u≡1 módulo 4 se admite la bajada al vecino ⌊z/2⌋ y T⁴(z)=T³(⌊z/2⌋). En el caso restante z=16r+11 y T⁴(z)=27r+20.

Para cinco pasos, z par se reduce a la fila de cuatro pasos en z/2. Si z≡1 módulo 4 se vuelve al caso de tres pasos, con z=1 tratado directamente. Si z≡3 módulo 4, se requiere que T³(z) sea par. Esto deja z≡3 módulo 16 o bien z≡7 o 23 módulo 32. En el primer caso se baja al vecino ⌊z/2⌋, que vale 1 módulo 4, y T⁵(z)=T⁴(⌊z/2⌋). Las dos clases restantes dan las últimas filas de la tabla. Las cuatro vueltas se comprueban aplicando T.

En todos los casos absorbidos, la visita a un inicio anterior daría una intersección con su huella en fecha cero. [CuatroEnlace](CuatroEnlace.lean) y [CincoEnlace](CincoEnlace.lean) formalizan la exclusión y las dos equivalencias.

## Qué falta para el cierre

Añadimos al apoyo por huellas las cuatro filas y mantenemos el cruce entre las huellas originales de los dos lados. Esto equivale a añadir todas las visitas a inicios anteriores hasta H+5. Se mantiene la misma regla de cobertura, dos apoyos o un apoyo y cruce interno. En particular, el visitante no recibe cinco pasos suplementarios.

Para cualquier función H(k), Collatz equivale a exigir que en toda pareja pendiente de índice positivo cada lado aún sin apoyo alcance un inicio anterior en alguna fecha i≥H+6. Si se cumple, los dos lados llegan a 1 por inducción fuerte en k. Una visita usa un índice estrictamente menor, el cruce transmite la llegada y k=0 se comprueba directamente. La necesidad se obtiene pasando de 1 a 2=x₀ y usando la exclusión de las fechas anteriores. [InduccionEnlace](InduccionEnlace.lean) prueba los dos sentidos.

## Comparación por pareja

Se usan las parejas que quedaban [pendientes por huellas](INDUCCION_HUELLAS.md#comparación-por-índice) en 2ʰ≤k<2ʰ⁺¹. Las primeras dos columnas de visitas cuentan lados. Las tres siguientes cuentan índices. Un índice con visita puede requerir todavía una salida del otro lado.

| h | H | H+4 | H+5 | Parejas con visita nueva | Cubiertas ahora | Pendientes |
|---:|---:|---:|---:|---:|---:|---:|
| 12 | 12 | 24 | 24 | 48 | 48 | 557 |
| 16 | 16 | 122 | 302 | 423 | 423 | 6 004 |
| 20 | 24 | 871 | 1 973 | 2 843 | 2 832 | 49 795 |
| 21 | 24 | 1 719 | 3 932 | 5 651 | 5 640 | 99 797 |

El plazo 24 queda fijo en las dos últimas franjas. En h=20, las tres filas de H+5 aportan respectivamente 438, 737 y 798 lados. Para estudiar las conexiones dentro de la misma franja hay un filtro de peso adicional. [Prueba, controles y reproducción](PESO_INTERIOR.md#reproducción).
