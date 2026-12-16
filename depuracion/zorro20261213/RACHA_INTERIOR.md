# Ratón, Leonas, Cigarras y Vicuñas · Primeras entradas en la racha de y

16 de diciembre de 2026 · [Racha inicial](RACHA_DERECHA.md) · [Dos relojes](VISITANTE_TRES.md) · [Umbrales en Lean](UmbralesRacha.lean) · [Inducción](CORTE_DERECHA.md) · [Evidencia](evidencia_racha_interior.txt)

**En la franja de altura 20, con 24 pasos por extremo, toda coincidencia dentro de la racha impar inicial de y proviene de una visita al mismo y en una fecha anterior del visitante, o coincide ya en el paso cero de y.** Esto vale para todos los índices positivos menores que 3 835 215. En ese índice se obtiene la primera excepción. Para la fecha s+2 se conocen [las tres familias de los bordes](SALIDA_RACHA.md#las-tres-familias).

## Fechas y significado de una entrada nueva

Para enteros positivos, T(n) es n/2 en pares y (3n+1)/2 en impares. Se continúa al pasar por 1. Sea k>0 y escribamos x=9k+2 e y=81k+20. Los visitantes A son los sitios xₗ=9l+2 con 0≤l≤k y los sitios yₗ=81l+20 con 0≤l<k. Incluir xₖ recoge la reunión directa de la pareja.

Poner s=v₂(y+1). Para 0≤i≤s los primeros i pasos de y parten de impares. Su llegada en i=s es par. Si Tʲ(A)=Tⁱ(y) con i≤s, se cumple j>i por [la comparación de alturas](PlazoDerecha.lean). Para d=j−i llamamos **nueva** a la igualdad que cumple

    T^(d+p)(A) ≠ Tᵖ(y)   para todo 0≤p<i.

Se compara el mismo A con el mismo d. Una visita de otro extremo o con otro desfase podría ocurrir antes. Si interesa el primer sitio del prefijo de y alcanzado por cualquier visitante, su coincidencia siempre cumple esta condición.

| Paso i de la entrada nueva | Condición sobre d | Condición sobre j |
|---|---:|---:|
| i=1 | d≥22 | j≥23 |
| i=2 | d≥28 | j≥30 |
| i≥3 | d≥29 | j≥i+29 |

Las dos primeras cotas se alcanzan. La tercera es una cota inferior. [EntradaRacha](EntradaRacha.lean) y [UmbralesRacha](UmbralesRacha.lean) lo demuestran sin restricciones de divisibilidad ternaria sobre k.

## Las cuatro familias

Para las filas indicadas, [la necesidad](FamiliasDesvio.lean) y [la construcción recíproca](LlegadasDesvio.lean) dan todas las parejas posibles. En cada fila, con t≥0, tomar

    k = r + M t,    l = a + 2ᵈ t,    A = yₗ.

| i | d | M | r | a | Restricción de t |
|---:|---:|---:|---:|---:|---|
| 1 | 22 | 4 782 969 | 3 835 215 | 3 363 195 | t par |
| 1 | 23 | 14 348 907 | 12 692 565 | 7 420 283 | t par |
| 2 | 28 | 387 420 489 | 712 891 | 493 947 | t≡0 módulo 4 |
| 2 | 28 | 387 420 489 | 206 198 978 | 142 870 907 | t≡1 módulo 4 |

La condición final exige i≤s, es decir k impar en la primera pareja de filas y k≡3 módulo 4 en la segunda. En todos los casos l<k. Para j≤24, si la igualdad no procede de i=0, se remonta al paso uno de una de las dos primeras filas. Sólo cabe avanzar un paso más en la primera fila. La [prueba de la franja](UmbralesRacha.lean) conserva A y obtiene T^(j−i)(A)=y para k<3 835 215.

## Prueba de las cotas

Basta clasificar d≤28. Sea y+1=2ⁱv. Entonces Tⁱ(y)+1=3ⁱv. Al invertir i pasos desde ese destino para la otra trayectoria se obtiene

    Tᵈ(A) + m = 3ʷ (81k+21),     1≤m≤2ʷ.

Se empieza en (w,m)=(0,1). Al retroceder un paso par el par cambia a (w+1,2m), y al retroceder uno impar cambia a (w,(2m+1)/3) si este último es entero. Para w>0, m≥2. El [control en Lean](MoldeFino.lean) conserva además las opciones siguientes para w de uno a cinco.

| w | m |
|---:|---|
| 1 | 2 |
| 2 | 3, 4 |
| 3 | 6, 8 |
| 4 | 11, 12, 16 |
| 5 | 15, 22, 24, 32 |

Para w=0 se tiene Tᵈ(A)=y. En adelante w>0. Poner C=21·3ʷ−m, N=w+4. Entonces Tᵈ(A)=C+3ᴺk, 20·3ʷ≤C y C+1≤21·3ʷ.

**Peso mínimo.** Sea W el número de entradas impares desde A en d pasos. Si W<N, [quitar la traslación](RachaDerecha.lean) produce b>0 con

    Tᵈ(b)=C,    W_d(b)=W,    A=b+2ᵈ·3^(N−W)k.

De 3ᵂ(b+1)≤2ᵈ(C+1) resulta 81k(b+1)≤21(A−b). Como A<81k se obtiene b<20. Entre estos b, hasta d=28, la única llegada ≥60 es T⁴(15)=80. Para w=1 se tiene C=61 y para w≥2, C≥180. Por tanto W≥N.

**Sufijo.** Cortar d=n+D de modo que los últimos D pasos tengan peso N. Al retirar ahora la traslación de ese sufijo se obtiene

    Tⁿ(A)=b+2ᴰk,    Tᴰ(b)=C,    W_D(b)=w+4,    81(b+1)≤21·2ᴰ.

Para U=W_n(A), los pasos pares no aumentan el sitio más uno y cada paso impar multiplica esa cantidad por 3/2. Por tanto 2^(U+D)<81·3ᵁ, ya que A+1≤81k. Además U+D≤28. [Estas dos cotas](PesoDesvio.lean) implican D≤14, U≥10 si D≥12 y U≥14 si D=14.

La [tabla certificada](TablaMolde.lean) recorre 8488 pares (D,b), admitiendo incluso b=0. Tras exigir el peso, el resto y las restricciones de m sólo quedan las alternativas siguientes.

- w=1, m=2 y D≥12. Si D=12, necesariamente b=1025. Se obtiene Tᵈ(A)=3y+1 y d≥22. Como y es impar cuando i≥1, hay igualdad ya en el paso uno.
- w=2, m=4, D=14 y b=4153 o 4155. Entonces Tᵈ(A)=9y+5 y d=28. El primer paso aún da valores distintos. Para i≥2, y≡3 módulo 4 y se obtiene igualdad en el paso dos.

Esto da la [clasificación](DesvioDerecha.lean) para cualquier longitud de la racha. En d=22 se fuerza n=10 con diez pasos impares, y en el segundo caso n=14 con catorce impares. Para d=23 en el primer caso se requiere n=11 y D=12. En efecto, con n≤10 sería 2²³<81·3¹⁰, imposible. [Si aparece un par](PasoPar.lean) en once pasos, se tiene 2¹¹(T¹¹(A)+1)≤3¹⁰(A+2), que da la misma contradicción.

En los tres bordes, 2ⁿ(b+1+2ᴰk)=3ⁿ(A+1). La igualdad excluye A=xₗ con l≤k por tamaño. Sustituir A=yₗ deja una ecuación lineal con coeficientes 2ᵈ y 3^(n+4), coprimos. Una solución por fila y la coprimalidad dan las progresiones de la tabla. La traslación verifica la llegada para todos sus términos.

## El sitio inicial

Para visitas desde índices estrictamente anteriores y ambos relojes entre cero y cuatro, existe contacto con y exactamente si k≡12 módulo 27. En k=27t+12 se tiene

    T⁴(yₗ)=y,    l=16t+7.

[InicioDerecha](InicioDerecha.lean) elimina las progresiones del visitante incompatibles por congruencia o tamaño en i=0. No hay visitante en tres pasos y en cuatro queda la fila (16,7,2187,992). [CuatroDerecha](CuatroDerecha.lean) excluye las otras fechas i=1,…,4. Para k=r+2ⁱu y llegada de y igual a au+b, una [fila](VISITANTE_TRES.md#los-dos-relojes) (q,s,A,B) requiere b≡B módulo mcd(a,A) y

    qa < 2ⁱA    o    qb+As < Ar+qB.

En efecto, sustituir Av+B=au+b en qv+s<k da esa disyunción. En las cuatro fechas positivas ninguna fila la cumple junto con la congruencia.

## Contraste por franjas

El [control en C++](racha_interior.cpp) fija H=24 en las dos franjas. En h=21 esto permite contrastar el borde con un índice fuera del rango de h=20. El plazo ⌊6h/5⌋ de h=21 sería 25.

| h | Coincidencias en la racha, incluido i=0 | Con T^(j−i)(A) distinto de y | Índices con primera fecha i=0 | Sin contacto ni reunión directa |
|---:|---:|---:|---:|---:|
| 20 | 513 113 | 0 | 176 446 | 107 762 |
| 21 | 1 025 776 | 2 | 352 864 | 214 975 |

Las dos primeras cuentas de cada fila se hacen por índice de origen del visitante, lado, i y j. Las dos últimas dan un voto por k. Las dos coincidencias de la segunda fila corresponden al mismo k=3 835 215 y al mismo A=272 418 815, en (i,j)=(1,23) y (2,24). La segunda prolonga la primera. Esta distinción es necesaria al interpretar la columna desfase_nuevo de la [evidencia](evidencia_racha_interior.txt).

## Reproducción

Desde esta carpeta, con D incluido en LEAN_PATH y los objetos de [RachaDerecha y PlazoDerecha](RACHA_DERECHA.md#reproducción) y de [las tres clases](TRES_CLASES_IZQUIERDA.md#reproducción) preparados, ejecutar

    lean --version
    for f in InicioDerecha CuatroDerecha MoldeFino TablaMolde PesoDesvio PasoPar DesvioDerecha FamiliasDesvio LlegadasDesvio EntradaRacha UmbralesRacha
    do
        lean -j1 -o "$D/$f.olean" "$f.lean" || exit 1
    done
    python3 -B control_racha_interior.py --bordes
    g++ -std=c++17 -O3 -Wall -Wextra -pedantic racha_interior.cpp -o "$D/interior"
    "$D/interior" 20 "$D/sitios20.txt"
    "$D/interior" 21 "$D/sitios21.txt"

[Python](control_racha_interior.py) reconstruye las opciones de m también desde w=6, resuelve las congruencias por inversas y comprueba los primeros ejemplos por preimágenes. C++ recupera la racha retrocediendo por la inversa impar desde cada visita y contrasta los mismos k con la unión creciente de prefijos. Se guardan las filas sin contacto y las que incluyen algún desfase que no procede del inicio. Las columnas citas_racha, primera_global, mod3 y tras_filtro usan i, mientras j_inicial usa j. La fila 25 de primera_global significa ausencia a 24.
