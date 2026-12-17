# Ratón, Leonas, Cigarras y Vicuñas · Excursiones por primeras marcas distintas

17 de diciembre de 2026 · C182, B173 y A172 · [Tiempo anterior](TIEMPO_TECHO.md) · [Dos pérdidas](ESPERA_MARCAS.md) · [Evidencia](evidencia_excursion_marcas.txt)

**Para cada entero X≥2^131072 hay más de X^(17/20) enteros distintos 1<m≤X cuya primera caída estricta ocurre antes de X^(43/200) pasos y que exigen superar X^(28/25) en cualquier camino a un menor.** Se permiten P, D, R y V en los dos sentidos y cualquier longitud. En particular el pico de la órbita ordinaria antes de su primera caída supera esa altura.

Usar T(a)=a/2 para a par y (3a+1)/2 para a impar en positivos, prolongado tras 1. La primera caída de m es la menor fecha j con Tʲ(m)<m. El resultado mejora la cantidad, el plazo y el umbral de la [construcción anterior](TIEMPO_TECHO.md) a la misma altura. Se demuestra aquí por escrito. La formalización de esta mejora es parcial. Los enlaces a Lean precisan qué desigualdades y pasos se han certificado. La llegada universal a 1 sigue abierta.

## Preparar un ascenso

Poner h=⌊log₂ X⌋≥131072, M=⌊X^(28/25)⌋, p=log₃ 2 y

    i=⌊3h/8⌋,    r=⌈p(i+4+3(h+1)/25)⌉,    a=⌊(h−i−3)/5⌋.

Tomar x en [2^(h−1),2ʰ). Sus h−1 primeras paridades recorren todas las palabras de esa longitud una vez. Componerlas en el orden de las fechas.

1. Un bloque de longitud i−12 y peso r−12. Fijar 21 unos en cada extremo y elegir los r−54 unos del centro entre sus i−54 lugares. Exigir que cada prefijo y sufijo no vacío del bloque tenga más de p veces su longitud en unos.
2. Doce unos seguidos. La entrada siguiente, de fecha i, será el primer evento exterior.
3. Los bits 01 en las fechas i e i+1.
4. Un bloque de longitud 5a con 2a unos en cualquier posición y los ceros restantes hasta completar las h−1 entradas.

Por 0,6309<p<0,631 se tiene 0,832i<r<0,833i+5. Así la fracción (r−54)/(i−54) está entre 4/5 y 833/1000. Las cifras salen de 3h/8−1<i≤3h/8 y de la definición de r.

### Al menos la mitad de los centros sirve

Bajo la ley uniforme de palabras del centro con peso fijo, la fracción de ceros es a lo sumo 1/5. Para j lugares iniciales, la cantidad Z de ceros cumple E 2^Z≤(6/5)^j, al expandir el producto de los unos más los indicadores de cero. La probabilidad de ceros en k lugares prescritos es a lo sumo (1/5)^k por extracción sin reemplazo.

Si falla un prefijo de longitud 21+j, entonces Z≥(1−p)(21+j)>(21+j)/3. La probabilidad es a lo sumo 2^(−7)(24/25)^j pues 2^(1/3)>5/4. Los 21 unos finales no pueden crear un fallo nuevo. Sumar sobre j y también desde el otro extremo da a lo sumo 50/128<1/2. Esta ley solo cuenta palabras.

## Del valor alto a un mínimo distinto

Escribir y=Tⁱ(x). Los prefijos del ascenso, incluidos los doce unos, cumplen la barrera inferior. Por [la corrección aditiva](DosParesFinales.lean),

    3^r x ≤ 2ⁱ y ≤ 3^r(x+i),      4X^(28/25) ≤ y < 96X^(28/25).

En efecto 16·2^(3(h+1)/25)≤3^r/2ⁱ<48·2^(3(h+1)/25), x>X/4 y x+i≤3X/2. Basta 2^(3/25)<4/3 para el extremo superior.

Durante los doce pasos impares se cumple y+1=(3/2)^12(T^(i−12)(x)+1). En particular T^(i−12)(x)<X^(28/25), pues 96·2^12<3^12. Por la barrera de sufijos del primer bloque, todos los valores anteriores son a lo sumo T^(i−12)(x). Las doce entradas siguientes son impares y por ello tampoco son eventos.

Ahora y≡−1 módulo 9 por los impares anteriores e y≡2 módulo 4 por los bits 01. Luego y=36u+26 y 24u+17=(2y−1)/3>M. Es el [primer evento exterior](DETECTOR_TECHO.md). Dos pasos después la órbita visita 27u+20.

Si dos orígenes tienen el mismo índice u, tienen el mismo y y el mismo peso r. Las cotas de 2ⁱ y implican que difieren a lo sumo en i. Cada índice aparece a lo sumo i+1 veces. A cada índice asignar el mínimo m de la componente bajo M. Se cumple 1<m≤x≤X. Índices distintos producen mínimos distintos. Todo camino de m a un menor supera M y por integridad supera X^(28/25). El mínimo tiene la misma primera marca, de modo que también visitará 27u+20.

[MarcaAscendente](MarcaAscendente.lean) certifica la anchura de la fibra, la cota de los valores previos, la detección, el paso al mínimo y la transferencia de la caída tras la marca común.

## Número de marcas

El número de mínimos distintos así obtenidos es al menos

    B = binom(i−54,r−54)·binom(5a,2a)/(2(i+1)).

Para 0<j<n, binom(n,j)≥2^(n H₂(j/n))/(n+1). El término j es máximo en la ley binomial de parámetro j/n por la razón de términos consecutivos. La desigualdad se sigue de que su probabilidad es al menos 1/(n+1). En el primer factor H₂ es decreciente por encima de 1/2. Las comparaciones enteras de [MargenesMarca](MargenesMarca.lean) dan

    H₂(833/1000)>0,6507,        H₂(2/5)>0,9709.

Con i−54≥3h/8−55 y 5a≥5h/8−7 se obtiene

    log₂ B > 0,850825h − 45 − 3 log₂(h+1) > 0,85h + 5.

En todo lo que sigue se usa log₂(h+1)≤h/7200. Para 2^(17+j)≤h<2^(18+j) basta 18+j≤18·2^j≤h/7200. El último margen para B se cumple desde h=131072 por 0,000825h>h/2400+50.

## Restar los mínimos demasiado pequeños

El valor final de x tras las h−1 entradas tiene peso acumulado r+1+2a. Por [la cota de fin de palabra](RetornoExcursion.lean),

    T^(h−1)(x) < 3^(r+2+2a) < 2^l,     l=⌈0,893h⌉.

Para la segunda desigualdad, log₂ 3<1,591 y 2a≤(2/5)(h−i). El logaritmo en base dos de la potencia de tres es menor que

    i+0,12h+0,6364(h−i)+10 ≤ 0,89275h+10 < 0,893h.

Para todo m≥2ˡ la cola común desde 27u+20 da una caída estricta. Por [la cota de mínimos pequeños](ESPERA_MARCAS.md), el total de m descartados es a lo sumo

    2(l+1)·2^(0,95l) + 2·4ˡ/M < 2^(0,85h).

En efecto l≤0,893h+1≤h y M≥2^(1,12h−1). Los dos términos quedan acotados por 4(h+1)·2^(0,84835h) y 16·2^(0,666h). La pérdida es pequeña porque ser mínimo bajo M impide toda caída que permanezca bajo M.

## Restar los que tardan demasiado en llegar

Tomar W=⌈28(h+1)/25⌉+3, de modo que 9(M+1)≤2·2^W y W≤1,12h+6. Poner n=2^(⌊43h/200⌋−1). Entonces

    n+W+h < 2n,       n−b(W) ≥ 2^(0,215h−3),      b(W)=3W²+W(W+1).

Basta W≤2h y 0,215h>2 log₂(h+1)+12. Si k de los mínimos tardan al menos n+W en su primer evento, por [la desigualdad de tramos disjuntos](ESPERA_MARCAS.md) se cumple

    k ≤ 6(W+1)·2^(0,95W)/(n−b(W)) < 2^(0,85h).

En la última comparación usar W≤1,12h+6 en el exponente y W+1≤2(h+1) en el factor inicial. El logaritmo del cociente es menor que 0,849h+15+log₂(h+1), y 0,001h>15+h/7200.

Si el primer evento de m ocurre en v<n+W, se visita 27u+20 en v+2. El valor final de x se reproduce desde m en la fecha v+h−1−i, inferior a 2n≤X^(43/200). Es menor que m para los mínimos conservados. La primera caída ocurre a más tardar en esa fecha.

Quedan más de (2⁵−2)·2^(0,85h)>X^(17/20) mínimos. Se han usado la cuenta escrita de palabras, las estimaciones de entropía y el ensamblaje escrito de los márgenes. Lean certifica las desigualdades finitas citadas, incluidos los comparadores de potencias enteras. No se ha formalizado en Lean el enunciado global de esta mejora.

## Control independiente

    python3 -B control_excursion_marcas.py --anchos 1024 8192 65536 131071 131072 131073 262144 --trayectorias 1024 1201 2048 4096

El [control](control_excursion_marcas.py) usa los binomiales enteros y redondeos conservadores en las pérdidas. En h=131072 el cociente entre lo conservado y la meta redondeada es al menos 2^76. Se incluyen las dos anchuras adyacentes. En h=1024 el ejemplo ordinario necesita dos bits extra al final y la estimación general por potencias de tres requiere tres. En h=8192 tampoco basta el margen de conteo. Estas pruebas de borde se conservan en la [evidencia](evidencia_excursion_marcas.txt). Las trayectorias directas verifican la construcción hasta la cola común. El conteo de grandes escalas se verifica por fórmulas, sin enumerar todos los orígenes.

La [optimización por regresos](CAIDA_MARCAS.md) mejora los exponentes para X suficientemente grande.
