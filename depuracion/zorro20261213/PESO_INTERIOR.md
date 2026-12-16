# Ratón, Leonas, Cigarras y Vicuñas · El peso de los enlaces interiores

16 de diciembre de 2026 · B40 y A39 · [Obligaciones de la inducción](BORDE_HUELLAS.md) · [Primeras cadenas observadas](INDUCCION_HUELLAS.md#enlaces-entre-pendientes)

## Enunciado

Sea T(n)=n/2 en pares y (3n+1)/2 en impares positivos. Los lados de un índice k son xₖ=9k+2 e yₖ=81k+20. Asignamos e=0 a x y e=2 a y, de modo que el coeficiente de k es 9·3ᵉ. Fijamos N≥2²⁰ y N≤m<k<2N. Un enlace interior es Tʲ(a)=b desde un lado de k hasta uno de m. Denotamos los tipos de a y b por e y f, y por p el número de impares entre a y Tʲ⁻¹(a).

**Para j≤400, la duración y los dos tipos determinan p de forma única.** Hay un entero r con

    p+e = r+f,       2ʲ⁻¹ < 3ʳ < 2ʲ.

Así r=⌊j log₃ 2⌋ y hace falta que 3ʳ supere 2ʲ⁻¹. No se exige que la visita sea primera ni que las parejas estén pendientes. Dentro de los 400 pasos, r se suma al componer enlaces porque los tipos intermedios se cancelan. Por ejemplo, 31 pasos admiten r=19 pero dos enlaces seguidos de 31 exigirían r=38 en 62 pasos y 3³⁸<2⁶¹.

Si H≥24 y falta apoyo por huellas, la [primera fecha posible](BORDE_HUELLAS.md) es al menos 28. La duración 28 queda excluida dentro de la franja, pues 3¹⁷<2²⁷ y 2²⁸<3¹⁸. Así, para un enlace interior desde ese lado se requieren **al menos 29 pasos**, sin imponer un máximo a esa conclusión.

## Cómo se controla el término aditivo

1. Todo iterado anterior a b alcanza en algún momento un valor 2 módulo 9 de tamaño ≥9·2²⁰+2. Ningún entero menor que 16 384 lo hace. Para probar esto se comprueban 0, 1 y 2 y, para cada inicio entre 3 y 16 383, se verifica que evita el objetivo hasta caer bajo su valor inicial en a lo sumo 105 pasos. La inducción fuerte cubre todo el futuro. El núcleo de Lean evalúa el árbol binario completo de los 16 384 casos en [PisoEnlace](PisoEnlace.lean).

2. Para todo enlace se tiene 3ᵖ(a+1)≤2ʲ(b+1) por [la cota de la trayectoria](EntradaDirecta.lean). En sentido opuesto, al mantenerse los iterados por encima o en 16 384, [MagnitudEnlace](MagnitudEnlace.lean) da

       (49152−p)·2ʲ·b ≤ 49152·3ᵖ·a.

   El paso par conserva la cota. Para un impar z con p impares ya contados se usa (49152−p−1)(3z+1)≤3(49152−p)z, consecuencia de 3z≥49152. Las restas en Lean se truncan en cero. Aquí p≤400.

3. Las desigualdades a+1≥3ᵉ(9k+1) y b+1<3ᶠ(9k+1) dan 3ᵖ⁺ᵉ<2ʲ·3ᶠ. Asimismo b≥3ᶠ·9N y a<3ᵉ·18N dan (49152−p)·2ʲ·3ᶠ<98304·3ᵖ⁺ᵉ. Los tiempos cero y uno se excluyen por tamaño y congruencias. Como 3²⁵³>2⁴⁰⁰, se obtiene p≤254. Con j≥2 la segunda desigualdad fuerza p+e>f.

4. Poner r=p+e−f. Para 0≤r≤252, si U es la menor potencia de dos estrictamente superior a 3ʳ, entonces 49152·3ʳ≤48898·U. Son 253 comparaciones enteras certificadas. Si 3ʳ≤2ʲ⁻¹, la desigualdad es estricta por paridad y U≤2ʲ⁻¹. Esto contradice 48898·2ʲ<98304·3ʳ. La unicidad se sigue de que dos potencias de tres distintas no caben en ese intervalo.

[PesoEnlace](PesoEnlace.lean) · [FranjaEnlace](FranjaEnlace.lean) · [EnlaceInterior](EnlaceInterior.lean) · [SumarEnlace](SumarEnlace.lean)

## Diez enlaces como máximo

En una cadena de índices estrictamente decrecientes en [N,2N), el destino de cada enlace es el valor de partida del siguiente. Exigimos al menos 28 pasos por enlace y **a lo sumo 400 pasos en total**. Este último límite es común a la cadena.

Para una duración j≥28 y su entero r, el valor 7j−11r es al menos 3. En efecto, 3ʳ<2ʲ implica 3¹¹ʳ<2048ʲ. Si 3ᵈ·2048ʲ<2187ʲ, se deduce d+11r<7j. Esta comparación vale para (d,j)=(1,28),(2,34),(3,51) y se mantiene al aumentar j. Para 28≤j<34 el valor 2 queda excluido módulo 11. La igualdad 7j−11r=3 sólo permite j=35 o 46.

Para n enlaces con duración total J y peso ajustado total R se tiene

    28n ≤ J ≤ 400,    11R+3n ≤ 7J,    2ᴶ < 2·3ᴿ.

Si n≥10, basta probar para J entre 280 y 400 la condición 2ᴶ<2·3^⌊(7J−30)/11⌋. Sólo queda J=394, que obliga a R=248 y n=10. Hay igualdad en los diez tramos, por lo que seis son de 35 pasos y cuatro de 46. [CosteEnlace](CosteEnlace.lean) comprueba las desigualdades y [CadenaEnlace](CadenaEnlace.lean) la inducción sobre la cadena.

## Un ejemplo que alcanza diez

[DiezEnlaces](DiezEnlaces.lean) certifica once índices de altura 398 y las diez primeras visitas consecutivas de x a x. Para reproducirlos, usar 1 para los impares y 0 para los pares y concatenar los siguientes bloques.

- Seis veces 21 unos, un cero, un uno y doce ceros.
- Cuatro veces 28 unos, cinco ceros, un uno y doce ceros.

La palabra contiene 394 bits y 248 unos. Cada nuevo bit se impone añadiendo, si hace falta, 2ⁱ al inicio después de i bits ya fijados. Esto preserva los i bits y suma 3ᵖ al valor actual, invirtiendo su paridad. Si x es el residuo obtenido, elegir

    k₀ = 31·2³⁹⁴ + ((x−2)·9⁻¹ mod 2³⁹⁴).

Se comprueban los diez destinos y la ausencia de cualquier inicio de índice menor antes de cada fecha indicada. **El ejemplo acredita la cota óptima para primeras visitas en general.** En altura 398 el plazo de la inducción supera incluso 394. Los lados del ejemplo tienen apoyo. Con duración mínima ⌊6h/5⌋+4, aplicable a los lados sin apoyo, [la cota baja a ocho](NUEVE_ENLACES.md). Sigue abierta la longitud máxima para cadenas de lados sin apoyo.

## Sobre las franjas medidas

Se usan los lados sin apoyo de las parejas [pendientes por huellas](INDUCCION_HUELLAS.md#comparación-por-índice), antes de incorporar H+4 y H+5. Se toma la primera visita a un inicio anterior, eligiendo el menor índice posible. La columna de peso comprueba la desigualdad en los dos extremos con el número real de impares, incluso si el destino cae debajo de la franja.

| h | H | Lados | Peso admisible | Destino en la franja | Ambas condiciones | Rango de pasos interiores |
|---:|---:|---:|---:|---:|---:|---|
| 12 | 12 | 607 | 271 | 161 | 161 | 16…124 |
| 16 | 16 | 6 432 | 2 947 | 1 745 | 1 745 | 20…176 |
| 20 | 24 | 52 674 | 23 367 | 13 705 | 13 705 | 29…237 |
| 21 | 24 | 105 531 | 46 633 | 27 462 | 27 462 | 29…246 |

Las dos primeras franjas están fuera de la hipótesis N≥2²⁰. En h=20, de los 13 705 enlaces interiores sólo 379 terminan en otro lado pendiente de la misma franja. Hay 73 inicios con dos enlaces interiores seguidos y ninguno con tres. Las cuatro cadenas de tres enlaces documentadas antes terminan con un salto fuera de la franja. En h=21 hay 131 inicios con dos enlaces interiores. El peso admisible por sí solo no prueba la existencia de una visita.

## Reproducción

Desde esta carpeta con D en LEAN_PATH, los objetos y los archivos p12, p16, p20 y p21 de la [comparación de huellas](INDUCCION_HUELLAS.md#reproducción), ejecutar

    lean --version
    for f in CuatroEnlace CincoEnlace InduccionEnlace PisoEnlace MagnitudEnlace PesoEnlace FranjaEnlace EnlaceInterior SumarEnlace CosteEnlace CadenaEnlace DiezEnlaces
    do
        lean -j1 -o "$D/$f.olean" "$f.lean" || exit 1
    done
    python3 -B control_enlaces.py --tope 400 --caso 12 12 "$D/p12" \
        --caso 16 16 "$D/p16" --caso 20 24 "$D/p20" --caso 21 24 "$D/p21" \
        --cruce "$D/enlaces.jsonl"
    cmp "$D/enlaces.jsonl" cruce_enlaces_20261216.jsonl

[El control entero](control_enlaces.py) reconstruye el ejemplo, verifica el piso y los huecos entre potencias, y compone por programación dinámica los pesos admitidos. Contrasta las fórmulas de H+4 y H+5 con los destinos de la órbita y compara las dos poblaciones en [los cruces](cruce_enlaces_20261216.jsonl). [Evidencia y axiomas](evidencia_enlaces.txt).
