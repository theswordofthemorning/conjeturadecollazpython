# Ratón, Leonas, Cigarras y Vicuñas · Sincronía de dos lados sin apoyo

16 de diciembre de 2026 · C53, B44 y A43 · [Inducción](INDUCCION_HUELLAS.md) · [Cuarto paso](ENTRADA_CUARTO.md) · [Evidencia](evidencia_sincronia_doble.txt)

## Resultado

Usar T(n)=n/2 en pares positivos y (3n+1)/2 en impares positivos, continuando tras 1. Escribir x=9k+2 e y=81k+20 para k≥2²⁰. El plazo H limita los prefijos con fechas 0…H, incluida la de salida. Se considera el [apoyo por huellas](HUELLAS_PREFIJO.md), con el mismo H para ambos lados y para los índices menores.

**Si los dos lados carecen de apoyo y Tⁱ(x)=Tʲ(y) con i,j≤min(H,400), entonces i=j.** Además x ha consumido exactamente dos impares más que y y la igualdad se mantiene en k+2ⁱt para todo t≥0. Si H≥⌊6⌊log₂ k⌋/5⌋, aquí se prueba que la fecha común es al menos 14. El [análisis de las dos fechas siguientes](QUINCE_DOBLE.md) eleva la cota a 15 y muestra que se alcanza.

El tope 400 se aplica a cada reloj por separado. Un cruce entre huellas puede usar cadenas de vecinos y quedar fuera del enunciado. La igualdad por traslación tampoco asegura que los índices trasladados conserven la falta de apoyo.

## Separación de potencias

Para k≥2²⁰, cualquier valor z del prefijo de un lado sin apoyo cumple 2(z+1)>x por el [corte de las huellas](HUELLAS_PREFIJO.md#corte-por-un-único-valor). Así z≥1 000 000. Se puede usar una cota holgada común a los dos prefijos.

Si a es uno de estos lados, z=Tⁱ(a) y p es el número de impares consumidos en los i pasos, se tiene

    3ᵖ(a+1) ≤ 2ⁱ(z+1),
    2ⁱ(3 000 000−p)z ≤ 3 000 000·3ᵖa.

La primera cota viene de [EntradaDirecta](EntradaDirecta.lean). Para la segunda, al dar un paso impar basta usar (M−p−1)(3z+1)≤3(M−p)z con M=3 000 000, consecuencia de 3z≥M. El paso par conserva la cota. Puesto que i≤400, resulta

    2ⁱ·2 999 000·(z+1) ≤ 3 000 000·3ᵖa.

Sea ahora z=Tⁱ(x)=Tʲ(y), con pesos p desde x y r desde y. Al acotar z+1 en ambos sentidos y usar 9x≤y+1 e y≤9(x+1), las cantidades

    a = 2ⁱ·3^(r+2),      b = 2ʲ·3ᵖ

cumplen 2999a≤3000b y 2999b≤3000a. Es importante que el corte se aplique en **los dos** prefijos.

Para 1≤d≤402, tomando L=⌊log₂ 3ᵈ⌋, se tiene

    3000·2ᴸ < 2999·3ᵈ,     3000·3ᵈ < 2999·2^(L+1).

Son 402 pares de comparaciones enteras en el núcleo de [SeparacionDoble](SeparacionDoble.lean). Al cancelar los factores comunes de a y b, si ambos exponentes sobrantes están en el mismo miembro, cualquier factor no trivial daría razón al menos dos. Si están en lados opuestos, las desigualdades para L separan las dos potencias. Sólo cabe i=j y p=r+2. El tope de los exponentes se deduce de p≤i y r≤j.

## Traslaciones y fecha trece

Si se desplaza el inicio por 2ⁱu, la paridad de los i pasos se conserva y el destino se desplaza por 3ᵖu. Al sumar 2ⁱt a k, x se desplaza por 9·2ⁱt e y por 81·2ⁱt. Los destinos se desplazan en la misma cantidad por p=r+2. [SincroniaDoble](SincroniaDoble.lean) formaliza la sincronía y la traslación.

Una reunión en una fecha común ≤13 implica una reunión en 13. Al proyectar al residuo b=k módulo 8192 se conserva la igualdad en la fecha 13, pues los dos desplazamientos se cancelan. La [criba izquierda](TRES_CLASES_IZQUIERDA.md) al plazo adaptativo requiere k≡21,63 módulo 64 o k≡303 módulo 512, o el índice excepcional 39 768 215. Este último no da igualdad en 13. Al aplicar T trece veces desde los dos lados de b, sólo quedan cinco residuos con igualdad entre los 272 de las tres progresiones.

Para cada uno, la tabla da un testigo directo. Escribir k=b+8192t. La cuarta columna es la fecha del visitante xₗ. En todos los casos l<k y T¹³(xₖ)=Tʲ(xₗ).

| b | Base de l | Coeficiente de t en l | j |
|---:|---:|---:|---:|
| 703 | 125 | 1458 | 1 |
| 1045 | 837 | 6561 | 0 |
| 1727 | 461 | 2187 | 0 |
| 4735 | 1264 | 2187 | 0 |
| 4799 | 854 | 1458 | 1 |

Para verificar cada fila basta evaluar en t=0 y comparar las pendientes por traslación, ya que el coeficiente de t en l es divisible por 2ʲ. Esto daría apoyo en x. [TreceDoble](TreceDoble.lean) comprueba en el núcleo que toda igualdad residual en 13 activa el [filtro de visitantes anteriores](VISITANTE_TRES.md), que ya es condición de exclusión. La tabla escrita expone una elección concreta de testigo por fila. El [análisis de la fecha 14](QUINCE_DOBLE.md#dos-fechas-y-tres-clases) permite excluirla también.

## Visitantes y cuarto paso

Suponer ahora que la pareja queda pendiente por huellas al plazo H≥⌊6⌊log₂ k⌋/5⌋. Si se visita un lado en alguna de sus fechas 0…13 desde un inicio anterior con reloj j≤min(H,400), se tiene apoyo por definición. Si el visitante es el otro lado de k, hay cruce y, al ser pendiente la pareja, faltarían ambos apoyos. Esto contradice la cota 14. Por tanto una visita desde cualquiera de los otros inicios de índice ≤k en estas condiciones fuerza el apoyo del lado visitado.

Para la [entrada de y en s+4](ENTRADA_CUARTO.md), con s la longitud de su racha impar inicial, el mismo resultado vale hasta j≤min(H,400), incluso sin exigir de antemano s+4≤13.

1. Toda entrada exige j≥5 y j≥2s+3. Por tanto s+4≤j≤H. Si el índice del visitante es menor, esto ya da apoyo.
2. Sólo falta el visitante xₖ. De nuevo habría cruce y faltarían los dos apoyos. Las tres progresiones de x y el índice excepcional dan 8∤(81k+21), luego s≤2. La visita sería a más tardar en seis pasos de y, contradicción.

[TempranaDoble](TempranaDoble.lean) certifica estos resultados. La extensión utiliza k≥2²⁰. Para los índices positivos menores se conserva el [resultado hasta j=24](ENTRADA_CUARTO.md#consecuencia-para-los-pendientes). Los visitantes con reloj posterior al prefijo del índice en estudio quedan fuera de esta reducción.

## Cruces entre los dobles

Se examinan todos los k de 2ʰ≤k<2ʰ⁺¹. Un doble es una pareja con ambos lados sin apoyo por huellas. Las tres primeras columnas de cantidades cuentan índices dobles, con reunión de prefijos directos y con cruce de huellas, respectivamente. Las fechas son las primeras reuniones directas. La franja 21 se mide a dos plazos, con los mismos índices.

| h | H | Dobles | Directa | Cruce | Primeras fechas comunes |
|---:|---:|---:|---:|---:|---|
| 20 | 24 | 47 | 2 | 6 | 18 y 20 |
| 21 | 24 | 94 | 2 | 6 | 22 y 23 |
| 21 | 25 | 75 | 2 | 7 | 22 y 23 |

Para h=20, k=1656661 da una igualdad en 18 con pesos 12 y 10, y k=1923157 da una en 20 con pesos 15 y 13. Para h=21, k=3667285 da una en 22 con pesos 15 y 13, y k=2605141 da una en 23 con pesos 17 y 15. Las fechas verifican la cota. El [primer caso en 15](QUINCE_DOBLE.md#la-progresión-restante) aparece en la franja 23.

## Plazo propio de la franja 21

Se juntan el apoyo por huellas y las [visitas hasta H+5](BORDE_HUELLAS.md). Las dos columnas de pendientes cuentan parejas antes y después de añadir estas visitas. Las demás cantidades cuentan lados aún sin apoyo ampliado de las parejas finales. Desde cada lado se toma la primera visita a un inicio de índice estrictamente menor. Si hay dos representaciones, se elige el índice menor. Se sigue desde el destino sólo si sigue siendo un lado pendiente en la misma franja. La longitud incluye la última visita y los pasos de T se suman a lo largo de la cadena.

| h | H | Por huellas | Hasta H+5 | Lados restantes | Longitud 1 | 2 | 3 | Mayor suma |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 20 | 24 | 52 627 | 49 795 | 49 830 | 49 503 | 323 | 4 | 268 |
| 21 | 24 | 105 437 | 99 797 | 99 880 | 99 227 | 650 | 3 | 325 |
| 21 | 25 | 97 859 | 93 767 | 93 839 | 93 232 | 604 | 3 | 325 |

En la franja 21, usar H=25 en lugar del control a 24 resuelve 7578 parejas más por huellas y 6030 más después de añadir las visitas. A H=25 sólo 607 lados se enlazan con otro pendiente interior y tres encadenan dos enlaces interiores. Los máximos se refieren a estas poblaciones. La [cota general de siete](OCHO_ENLACES.md) cuenta exclusivamente enlaces interiores y requiere una suma de pasos acotada.

## Reproducción

Con D externo en LEAN_PATH y los objetos previos de [huellas](INDUCCION_HUELLAS.md#reproducción), [peso interior](PESO_INTERIOR.md#reproducción) y [cuarto paso](ENTRADA_CUARTO.md#reproducción), ejecutar desde esta carpeta

    lean --version
    for f in SeparacionDoble SincroniaDoble TreceDoble TempranaDoble
    do
        lean -j1 -o "$D/$f.olean" "$f.lean" || exit 1
    done
    g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -Wconversion huellas.cpp -o "$D/huellas"
    "$D/huellas" 21 25 "$D/p21h25"
    python3 -B contraste_huellas.py 21 25 "$D/p21h25"
    python3 -B control_sincronia_doble.py "$D/p20" "$D/p21" "$D/p21h25" --cruce "$D/resultado"
    cmp "$D/resultado" cruce_sincronia_doble_20261216.jsonl

Las entradas p20 y p21 se conservan del [control a 24](evidencia_huellas.txt), con los mismos SHA-256. El [programa de control](control_sincronia_doble.py) comprueba las potencias, obtiene los testigos afines, recorre ambos prefijos de los dobles con relojes independientes, contrasta traslaciones, sigue las primeras visitas hasta un tope de 400 por lado y genera [nueve filas agregadas](cruce_sincronia_doble_20261216.jsonl). Si no hay primera visita en ese rango el control falla. Las cifras de ambas tablas provienen de programas externos a Lean.
