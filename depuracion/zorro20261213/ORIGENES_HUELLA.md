# Ratón, Leonas, Cigarras y Vicuñas · El coste de llegar por huellas

16 de diciembre de 2026 · C62, B53 y A52 · [Llegada por T](ORIGENES_RESIDUOS.md) · [Reglas de la huella](HUELLAS_PREFIJO.md#cadenas-decrecientes) · [Evidencia](evidencia_origenes.txt)

## Dos pasos de diferencia

Para enteros positivos se usa T(a)=a/2 en pares y (3a+1)/2 en impares, continuando después de 1. Sean xₗ=9l+2 e yₗ=81l+20 para l≥0 entero. Fijamos m positivo coprimo con 3 y J≥0 entero. El coste H(J,m) es el menor xₗ tal que la **huella del visitante** desde xₗ o yₗ a plazo J contiene m. Se cobra el lado izquierdo incluso al usar el derecho. Sea B(J) el supremo de H(J,m)/m sobre estos m.

| J | 0 a 4 | 5 | 6 | 7 o más |
|---|---:|---:|---:|---:|
| B(J) exacto | 64/3 | 128/9 | 256/27 | 8 |

El mismo cuadro vale exigiendo que después del prefijo de T sólo se hagan bajadas, sin salida final. En particular **bastan siete pasos para el factor 8**. En la [llegada ordinaria](ORIGENES_RESIDUOS.md#resultado-y-uso) se necesitan nueve.

Para aplicar el resultado a la [búsqueda por ventanas](RETORNO_VENTANAS.md), si desde m sólo faltan bajadas y una salida opcional hasta el objetivo, B(J)m<xₖ garantiza apoyo con l<k. Es el caso i=0 del sufijo. En general, tras una bajada no se pueden reanudar los pasos ordinarios. Si i>0 se puede utilizar la regla ordinaria con el tiempo restante. Tampoco se exige aquí el mero cruce de dos huellas, que permitiría cambiar el punto de encuentro.

## Una bajada por dos pasos

Para m≡4 módulo 9 ponemos a=(4m−1)/3. Se tiene a>1, a≡1 módulo 4 y 3a+1=4m. La bajada D lleva de a a m sin gastar reloj, mientras que T pasa por 2m. El residuo de a módulo 9 es 2, 5 u 8. Para las demás clases de m se toma a=m.

Con cero pasos bastan las duplicaciones inversas que dan residuo 2 módulo 9, seguidas en sentido directo por sus bajadas P y por D cuando procede. El coste es a lo sumo 16a≤64m/3. Para J=4+n se aplica a la clase 8 la [inversión de n impares](ORIGENES_RESIDUOS.md#los-seis-residuos). Las otras ramas cuestan a lo sumo 8m. El coste construido b satisface

    b ≤ 8m    o    3ⁿ⁺¹ b ≤ 64·2ⁿ m.

Para n=3 basta la primera cota. [SieteHuella](SieteHuella.lean) prueba la garantía conservando cualquier continuación de bajadas y una salida desde m. Sólo hace falta un extremo izquierdo.

## El 88 para cualquier plazo

El índice 78 da x₇₈=704=8·88 y tres bajadas P. El valor 88 es par y congruente con 1 módulo 3. Por las [reglas inversas](InversaHuellas.lean) ninguna salida terminal distinta de la identidad puede producirlo.

[OchoHuella](OchoHuella.lean) descarta los 156 extremos de índice menor que 78 para **todo** J. Se verifican sus pasos de T hasta entrar en 1 o 2 en a lo sumo 108 pasos. En cada valor se comprueban todas las bajadas con un filtro débil para V. Si V va de 2b+1 a b, se necesita F(b)≡3 módulo 4, con F(b)=3ʳv cuando b+1=2ʳv y v es impar. Esto excluye b≡0 módulo 4 y b≡5 módulo 8. Las demás V se conceden aun cuando sean ilegales. Se detiene una rama al bajar de 88. Al agotar las 17 bajadas de la comprobación también se exige estar por debajo de 88. Así ninguna rama puede quedar pendiente por el límite de cálculo.

Esta prueba usa una base distinta de la de coste ordinario 200 para 25. En efecto, se llega a 25 desde y₁=101 por D, P y R a través de 76 y 38 sin consumir reloj.

La [proyección a 88](FAMILIA_OCHO.md) extiende este límite a una familia infinita para cada plazo fijo.

## La familia de 3280

Sea m=3280+6¹⁸t para t≥0 entero. Para n=0,1,2 el coste exacto a plazo J=4+n es

    Aₙ+Bₙt = 16·(2ⁿ⁺¹(2m+1)/3ⁿ⁺¹ − 1).

Aquí Aₙ=16·(2ⁿ⁺¹·3^(7−n)−1) y Bₙ=64·2ⁿ·6¹⁸/3ⁿ⁺¹. Los tres términos constantes son 69968, 46640 y 31088. Desde ese origen izquierdo se hacen cuatro pasos pares y n impares para llegar a (4m−1)/3 y se concluye por D. Cuando n=0 los cuatro pasos pueden ser bajadas P, lo que prueba la misma igualdad a plazos 0 a 3 por monotonía.

**Exclusión de costes menores.** Si xₗ<Aₙ+Bₙt entonces 3xₗ≤64m. Desde cualquiera de los dos lados a, en j≤6 pasos el valor z=Tʲ(a) cumple

    64(z+1) ≤ 729(a+1) ≤ 729(192m+3),    z ≤ 2200m.

La primera comparación usa [VentanasHuella.techo y ampliar](VentanasHuella.lean). Todas las bajadas siguientes están acotadas por el mismo techo. Como m es par y m≡1 módulo 3, la última salida sólo puede ser la identidad.

Se invierten las bajadas sobre pares (r,s) que representan r+st, desde (3280,6¹⁸). En cada fila se verifica 24∣s.

| Inversa | Condición usada | Par generado |
|---|---|---|
| P | siempre | (2r,2s) |
| D | r≡1 módulo 3 | ((4r−1)/3,4s/3) |
| R | r impar | ((3r+1)/2,3s/2) |
| V | r≢0 módulo 4 y r≢5 módulo 8 | (2r+1,2s) |

Se acepta la omisión de una fila sólo si r>2200·3280 y s≥2200·6¹⁸. Se conservan los múltiplos de 3 en el cierre. El [árbol de 623 filas](TablaOrigenes.lean) incluye la semilla y satisface cada obligación de cierre. Para los tres plazos y cada fila se aplica la [inversión de T](CincoOrigenes.lean) con la cota Aₙ+Bₙt para la izquierda y 9(Aₙ+Bₙt)+2 para la derecha.

[CortosHuella](CortosHuella.lean) deduce la exclusión, la igualdad y el acceso con reloj cero. El núcleo de Lean verifica la tabla mediante `decide +kernel`. El generador Python queda fuera de la base de confianza de estas pruebas. Al tender t a infinito se obtienen los tres primeros factores del cuadro. El supremo es un argumento escrito a partir de las identidades enteras formales.

## Contraste y reproducción

Se cuentan una vez los 2187 objetivos 1≤m≤3280 coprimos con 3. La columna T exige un origen ordinario de coste ≤8m y la columna huella permite todas las operaciones legales del visitante. Cada columna incluye ambos lados, con fechas de 0 a J.

| J | T | Huella |
|---|---:|---:|
| 0 | 365 | 2102 |
| 1 | 851 | 2135 |
| 2 | 1377 | 2154 |
| 3 | 1917 | 2176 |
| 4 | 2097 | 2182 |
| 5 | 2157 | 2185 |
| 6 | 2179 | 2186 |
| 7 | 2184 | 2187 |
| 8 | 2186 | 2187 |
| 9 y 10, por plazo | 2187 | 2187 |

El [control](control_origenes.py) enumera hacia delante hasta xₗ≤32·3280 para T y 3xₗ≤64·3280 para huellas. Los topes son suficientes por las construcciones y, para T en J<5, por a≤2ʲm. Se cotejan todos los costes ordinarios con la inversión desde cada objetivo. Se usan las [huellas literales](contraste_huellas.py), se comprueban los caminos construidos y se contrastan las familias. Para reproducir los [once cruces](cruce_origenes_20261216.jsonl) desde esta carpeta se puede ejecutar

    D=$(mktemp -d)
    python3 -B origenes_residuos.py comprobar
    python3 -B origenes_residuos.py origen --objetivo 3280 --plazo 6
    python3 -B control_origenes.py 3280 "$D/cruce"
    cmp "$D/cruce" cruce_origenes_20261216.jsonl

Con las dependencias de [Dos ventanas](RETORNO_VENTANAS.md) en LEAN_PATH, se pueden compilar ambas fichas en este orden.

    export LEAN_PATH="$D:$LEAN_PATH"
    lean --version
    for n in NueveOrigenes CincoOrigenes VeinticincoOrigenes OrigenesEstables OchoHuella SieteHuella TablaOrigenes CortosHuella
    do
        lean -j1 -o "$D/$n.olean" "$n.lean" || exit 1
    done

La [evidencia](evidencia_origenes.txt) guarda versiones, axiomas, medidas y SHA-256. Los controles finitos no demuestran la convergencia ni acotan la cantidad de pendientes. Queda estudiar qué puntos y qué tiempos restantes son realizables cuando los dos relojes originales valen ⌊6h/5⌋.
