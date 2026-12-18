# Ratón, Leonas, Cigarras y Vicuñas · Cada primera fecha de descenso desde la unidad

17 de diciembre de 2026 · C267, B258 y A257 · [Encuentro](FECHA_RED.md) · [Demora propia](FECHA_CONJUNTA.md) · [Certificado finito](evidencia_intervalo_red.txt)

## C267 · Intervalos sin huecos

T divide al par por dos y lleva al impar a (3x+1)/2 en positivos, incluso tras 1. En la franja 2^h≤p<N=2^(h+1) se cuenta una vez cada índice elegido p≡3 módulo 8. El lado de partida es x=81p+20, de código w=2p+1. La red completa tiene ambos lados 9k+2 y 81k+20 de índices 0≤k<N. A plazo j cada lado lee las hojas de todas las bajadas gratuitas P,D,R,V desde cada fecha de cero a j. Dos lados se enlazan por una hoja común. Para el código propio se toman las [marcas distinguidas](INDUCCION_IMPARES.md) de las hojas de x.

En las dos filas se exige que **x permanezca aislado hasta d−1 y en d tenga un enlace directo a un elegido de código inferior**. Así d es la primera fecha de descenso en la red, incluso admitiendo intermediarios arbitrarios. Las familias de distintas fechas son disjuntas.

| Alturas | Primera fecha d, cualquiera del intervalo | Mínimo propio igual a w hasta | Índices por fecha como mínimo |
|---|---|---|---:|
| h≥200000 | 1…⌊h/5⌋ | d | 2^(3h/100) |
| h suficientemente grande | 1…⌊h/700⌋ | ⌊6h/5⌋+c | 2^(h/5) |

En la segunda fila c≥0 es cualquier entero fijo. El umbral de altura puede depender de c y se toma común a todas las fechas de la fila. Por ejemplo, la segunda fila da al menos ⌊h/700⌋·2^(h/5) derechos con demora propia a ese plazo y descenso por la red hasta ⌊h/700⌋. Las dos filas no se suman. Se trata de cotas inferiores para familias construidas. No se calcula una distribución sobre la población completa ni se resuelve la llegada a 1.

Para d≥178 las filas se demostraron en [C265](FECHA_RED.md) y [C266](FECHA_CONJUNTA.md). Aquí se completan las otras 177 fechas mediante dos certificados sobre clases enteras. La prueba combina argumentos escritos y un cálculo finito exacto externo a Lean.

## B258 · Dos exclusiones finitas

### Cómo se certifica una clase entera

El [verificador](control_intervalo_red.py) escribe p=p₀+kn y cada estado como a+bn con n≥0 entero. Se parte de una hoja y se invierten primero todas las ramas gratuitas y después de cero al plazo dado pasos de T. Las ramas gratuitas inversas son 2z, (4z−1)/3 para z≡1 módulo 3, (3z+1)/2 para z impar y 2z+1 cuando F(z)≡3 módulo 4. Para T se usan 2z y (2z−1)/3 cuando z≡2 módulo 3. Se trabaja siempre por encima de 1. El verificador exige que las divisiones de pendientes sean exactas y que los módulos consultados dividan la pendiente.

Para N≤γp, cualquier origen A cumple A+1≤81γp. Tras invertir i pasos ordinarios de un presupuesto j, basta retener estados que puedan cumplir

    a+bn+1 ≤ (3/2)^(j−i)·81γ(p₀+kn).

Durante la inversión libre se usa i=0 pues los padres libres crecen. Se descarta por tamaño sólo si el término constante y la pendiente de la izquierda superan los de la derecha. La búsqueda libre termina pues cada inversión aumenta por un factor de al menos 4/3 tanto el valor menos uno como la pendiente. Para un posible origen de tipo m=9 u 81 se pide el resto 2 o 20 respectivamente y se descarta si ambos coeficientes bastan para alcanzar mγp, fuera del corte. Se omite el propio lado sólo por igualdad idéntica de sus dos coeficientes. Conservar ramas de más es admisible al excluir. Para acreditar un lector se exige la legalidad de todas sus ramas y que el índice sea menor para todo n admisible.

### Fechas de 1 a 21

Tomar M=3^60 y una clase p≡a módulo M por fecha, en el orden de la lista RESIDUOS del verificador. Se exige además

    ν₂(x+1)≥110,     F(x)≡3 módulo 4,     4096N≤4097p,

donde F(x)=3^r(x+1)/2^r y r=ν₂(x+1). Así la única hoja propia hasta d es s=54p+13. Se elige una referencia 0≤p₀<4k con ese resto, orden binario 110 y color 3, donde k=2^110 M. Todo p de las alturas consideradas que cumpla las condiciones es p₀+kn para algún n≥0. Sólo se consideran los n que conservan el color indicado en x.

La vertical inversa requiere F(a+bn)≡3 módulo 4. Se resuelve con la regla siguiente.

* Si b(81p₀+21)=(a+1)81k, el cociente (a+bn+1)/(81p+21) es constante. Por multiplicatividad de la parte impar con el signo (−1)^r módulo 4, el color de x fija el del estado. Es el mismo de la referencia.
* En las demás ramas el verificador exige antes de decidir que 2^(ν₂(a+1)+2) divida b. El color es entonces constante en toda la progresión.

Se invierte desde s con γ=4097/4096. En cada fecha d de la lista se certifica que ningún otro lado del corte puede leer s antes de d y que en d existe un lector derecho elegido inferior. En esta última prueba el origen a+bn satisface a<81p₀ y b≤81k, y el resto de su índice módulo 8 se conserva por 648 divisor de b. El control exige también el carácter elegido en la referencia.

Para la primera fila del enunciado usar la zona N−2^(h−12)≤p<N, que implica el corte pedido. Fijar orden 110 y color 3. Con la condición ternaria el período es 2^112 M<2^208. Hay al menos ⌊2^(h−220)⌋≥2^(3h/100) soluciones. Para la segunda fila usar [B254](PLAZOS_CONJUNTOS.md#b254--filtrar-ventanas-también-en-la-terminación) con el residuo pedido y t=108, en vez de residuo cero. La zona de longitud M·2^(h−108) cabe en la anterior y el paso sigue siendo impar. El presupuesto da r≥110 y conserva todos los márgenes para h suficientemente grande. Se construyen los índices en esa zona directamente, sin descontar una fracción de una muestra anterior.

### Fechas de 22 a 177

Imponer la misma clase que en [B256](FECHA_RED.md#la-clase-de-partida). Ahora R=d−3≥19, B=3 y hasta d−1=R+2 sólo hay dos hojas, s y t=T^R(x)/2. Esta descripción local se deduce de [las dos rachas](SEGUNDA_HOJA.md#las-lecturas-propias), sin la cota de longitud usada para el resto de C264. La exclusión de otros lectores de s por [B253](AISLAMIENTO_QUINTO.md#b253--el-obstáculo-entre-10-y-11) continúa siendo válida con su misma potencia ternaria.

Para t se toma p₀ mínimo no negativo de la clase y k su período 2^(R+21)3^Q. El término constante de t se evalúa en p₀ y su pendiente es 3^R·81k/2^(R+1). Se invierte hasta d−1 con γ=2. Aquí se permite incluso 2z+1 sin comprobar el color. En las 156 fechas, el conjunto de otros lectores posibles es vacío. Así queda probado el aislamiento para toda la clase. El enlace en d al elegido izquierdo de índice (9p−3)/16 es el de B256.

Para mantener las cotas de tamaño con R≥19, sean a=T^(R+17)x y Z=T^(R+21)x. Bastan

    3^(R+4)>2^(R+17),     3^(R+7)>2·2^(R+21).

Se comprueban en 19 y se conservan al aumentar R. Así a+1>x+1, lo que basta también para (8a−5)/9>s. Se tiene t>s y Z+1>2(x+1)=3(s+1). Esta última desigualdad es precisamente la que necesita [el borde de dos pasos](FECHA_CONJUNTA.md#el-borde-de-dos-pasos). No se usa aquí el factor 8 más fuerte de la estimación anterior. Los demás márgenes, el conteo por períodos y la construcción para el plazo largo no cambian.

[IntervaloRed](IntervaloRed.lean) comprueba las comparaciones afines, la identidad del cociente, el corte, los presupuestos cortos y las desigualdades de potencias. [FechaConjunta.presupuesto](FechaConjunta.lean) tiene como hipótesis inferior d≥22. [Axiomas](evidencia_lean_intervalo_red.txt). Quedan fuera de Lean la verificación de las ramas del programa y la deducción conjunta.

## A257 · Contraste por inversión entera

[Programa](control_intervalo_red.py) · [Resultados por fecha](evidencia_intervalo_red.txt) · [Inversión entera](control_segunda_hoja.py)

| Fechas | Estados de la inversión afín | Índices comprobados por enteros |
|---|---:|---:|
| 1…21 | 91329 | 84 |
| 22…177 | 239538 | 312 |

Se cuentan por separado los niveles ordinarios de la inversión. En las 21 primeras fechas se toman ambos extremos de la zona indicada en h=320 para órdenes 110 y 133. Se contrasta el primer lector por inversión de enteros y se confirma su primera lectura con el reloj de pares. Las columnas después del nombre de fila son fecha, estados, lectores inferiores certificados, tipo del lector seleccionado y número de controles. Para el segundo tramo se toman los dos extremos en altura cuatro unidades por encima de la longitud binaria del período. Se invierte t, se cruzan las cuatro hojas y se recorre la pareja del enlace. Las columnas dan fecha, estados, altura y número de controles.

Los 396 índices son un contraste de la aritmética y los bordes. La cobertura de todas las alturas se basa en la inversión afín y en los argumentos de conteo.

```sh
python3 -B control_intervalo_red.py --primera 1 --ultima 177 --altura-corta 320
```

Compilar IntervaloRed con Lean 4.32.2 según [la preparación aislada](CUATRO_INTERMEDIOS.md#reproducción).
