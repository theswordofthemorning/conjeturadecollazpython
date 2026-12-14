# Tritonas y Vicuñas · Medir la copa en dos bases

[El nuevo orden](ORDEN.md) · [Prueba en Lean](Orden.lean) · [Control](control_precision.py) · [Salida](evidencia_precision.txt) · [Consultar en SQLite](VARIACIONES.md)

**Hay dos incógnitas distintas.** Una pregunta puede seguir pendiente para la demostración de Collatz aun cuando ya sepamos que debemos incluirla en la lista. Aquí medimos la fracción de clases donde las cifras leídas todavía no permiten decidir si la pregunta pertenece a esa lista.

En la unión de las dos filas físicas del [orden de Tritonas](ORDEN.md#dos-filas-en-la-misma-población), leer h≥11 cifras binarias y J≥9 ternarias deja una fracción indecisa exactamente igual a

    U(h,J) = 1280/(2187·2ʰ) + 3/(2·3ᴶ).

La fórmula mide esta selección concreta. No da una cota inferior para cualquier prueba de Collatz.

## La restricción que apareció al invertir

Se mantienen el mapa T, los relojes y P(x) del [orden](ORDEN.md). En S se tiene x≡8 mod 12. La valoración k=v₃(x+1) es al menos uno. Si x+1=3ᵏa, con 3∤a, llamemos M(x) a la condición

    2ᵏa ≡ 1 mod 3.

Es la condición de unidad de la [inversión de las parejas de Vicuñas](../revision20261210/PAREJAS_DE_CIMAS.md#el-retorno-se-invierte-en-base-tres-y-se-predice-en-base-dos) en la coordenada x. En aquella primera regla se requiere además k≥2 para que exista un predecesor físico. Al mirar los dos intercambios se obtiene el mismo requisito M en sus destinos.

- Para L=6 la entrada es x=64b+56 con 3∣b. En la salida y+1=9(b+1), de modo que 4(b+1)≡1 mod 3.
- Para L=7 se tiene y+1=3(9b+8). Así 2(9b+8)≡1 mod 3.
- Un paso impar común sustituye un factor dos por un tres en y+1. El valor de 2ᵏa se conserva. Por tanto también cumplen M los sucesores w y v de la prueba de orden.

En consecuencia, **todas las salidas de las dos filas cumplen M, incluso al entrar desde un x que no la cumple**.

## Una sola inducción

[Orden.seleccion](Orden.lean) prueba la equivalencia de Collatz con P(x) para los x de S siguientes.

1. Se mantienen todos los x fuera de las dos filas.
2. Dentro de ellas sólo se piden los x que cumplen simultáneamente M(x), ausencia de descenso de H₄ y v≡0 mod 4.

Se resuelven primero las entradas con M por inducción sobre el representante. Cada descenso llega a otra entrada con M y tamaño menor. Cuando v≡2 mod 4 hay fusión en dos pasos adicionales. Los demás casos están en la hipótesis. Para una entrada de las filas sin M se hace un intercambio. El destino ya pertenece a la parte demostrada, aunque el salto aumente de tamaño. Esto justifica cambiar de grupo sin suponer que se pueden mezclar los dos órdenes de descenso a voluntad.

En cada fila, fijados k y s, la unidad ternaria cumple M en la mitad de los casos. La fusión directa desde v se produce en la mitad porque la parte impar de y+1 recorre los dos restos impares módulo cuatro. Ambas decisiones son independientes dado k,s por congruencias de módulos coprimos. Por ello queda en la selección **97/314928 de la unión**. Dentro de todo S la proporción es 29/32+(3/32)·97/314928. Es una reducción de la lista de preguntas, sin conclusión individual sobre las restantes.

## Qué falta saber en un corte

Cada resto de x módulo 2ʰ·3ᴶ tiene igual peso dentro de su fila. A estas profundidades ya se decide el descenso de H₄. Entre las clases sin descenso pueden faltar las dos pruebas adicionales.

- La información binaria deja libre la fusión cuando s≥h−L−1. Esa cola tiene peso p=2^(L+1−h). En ella el descenso falla exactamente si k≥19−2L. La masa de esa condición ternaria es A=3^(2L−18).
- La información ternaria deja libre M cuando k≥J. Esa cola pesa q=3^(1−J). En ella siempre falla el descenso.
- Cuando se conoce una respuesta que descarta la clase, la otra puede quedar libre sin afectar la selección. Si falta sólo la fusión, todavía importa cuando M se cumple. Si falta sólo M, todavía importa cuando no hay fusión.

Para una fila de peso uno sea B la fracción sin descenso del [cuadro de órdenes](ORDEN.md#comprobación-del-orden-y-de-las-pérdidas). Las seis categorías disjuntas quedan así.

| Veredicto sobre la selección | Masa |
|---|---:|
| Desciende H₄ | 1−B |
| Se descarta por alguna prueba adicional | Resto hasta completar uno |
| Debe incluirse | (B−pA−q+pq)/4 |
| Falta sólo la base dos | p(A−q)/2 |
| Falta sólo la base tres | q(1−p)/2 |
| Faltan ambas | pq |

Para la tercera fila de la tabla se quitan de B las dos colas por inclusión y exclusión. En lo que queda se conocen las dos unidades y exactamente un cuarto entra en la lista. En las tres últimas filas hay prolongaciones con respuestas opuestas. Para obtenerlas se elige la primera cifra libre del cofactor impar, la primera unidad ternaria libre o las dos. Se puede imponer la valoración mínima compatible con las cifras vistas, y resolver las condiciones en las dos bases por el teorema chino. Todas admiten representantes positivos.

Al sumar las tres masas indecisas se cancelan los términos en pq y queda (pA+q)/2. Ponderar las filas con 2/3 y 1/3 da U(h,J). La población de la unión tiene 2^(h−7)·3ᴶ restos, por lo que quedan indecisos exactamente

    10·3^(J−7) + 3·2^(h−8).

En cada fila, el producto de pq por el tamaño 2^(h−L)·3^(J−1) es dos. Siempre hay **cuatro clases** en las que importan ambas bases. Su permanencia en el conteo no significa que un x positivo esté indeciso indefinidamente. Para cada x individual las dos valoraciones son finitas.

## Decidir qué leer después

Escribamos U=A₂+A₃ con los dos sumandos de la fórmula inicial. Agregar una cifra binaria gana A₂/2 y agregar una ternaria gana 2A₃/3. Cuando el coste elegido es una unidad por cifra, conviene abrir la base dos si 640·3ᴶ>2187·2ʰ. En los demás casos conviene la base tres. No hay empates, por el factor cinco. En cada base los beneficios sucesivos decrecen y son independientes de lo leído en la otra. Tomar cada vez el mayor beneficio restante minimiza U para cualquier presupuesto entero adicional. Desde (11,9) los primeros destinos son (12,9), (13,9), (13,10) y (14,10).

Con otro criterio, el tamaño del módulo M₀=2ʰ·3ᴶ, los dos sumandos cumplen

    A₂ A₃ = 640/(729 M₀),      U ≥ 16√10/(27√M₀).

Es la desigualdad entre media aritmética y geométrica. Este límite procede de los dos tests aritméticos concretos. La analogía de Omar motivó la medición. No se ha supuesto una ley física.

## Comprobación independiente

| h | J | Total | Descienden | Descartadas después | Se incluyen | Sólo falta 2 | Sólo falta 3 | Faltan ambas | Indecisas |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 11 | 9 | 314928 | 314540 | 233 | 41 | 88 | 22 | 4 | 114 |
| 12 | 9 | 629856 | 629080 | 512 | 126 | 88 | 46 | 4 | 138 |
| 11 | 10 | 944784 | 943620 | 725 | 145 | 268 | 22 | 4 | 294 |
| 12 | 10 | 1889568 | 1887240 | 1586 | 424 | 268 | 46 | 4 | 318 |

El número absoluto puede aumentar al dividir los restos. Las comparaciones de eficacia usan las fracciones. En el primer corte, 41 es el número de clases cuya inclusión está decidida. La fracción límite 97/314928 incorpora también las prolongaciones seleccionadas de las 114 clases indecisas.

[El control](control_precision.py) recorre todos los orígenes del primer corte y verifica prolongaciones de ambos signos para cada clase indecisa. Otro cálculo agrupa las capas de k y s y coteja las fórmulas con fracciones exactas en los 96 pares de profundidades de 11 a 22 y de 9 a 16. La equivalencia de la selección está formalizada en Lean. La fórmula de U, la distribución y el reparto del presupuesto son pruebas escritas.

```bash
python3 -B control_precision.py --bits 22 --ternarias 16
python3 -B consultar.py --precision --plazo 11 --ternarias 9
```

**Continuación.** El [intercambio de once pasos](RUPTURA.md) rompe la marca única. [Contar las hojas](HOJAS.md) permite reconocer cuándo el beneficio de una cifra depende de las ya leídas en la otra base.
