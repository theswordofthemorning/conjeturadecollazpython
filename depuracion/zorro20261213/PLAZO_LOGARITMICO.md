# Tritonas · Adelantos y empates con plazo individual

14 de diciembre de 2026 · [Empates](EMPATES.md) · [Lean](PlazoLogaritmico.lean) · [Control](control_logaritmo.py) · [Recorrido](RECORRIDO.md)

Los adelantos y empates admiten juntos un plazo que depende de cada pareja. Se puede avanzar hasta la primera llegada a 1 de cualquier miembro, incluida esa fecha. Con un tope finito para cada x, la selección siempre es decidible. Si el tope alcanza ⌊log₂ x⌋, el conjunto de preguntas hasta X es O(X^(29/30) log X).

Como antes, T divide al par por dos y lleva el impar a (3n+1)/2 en los positivos, aun después de 1. S es la clase 8 módulo 12. Acuerdo(x) significa que x y 3x+2 tienen el mismo comportamiento de llegada a 1.

## Qué se compara

Para x∈S y una fecha h, hay una mejora si la pareja

    (Tʰx, Tʰ(3x+2))

coincide en cualquier orden con (Tʲz,Tʲ(3z+2)) para algún z>0 con 3∣z+1 y

    j<h,    o bien    j=h y z<x.

En particular, puede haber un empate con pesos diferentes. El primer ejemplo de ese tipo en el [conteo logarítmico](evidencia_logaritmo.txt) está en x=416. Para cada t≥0,

    x = 416+6912t,   z = 44+768t.

En ocho pasos ambas parejas alcanzan (5+81t,44+729t). Los pesos son (1,2) y (3,4). En todos estos x se puede prolongar el empate hasta ⌊log₂ x⌋. Véanse `familia` y `prolongar` en [Lean](PlazoLogaritmico.lean).

## Por qué se puede cambiar de plazo

Elegir una función H sobre S con la siguiente propiedad. Si un lado llega a 1 en una fecha t, se tiene H(x)≤t. Entonces Collatz equivale a exigir Acuerdo(x) sólo para los x de S sin mejora en H(x).

**Prueba.** Supóngase un desacuerdo y elíjase el menor par (t,x) en orden lexicográfico entre los desacuerdos con x positivo y 3∣x+1, donde t es una fecha de llegada del lado convergente. Si x es impar, x≥5 y un paso lleva la pareja a (z,3z+2) con z=(3x+1)/2 y 3∣z+1. El desacuerdo se conserva y la fecha disminuye. Si x es 2 módulo cuatro, hay fusión en dos pasos. Así x∈S.

La hipótesis obliga a una mejora. Como t≥H(x), el miembro correspondiente de la nueva pareja llega a 1 en

    t' = j+t−H(x).

El otro sigue sin llegar. Si j<H(x) se contradice la minimalidad de t. Si empatan se contradice la de x. Por tanto se tiene el acuerdo en S, suficiente por [la reducción inicial](ULTIMO_INTERCAMBIO.md#de-una-sola-implicación-a-collatz). La necesidad bajo Collatz es inmediata. El teorema `porLlegada` formaliza esta prueba.

La condición de fecha se satisface para **H(x)=⌊log₂ x⌋** porque n≤2·T(n) y, al iterar, Tᵗn=1 implica n≤2ᵗ. También vale cuando x es potencia de dos y la llegada ocurre exactamente en el corte. No se exige que los sitios en el corte excedan 2. El caso de [las potencias de dos](POTENCIAS.md) admite un criterio inverso por las colas que llegan a 1.

Para cualquier función K de valores naturales se puede usar el menor entre K(x) y la primera fecha en que aparece 1 en algún lado, tomando K(x) si nada aparece antes. El cálculo es finito. La función `corte` y los teoremas `antes`, `acotado` y `limitado` verifican esta elección. Una mejora en h sigue siéndolo en h+i al aumentar también j en i. Por consiguiente, al ampliar K se conserva o reduce el conjunto de preguntas.

## Cuántas preguntas pueden quedar

Si K(x)≥⌊log₂ x⌋, el corte efectivo también alcanza esa fecha. Toda pareja que queda es primera de su [firma en el bloque](EMPATES.md#la-selección-decidible) a plazo H=⌊log₂ x⌋. De lo contrario se tendría un empate con una menor que se prolonga hasta el corte. Es `reserva` en Lean.

En la banda 2ᴴ≤x<2^(H+1), todos los x pertenecen al primer bloque de longitud 3·2ᴴ. Con d=H−2 el número que queda es a lo sumo [N_d](EMPATES.md#cuántas-firmas-quedan), y por tanto a lo sumo 2²⁷(d+1)·2^(29d/30). Para S basta empezar en H=3. Al sumar las bandas hasta X≥1 se obtiene de nuevo la cota 2²⁹(1+log₂ X)X^(29/30). La deducción de la cota de cardinalidad es escrita.

## Recuento físico

Se recorren los x de S en cada banda, sin ponderación. Las dos columnas finales usan los topes H y H+4 respectivamente. Los adelantos y empates se clasifican en el primer corte. Si hay varios enlaces se prefiere el de menor j.

| H | Población | Adelantos | Empates sin adelanto | Quedan con H | Quedan con H+4 |
|---:|---:|---:|---:|---:|---:|
| 6 | 5 | 0 | 0 | 5 | 4 |
| 7 | 11 | 2 | 0 | 9 | 7 |
| 8 | 21 | 3 | 1 | 17 | 11 |
| 12 | 341 | 134 | 4 | 203 | 146 |
| 14 | 1365 | 670 | 7 | 688 | 504 |
| 16 | 5461 | 3121 | 31 | 2309 | 1713 |
| 17 | 10923 | 6599 | 71 | 4253 | 3196 |

Para un corte físico (a,b) se generan los antecesores w de a en j pasos. Las ramas de un sitio v son 2v y, sólo si v≡2 módulo tres, (2v−1)/3. Se prueban w=z y w=3z+2, con la condición ternaria sobre z y la comprobación hacia delante del otro miembro. El contraste independiente hasta el tope nueve enumera directamente todos los z candidatos usando 3z+2≤2ʲ max(a,b). En el segundo corte sólo hay que revisar las parejas que pasaron el primero.

Estas cifras cuentan enteros de bandas concretas. En [la tabla de firmas](EMPATES.md#qué-se-gana-al-permitir-adelantos) se fijaba H y se tomaba densidad natural en todo S. Aquí se permiten además testigos aislados y encuentros en el ciclo. Las preguntas conservadas siguen abiertas en general.

## Comprobaciones

Después de [compilar Empates](EMPATES.md#comprobaciones) con el mismo `LEAN_PATH`,

```bash
set -eo pipefail
lean -R .. -o "$LEAN_PATH/PlazoLogaritmico.olean" PlazoLogaritmico.lean
python3 -B control_logaritmo.py --hasta 17 --extra 4 --contraste 9 | diff -u evidencia_logaritmo.txt -
```

Lean 4.32.2. Las consultas de axiomas utilizan en conjunto sólo propext, Classical.choice y Quot.sound. [Evidencia completa](evidencia_logaritmo.txt).
