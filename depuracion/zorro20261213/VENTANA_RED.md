# Ratón, Leonas, Cigarras y Vicuñas · La primera salida de la componente

16 de diciembre de 2026 · C68, B59 y A58 · [Red](RED_HUELLAS.md) · [Prueba en Lean](VentanaRed.lean) · [Reproducción](DISTANCIAS_HUELLA.md#reproducción) · [Evidencia](evidencia_red.txt)

## Una condición para los supervivientes

Usamos T en enteros positivos, con T(a)=a/2 en pares y (3a+1)/2 en impares, sin parar en 1. Fijar k<L, H≥9 y un lado x de k, igual a 9k+2 u 81k+20. Escribir zⱼ=Tʲ(x). Los vértices auxiliares son todos los lados de índices 0≤l<L, con el mismo plazo H. Cada enlace de la [red](RED_HUELLAS.md) exige un terminal en común. El lado sobrevive si su componente carece de índice menor que k.

Supóngase que el lado sobrevive y se conoce una fecha n con

    2zₙ+1 < 9k+2.

Entonces hay una fecha H<i≤n que cumple simultáneamente lo siguiente.

1. En a=zᵢ₋₁ hay [novedad](TERMINALES_HUELLA.md#cuándo-un-paso-aporta-algo). En particular a es 11, 19, 23 o 27 módulo 32.
2. Ningún lado de ningún l<L visita zᵢ por T en 0…H.
3. Si a≡1 módulo 3 se tiene zᵢ≥9L+2. Si a≡2 módulo 3 se tiene 4a≥9L+2. Estas dos clases agotan las posibilidades.
4. Para 0≤d≤H−9 se cumple 8zᵢ₋d≥9L+2. Son **H−8 valores consecutivos**, contando zᵢ.

La hipótesis sobre n es relevante. No se ha demostrado que toda órbita alcance ese corte. La parte 2 vale también para H<9 cuando existe una primera salida como la de la prueba.

## Prueba

Por [pequeno](RedHuellas.lean) y el hecho de que 3 no divide zₙ, si todos sus terminales estuvieran dentro de la componente, habría un lado de índice menor en ella. En efecto, una salida desde zₙ llega a un valor b≡2 módulo 9 con b≤2zₙ+1 mediante bajadas y una última operación permitida. La [equivalencia de terminales](TerminalesHuella.lean) garantiza al menos una etiqueta común con b.

Elegir el menor i en que algún terminal de zᵢ queda fuera. Todos los de a estaban dentro, así que hay novedad. En particular a es impar. Como R baja de zᵢ a a, S(zᵢ) contiene S(a), conjunto no vacío. Cualquier visita ordinaria a zᵢ en plazo aportaría a la componente todos sus terminales a través de un terminal común. Esto contradice la elección de i. Es el lema [corte](VentanaRed.lean), que no presupone que la etiqueta nueva sea única.

Si a≡1 módulo 3, zᵢ es 2 módulo 9, luego él mismo sería un origen izquierdo de coste zᵢ. Si a≡2 módulo 3, zᵢ es 8 módulo 9. El [origen para la clase 8](ORIGENES_RESIDUOS.md#los-seis-residuos) da un b≡2 módulo 9 con 3b+4≤8zᵢ y llegada en a lo sumo nueve pasos. Como 2zᵢ=3a+1, se obtiene b≤4a. En ambos casos el coste del origen debe ser al menos 9L+2. Por último, un origen de coste ≤8zᵢ₋d puede visitar ese valor en nueve pasos y prolongarse otros d hasta zᵢ. De ahí la cuarta condición. Los lemas [barrera, intervalo y necesaria](VentanaRed.lean) prueban las desigualdades incluidas las igualdades de borde.

La [reducción de la primera salida](SALIDA_TERMINAL.md) permite [separar los falsos positivos](CONTROL_SUMIDEROS.md#qué-explica-los-falsos-positivos) según el sumidero y la fecha efectiva.

## Cuánto descartan las condiciones

Cada voto corresponde a un **lado** de una pareja pendiente al plazo indicado y sin descenso a través de índices ≤k. Fijamos 2ʰ≤k<L=2ʰ⁺¹. Se recorren todos sus zⱼ hasta el primer n del corte. La columna de altura exige una fecha i con a≡3 módulo 4 y las condiciones 3 y 4. La siguiente exige además novedad efectiva en esa misma fecha. Después se añade la ausencia de visitas de la condición 2. Se admite cualquier fecha válida antes del corte o en él. La última columna corresponde al cálculo independiente de la componente.

| h | H | Lados | Altura | Con novedad | Sin visita | Sobreviven |
|---|---:|---:|---:|---:|---:|---:|
| 12 | 12 | 607 | 604 | 599 | 506 | 477 |
| 12 | 17 | 370 | 367 | 364 | 294 | 282 |
| 16 | 16 | 6432 | 6409 | 6385 | 5318 | 5105 |
| 16 | 21 | 4284 | 4268 | 4255 | 3514 | 3397 |
| 20 | 24 | 52674 | 52497 | 52338 | 43338 | 41749 |
| 20 | 29 | 37014 | 36884 | 36773 | 30281 | 29286 |
| 21 | 25 | 97934 | 97675 | 97423 | 80721 | 78007 |
| 21 | 30 | 69143 | 68941 | 68772 | 56417 | 54664 |

En h=20 y 21 al plazo propio quedan 1589 y 2714 lados que cumplen las cuatro condiciones y sí descienden. La condición es necesaria y su recíproca falla. Un terminal puede pertenecer a la componente por una vía distinta de una visita ordinaria al valor que lo genera.

[ventanas_red.py](ventanas_red.py) comprueba el corte con enteros y exige hallarlo en el máximo de 1024 ensayado. Los máximos n en las cuatro franjas fueron 170, 222, 268 y 331 para los dos plazos de cada una. La novedad se prueba por diferencia de conjuntos en las fechas admitidas por la criba necesaria. [visitas_red.cpp](visitas_red.cpp) marca todas las visitas de los dos prefijos y se contrasta en h=12 por Python. Cada lado se coteja con su componente. Los [conteos](cruce_red_20261216.jsonl) y la [evidencia](evidencia_red.txt) son externos a Lean.
