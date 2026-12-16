# Ratón, Leonas, Cigarras y Vicuñas · Cadenas de regresos derechos

16 de diciembre de 2026 · C85, B76 y A75 · [Enlaces internos](INTERNOS_Y.md) · [Conteo en la red](CONTROL_DERECHAS.md) · [Evidencia](evidencia_derechas.txt)

Usamos el primer regreso por T de yₙ=81n+20 a un xⱼ=9j+2, con las [doce progresiones](INTERNOS_Y.md#las-doce-progresiones). Cada paso lleva n a m si el destino es yₘ. Cada tipo i=2E+c tiene fecha t=E+6+c, D=2ᵗ, M=3ᴱ⁺³ y razón R=M/D. La longitud de una cadena cuenta regresos, su duración suma las fechas.

## Composición sin selección

**Cada palabra de q tipos se realiza en una sola clase módulo 2 elevado a la duración acumulada.** En efecto, si hasta cierto punto los extremos son u+Az y v+Bz con z≥0, 0≤u<A y B impar, para añadir una fila se exige v+Bz≡n₀ módulo D. Hay un único z₀ entre 0 y D−1. Entonces z=z₀+Dk, k≥0, y los extremos pasan a ser

    u+A z₀ + ADk,     m₀+M((v+Bz₀−n₀)/D) + MBk.

Se conserva que la primera base es menor que su paso y el segundo paso es impar. El cociente es no negativo porque n₀ es el menor representante de su clase. Partir de (z,z). Las palabras distintas de igual longitud son disjuntas por unicidad del primer regreso, de E=ν₃(4m+1) y de c=t−E−6.

Tomar un voto por n en cualquier bloque de 4096ᑫ índices consecutivos. Cada fila tiene peso 4096/D. Al sumar los productos de pesos se obtienen **189ᑫ inicios exactos** para q regresos de la tabla, sin exigir w. La multiplicación proviene de la progresión, sin hipótesis de independencia sobre órbitas seleccionadas.

## Corte por el mismo mínimo

Para una cadena de [apoyos perdidos](INTERNOS_Y.md#caminos-y-ciclos) fijar su mismo w, con H≥D(h) y H≥13. Denotar P(n)=108n+32, Q(n)=108n+27 y aᵢ=12·4ᶜ. Cada n→m cumple

    aᵢw < Q(n) < P(n) ≤ 54w−76,     8w < Q(m) < P(m) < 54w,
    D Q(m) = M P(n),                D P(m) < M·54w.

En efecto, n,m<⌊w/2⌋, se aplica la cota de cada fila en n y [2w≤27m+6](APOYO_OMITIDO.md#cota-desde-la-fecha-cero) en m. La última desigualdad usa P(m)=Q(m)+5 y 5D<76M en las doce filas. Así aᵢRᵢ<54. Se excluye i=11 y quedan 188 residuos de inicio en 4096.

Para i seguido de j, el intermedio m exige simultáneamente

    max(aᵢRᵢ, aⱼ, 8/Rⱼ) < min(54Rᵢ, 54, 54/Rⱼ).

En efecto, todos los términos de la izquierda son menores que P(m)/w y éste es menor que los tres de la derecha. Son las cinco comparaciones no triviales de [VentanaY.dos](VentanaY.lean). [ContarArcosY](ContarArcosY.lean) certifica que quedan **71 de 144 pares** y que sus pesos suman **20 476 de 2²⁴**. En particular i=1 puede ser sólo el último enlace.

La fracción cuenta los inicios de palabras que pasan las comparaciones. Para q=2s+b con b=0 o 1, agrupar pares disjuntos da la cota 20 476ˢ·188ᵇ en un bloque de 4096ᑫ, omitiendo los cortes entre pares. En la red de altura h cada índice de apoyo pertenece a una única componente. Si 12q≤h+1, se puede multiplicar esa cota por L/4096ᑫ para cubrir 0≤n<L. En bloques parciales se puede sumar por palabra el número exacto de términos u+Az<L. No se deduce una proporción condicional entre supervivientes.

## Por qué no basta el tamaño

**Hay cadenas aritméticas de cualquier longitud finita que pasan todas las cotas de Enlace de [VentanaY](VentanaY.lean) con un mismo w.** Usar sólo los tipos 4 y 6, de razones 243/256 y 729/512. Desde producto 1 usar la primera si el producto acumulado es ≥1 y la segunda en otro caso. Los productos parciales quedan en [243/256,729/512), ya que el producto de ambas razones es mayor que 1 y menor que 729/512.

Para cada palabra finita hay una progresión ilimitada de inicios N. El cociente de cada índice por N tiende al producto parcial respectivo, pues cada fila es afín de pendiente R. Tomar N suficientemente grande para que todos los cocientes estén entre 9/10 y 3/2. Con w=4N todos los índices son inferiores a ⌊w/2⌋, verifican w≤9n+2 y 2w≤27n+6. Incluso se puede elegir un código elegido w cercano a 4N, porque los y de índice 3 módulo 8 tienen separación 16 en código. Escoger la potencia de dos L con L≤w<2L.

Esto no impone que el último índice sea omitido ni que la componente tenga ese mínimo. Tampoco construye una órbita infinita. Se necesita otra condición para limitar las cadenas reales. La composición y la construcción son pruebas escritas. El [control](control_derechas.py) verifica los 144 pares por iteración directa y un ejemplo de longitud 128.
