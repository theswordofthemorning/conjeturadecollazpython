# Ratón, Leonas y Cigarras · Reunir los dos primeros por saltos indirectos

15 de diciembre de 2026 · [Pregunta directa](CONSULTAS_NUEVE.md) · [Todos los saltos](SALTOS_SIMULTANEOS.md) · [Lean](EsperaRama.lean) · [Evidencia](evidencia_espera_rama.txt)

En positivos T divide al par por dos y lleva el impar a (3n+1)/2. Se continúa tras 1. Escribir u∼v si dos iterados con relojes propios coinciden. Para R(x)=9x+2 y una raíz positiva x poner yᵢ=Rⁱ(x). El salto d cuenta posiciones de R, independientemente de los dos relojes de T.

**Basta demostrar que la suma de los costes de los saltos es menor que la longitud de la lista.** El certificado admite distancias distintas, posiciones sin resolver y un límite de saltos que puede crecer con el índice.

## Regla finita

Tomar N≥1. En cada i de 0 a N−1 elegir dᵢ≥1. Si i+dᵢ≤N se exige yᵢ∼yᵢ₊dᵢ. Si faltan datos se permite dᵢ=N+1−i. En cualquier caso el coste es dᵢ−1. Entonces

    Σ_{i<N} (dᵢ−1) < N    implica    x ∼ R(x).

Imaginar dos posiciones, inicialmente 0 y 1. Al procesar i se mueve a i+dᵢ cada posición que esté en i. Después de procesar k entradas ambas están al menos en k. Mientras sigan dentro de la lista se conservan sus respectivas identidades iniciales. Si los dos primeros nunca se reúnen, no se pueden mover las dos posiciones en la misma fecha. Al final la suma de posiciones es al menos 2N+1, pues no pueden coincidir en N. Se empezó en 1 y se avanzó a lo sumo N más la suma de costes. Esto prueba el criterio. [EsperaRama.lean](EsperaRama.lean) verifica la inducción con las dos posiciones y la conclusión para T.

Se puede leer el coste mínimo exactamente. Sea f(C) la primera posición de cada identidad presente entre 0 y N. Usar siempre la siguiente aparición de la misma identidad o N+1 si falta. Las distancias se cancelan por clase y queda

    Σ_{i<N} (dᵢ−1) = Σ_{C distinta de la inicial} (N+1−f(C)).

La desigualdad estricta es necesaria en este criterio. Si hay exactamente dos clases y la segunda aparece en 1, el coste es N. Esto describe una partición abstracta, sin afirmar que exista tal órbita. Si los dos primeros comparten identidad puede haber otras clases posteriores que hagan fallar el test.

## Permitir distancias que crecen

Sea δᵢ la menor distancia positiva hasta la siguiente aparición de la clase de yᵢ, o infinito si no existe. En cada raíz x basta lo siguiente para concluir x∼R(x).

1. Todas las δᵢ son finitas.
2. Desde algún índice, δᵢ≤1+√log₂(i+2)/141.

El índice de inicio puede depender de la raíz. Para verlo tomar N=2ᵐ. Por [el periodo de una rama](../raton20261212/BLOQUES_RAMA.md#cuenta-exacta-y-ley-utilizada) los yᵢ en esas N posiciones dan todos los restos de la paridad de x módulo 2^(m+1). En la comparación con R(yᵢ) el primer paso deja el estado de Cigarras de desfase 2 y aditivo 1 o −1 con m bits libres. Por la [cota con constantes](../revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md#cota-con-constantes-y-sesgo-del-recuento-de-salidas), el número de posiciones donde el salto uno sigue sin certificarse por fusión equilibrada en m+1 pasos es a lo sumo

    N·(99√2/√m + 2200/m).

Esto incluye toda posición con δᵢ>1. Las primeras posiciones anteriores al umbral cuestan en total una constante finita. En las demás, si hace falta saltar se paga a lo sumo √(m+1)/141. El coste dividido por N tiene límite superior a lo sumo 99√2/141<1. Se aplica la regla finita. El uso de la cota efectiva de Cigarras depende del [certificado de capacidades](../revision20261209/COTAS_CAPACIDADES.md). Con la cota de orden sin constantes basta exigir δᵢ=o(√log i).

Por tanto, si x y R(x) no se reúnen, o alguna identidad tiene última aparición o hay infinitos índices con una espera mayor que la cota. Para cada N=2ᵐ, incluso permitiendo la salida de la lista, los costes de las pocas posiciones sin certificado inmediato tienen que sumar al menos N.

## Qué cerraría en el laboratorio

Aplicar el criterio en cada x=9k+8 prueba Collatz por la [clase 11](CONSULTAS_NUEVE.md). También basta que entre los x≤Y queden O(Y^0,84) raíces sin certificar, por [escalas](ESCALAS.md). Hay una versión agregada. Para cada raíz se puede elegir su propio N(x) y dividir su coste por N(x). Cada raíz realmente fallida aporta al menos uno. Una suma de esas cantidades hasta Y de orden O(Y^0,84) también basta. Este enunciado acepta datos incompletos. No hay todavía una cota superior de esa fuerza.

## Comparación a igual plazo máximo

[El control](control_espera_rama.py) recorre todas las particiones de hasta diez posiciones. Entre las 115975 de diez posiciones, 256 tienen distintos los primeros sitios y coste exactamente nueve. Ninguna con coste inferior los separa.

Para un segundo ensayo usar x=9k+8 con 2ʰ≤k<2^(h+1). En i admitir saltos hasta la posición ocho y dar h+3i pasos de T a cada uno de los dos sitios. Probar todas las longitudes N de 1 a 8, recortando la distancia al final si procede. La primera posición sólo dispone de h pasos. Para el contraste directo entre las dos primeras se dan a ambos h+21 pasos, el máximo del ensayo.

| h | Primer salto en h | Regla de coste | Primer salto en h+21 | Sólo por coste |
|---|---:|---:|---:|---:|
| 11 | 149 | 149 | 369 | 0 |
| 12 | 329 | 329 | 699 | 0 |
| 15 | 3260 | 3263 | 5824 | 0 |
| 16 | 6882 | 6887 | 11958 | 0 |
| 17 | 14445 | 14458 | 24094 | 0 |

En los tres últimos bloques los casos añadidos frente al primer reloj h ya se obtienen con N=2 y distancias 2,1. En todos ellos también basta el plazo directo h+3. La regla es útil para trasladar hipótesis sobre familias. Este ensayo no aporta cobertura nueva frente a la búsqueda directa con el mismo reloj máximo.

    lean EsperaRama.lean
    python3 -B control_espera_rama.py --altura 11 12 15 16 17 --tope 8 --longitud 9 --salida cruce_espera_rama_20261215.jsonl

[Serie](cruce_espera_rama_20261215.jsonl). La cota probabilística y su aplicación asintótica tienen prueba escrita.
