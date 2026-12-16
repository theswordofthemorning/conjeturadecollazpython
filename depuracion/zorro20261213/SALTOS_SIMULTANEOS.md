# Ratón, Leonas y Cigarras · El mejor salto entre todos los posibles

15 de diciembre de 2026 · [Dos relojes](DOS_RELOJES_CUARTO.md) · [Términos](TERMINOS_SALIDAS.md) · [Serie](cruce_saltos_simultaneos_20261215.jsonl) · [Evidencia](evidencia_saltos_simultaneos.txt)

Sea R(x)=9x+2. En positivos T divide por dos los pares y lleva cada impar a (3n+1)/2, continuando tras el 1. Para h entero positivo tomar los 2ʰ orígenes x=9k+8, 2ʰ≤k<2^(h+1). Marcar x si existen **alguna** distancia d≥1 y dos relojes 0≤i,j≤h con

    Tⁱ(x)=Tʲ(Rᵈ(x)).

**Para h≥2³², el número de orígenes sin marca es exactamente el número de términos distintos al aplicar formalmente las 2ʰ palabras al racional −1/4. Su orden es 2ʰ/√h.** La distancia se elige después de conocer el origen, sin tope previo. La cuenta se extiende a cualquier conjunto de enteros x≥2ʰ que recorra exactamente una vez cada resto módulo 2ʰ.

## Una igualdad entre fórmulas y reuniones

Un término tras h pasos es C/(4·2ʰ), con C inicial −1. P lo conserva e I en la posición t lo lleva a 3C+4·2ᵗ. Si u es el peso de la palabra, C≡−3ᵘ módulo 4. Para cada C, **todos sus pesos tienen la misma paridad**. Además no hay repeticiones de un mismo peso por término, pues la integridad de

    [3ᵘ(4x+1)+C]/(4·2ʰ)

determina x módulo 2ʰ. La expresión es Tʰ(x) para la palabra física. Recíprocamente la integridad del resultado obliga a seguir esa palabra desde x. [TerminoCuarto.lean](TerminoCuarto.lean) comprueba ambos sentidos y la congruencia.

Sea y=Rᵈ(x), de modo que 4y+1=3^(2d)(4x+1). Hay reunión equilibrada en h si y sólo si el término C de la palabra de x, de peso u, admite también el peso u−2d. La necesidad se obtiene cancelando los coeficientes. Para la suficiencia, aplicar esa segunda palabra a y da el mismo entero, lo que asegura la legalidad de todos sus pasos.

Por tanto queda exactamente **el peso mínimo de cada término**. En la comparación con los [niveles inferiores](TERMINOS_SALIDAS.md) quedaba el máximo. Aquí el segundo sitio es mayor que x. La correspondencia con las reuniones equilibradas vale para todo h. [La sincronización de los dos relojes](DOS_RELOJES_CUARTO.md) demuestra que para h≥2³² coincide con la pregunta física, incluso al elegir la distancia libremente.

Hay al menos binom(h,⌊h/2⌋) términos por las palabras del mismo peso central. Para la cota superior basta permitir el primer salto. Su estado en [Cigarras](../revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md) tiene desfase 2 y aditivo 2, con x uniforme módulo 2ʰ. La fracción de fallos de ese salto es O(1/√h). Así se obtiene el mismo orden con una pareja que con la unión sobre todos los saltos. Se puede mejorar el coeficiente y rescatar casos concretos.

## Incluso con tiempo adicional

Aumentar ambos plazos a H=h+⌊79h/1000⌋ deja **al menos c·2^(0,841h) orígenes sin marca**, para h suficientemente grande y alguna constante c>0. Todavía supera cualquier constante por 2^(0,84h). La [barrera de 6h/5](PLAZO_QUINTO.md) se refería sólo al salto uno. Aquí se excluyen todos a la vez.

Fijar b=⌊159h/1000⌋ y pedir x≡0 módulo 2ᵇ. Quedan 2^(h−b)≥2^(0,841h) orígenes. La trayectoria de x empieza por b pares. Para cada d≥1, la de Rᵈ(x) lee durante ese prefijo las mismas paridades que Rᵈ(0)=(9ᵈ−1)/4, entero positivo. Si r es su peso, se cumple

    1≤Tᵇ(Rᵈ(0))≤2^(2r−b)Rᵈ(0)≤2^(2r+4d−b),    2d+r≥b/2.

Se usó que un impar crece a lo sumo por dos. Basta considerar d≤H porque para que haya reunión a tiempo se necesita 9ᵈ≤4ᴴ.

Cada trayectoria por separado tiene en los h−b pasos siguientes todas las palabras con igual frecuencia. En efecto la pendiente del sitio a tiempo b en el parámetro libre es impar, tanto para x como para cada Rᵈ(x). No se requiere independencia entre trayectorias. Salvo una fracción que tiende a cero, **todas** esas cuentas difieren de (h−b)/2 en a lo sumo h/8000. Para n bits justos el cuarto momento centrado del peso es (3n²−2n)/16 por expansión. Dividirlo por (h/8000)⁴ da O(1/h²) por trayectoria y sumar sobre H+1 basta.

Con w el número de entradas impares se obtiene, para cada d considerado,

    2d+wₕ(Rᵈ(x))−wₕ(x) ≥ b/2−h/4000 > 79h/1000

desde h≥4000. La diferencia sólo puede perder una unidad por paso. No pudo haber una reunión equilibrada antes de h, pues habría persistido, y tampoco puede haberla entre h y H. Ambos pesos en h son al menos h/4. [AlturaTodos.lean](AlturaTodos.lean) comprueba la estimación del prefijo y los márgenes.

Para excluir los relojes distintos aplicar el [argumento de pesos altos](PLAZO_QUINTO.md#4-permitir-que-los-relojes-sean-distintos). El error relativo en el valor inicial al sustituir Rᵈ(x) por 3^(2d)x es menor que 1/(4x) uniformemente. Como H≤6h/5 y ambos pesos en h son ≥h/4, los dos errores aditivos relativos son exponencialmente pequeños. El coeficiente de ln 3 pasa de estar acotado por H+2 a estarlo por 3H. La misma separación polinómica publicada impide la igualdad salvo con relojes iguales y pesos ajustados. Concluye la prueba.

## Contraste y límites

[El censo](saltos_simultaneos.py) genera los términos y recorre todas las órbitas positivas hasta h. Para cada distancia permitida por 9ᵈ≤4ʰ coteja el criterio formal, los pesos y la intersección de los conjuntos de valores.

| h | Orígenes | Primer salto | Algún salto | Sin visita |
|---|---:|---:|---:|---:|
| 12 | 4096 | 329 | 331 | 3765 |
| 16 | 65536 | 6882 | 7067 | 58469 |
| 17 | 131072 | 14445 | 14924 | 116148 |

No hubo parejas físicas adicionales a las equilibradas en estos ensayos desde 1 hasta 17. No se extrapola el intervalo entre el control y el umbral. Tras compilar TerminosSalidas en LEAN_PATH, ejecutar

    lean -o "$directorio/TerminoCuarto.olean" TerminoCuarto.lean
    lean -o "$directorio/ParesCuarto.olean" ParesCuarto.lean
    lean AlturaTodos.lean
    python3 -B saltos_simultaneos.py --tope 17 --salida cruce_saltos_simultaneos_20261215.jsonl

Los argumentos de densidad, de cuarto momento y de separación logarítmica son escritos. Ambas barreras limitan los plazos del método. La [pregunta de la clase 11](CONSULTAS_NUEVE.md) pide reunión con el primer salto. Un éxito aislado a distancia mayor requiere además volver a conectar los puntos intermedios. La [propagación por ramas](../raton20261212/ENLACE_SALIDA.md) da hipótesis suficientes para esa vuelta. Ninguno de estos recuentos prueba un fallo perpetuo.

[Una ley sesgada común](LEY_COMUN.md) eleva la cota inferior de pendientes de exponente 0,841 a 0,918 para el mismo plazo H, en las clases 2 y 8 módulo 9.
