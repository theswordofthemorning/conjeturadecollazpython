# Ratón y Leonas · La comparación par de Principia en la fila de vecinos

17 de diciembre de 2026 · C245, B236 y A235 · [Mapa comparado](MAPA_PRINCIPIA.md) · [Vecinos](VECINAS_LAZO.md) · [Frontera](COLA_LAZOS.md) · [Lean local](PuentePrincipia.lean)

En naturales positivos usar T(x)=x/2 si x es par y (3x+1)/2 si x es impar. Se continúa tras 1. A cada x asociar una propiedad P(x) con P(x)⇔P(T(x)). Escribir x∼y si dos iterados coinciden a tiempos independientes. Entonces x∼y implica P(x)⇔P(y).

**Una sola fila detecta si P es constante.** Basta pedir P(u)⇔P(9u+1) para u≡7 mod 9. Basta incluso pedirlo en bandas arbitrariamente altas de esa fila. Si P no es constante, se pueden contar discrepancias de P sin fijar de antemano las dos clases de encuentro de sus extremos.

## C245 · Los dos orígenes de la misma comparación

La [nota de campaña de Principia sobre la comparación par](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=other--p18#the-even-comparison-and-what-the-arithmetic-estimates-can-pr) estudia z=2u con u≡1 mod 3. Tras una mitad simultánea, z y 9z+2 dan u y 9u+1. Su etiqueta es la acotación de la órbita ordinaria. El archivo [GapTwoEvenObligation.lean](https://principia-math.com/api/collatz/file?raw=1&path=Collatz/Ledger/GapTwoEvenObligation.lean) contiene esta reducción y la identidad de los cuatro pasos, denominada `shortcut_gapTwo_even_adjacent`.

En nuestra fila t≥0, q=24t+19 y u=9t+7. Se tiene

| Origen de vecinos | Pasos de T | Resultado |
|---|---:|---|
| 16u, 16u+1 | 4 | u, 9u+1 |
| 4q−2, 4q−1 | 5 | u, 9u+1 |

La primera fila se comprueba dividiendo cuatro veces a la izquierda. A la derecha se pasa por 24u+2, 12u+1 y 18u+2. La segunda es [VecinasLazo.cinco](VecinasLazo.lean). Ambos pares tienen la misma respuesta para cualquier P invariante, para la reunión a relojes libres y para la reunión a un reloj común al permitir prolongaciones. Los plazos finitos se desplazan en un paso al comparar las colas.

Las tres preguntas son distintas. Para u=7, los sitios 7 y 64 llegan a 1 tras 11 y 6 pasos respectivamente, ejemplo señalado en la nota de campaña. El desfase impar los deja en fases opuestas del ciclo de 1 y 2. Coinciden con fechas libres y comparten la etiqueta de acotación.

## B236 · Una equivalencia para etiquetas

Son equivalentes para cada P invariante

1. P(x)⇔P(1) para todo x positivo.
2. P(u)⇔P(9u+1) para todo u≡7 mod 9.
3. Para cada N existe Y≥N tal que la segunda condición vale en toda la banda Y≤24t+19≤384Y con u=9t+7.

La primera da la segunda y ésta la tercera. Para volver, poner C(a)=P(2a−1). Las aristas de [Ratón](PasosLazo.lean) conservan C porque implican reunión. Si un impar 2a−1 tiene etiqueta distinta de 1, [Bajar.frontera](BandaLazo.lean) da, siempre que 517a≤768Y, algún q de la banda con C(q) distinto de C(2q). Como T(4q−2)=2q−1, los cinco pasos de C245 convierten esa diferencia en una discrepancia de la segunda condición. Elegir Y≥a por el tercer supuesto da contradicción. Los pares positivos se reducen al caso impar dividiendo por dos.

**Dos instancias.** Para P(x) igual a la llegada a 1, la condición 2 equivale a Collatz. Para P(x) igual a la existencia de un techo finito para todos los iterados de x, equivale a la acotación universal. La acotación es la misma para T y el mapa clásico. Al reinsertar los pasos omitidos sólo se intercalan dobles de valores de T. Una órbita entera positiva acotada necesariamente repite un valor. La acotación universal por sí sola deja pendiente excluir ciclos no triviales.

El enunciado local no necesita atribuir a Principia la equivalencia de toda la fila. Su archivo aporta el antecedente concreto de C245. La vuelta de 3 a 1 se apoya en las tablas del laboratorio. En [PuentePrincipia.lean](PuentePrincipia.lean) la invariancia se escribe en naturales incluido 0, donde T(0)=0 hace trivial la condición. Todas las conclusiones de constancia se restringen a positivos.

## A235 · Cuántas discrepancias, sin prescribir las dos órbitas

Para P no constante sea B la familia de q=24t+19 con P(9t+7) y P(81t+64) diferentes. Con la [tabla local de nivel 20](TABLAS_CONOS.md), poner s=0,9100003. Para cierta c>0 que depende de P se tiene

    ∑_{q∈B, q≥Y} 1/q ≥ c Y^(s−1)     para todo Y grande,
    # (B ∩ [Y,384Y]) ≥ c Y^s          para una sucesión ilimitada de Y.

Aquí se usa [Cola de la frontera](COLA_LAZOS.md). Conviene precisar por qué sigue valiendo para una unión de clases. Elegir x₀ y x₁ de etiquetas opuestas. En cada una de las dos clases de encuentro se dispone de un destino coprimo con 3. Basta seguir el camino hasta un impar y aplicar su paso. Cada clase queda íntegramente en su color. Por la inducción de conos y el [traslado de carga ocho](VENTANA_ESCALAS.md#1-conservar-todos-los-orígenes-al-pasar-a-una-banda), ambos colores ocupan al menos una constante positiva por N^s índices a en [36N,144N).

El otro ingrediente usa sólo C(2a)=C(3a) y los caminos que transportan cambios. Cada cambio de C(b) respecto de C(⌈b/2⌉) envía una discrepancia a la fila con 3b/16≤q≤7108608b y carga máxima 108. Si la serie de recíprocos converge, el [argumento de dos escalas](ESCALAS.md#por-qué-aparece-una-sola-identidad) da un mismo color final casi en todas partes. El recuento R del opuesto en [36N,144N) satisface, por la [desigualdad de cola](COLA_LAZOS.md#una-desigualdad-sobre-la-cola),

    c₀ N^s ≤ R ≤ 8·36N·108·7108608 ∑_{q∈B, q≥13N} 1/q.

Si la serie diverge, la cota inferior de la cola es inmediata. En ambos casos se pasa de 13N a Y tomando N=⌈Y/13⌉. La descomposición en intervalos diádicos de la misma nota da la segunda cota. Disminuir c si hace falta para que sirva en ambas.

**Qué falta para el planteamiento de Principia.** Si una sola órbita fuera no acotada, la de 1 da el otro color. Se obtendrían así muchas discrepancias de acotación en una progresión de paso impar 9 para u. La nota externa pregunta por preimágenes conjuntas de una pareja fijada u₀,9u₀+1, con llegadas a esos dos valores precisos. Nuestra discrepancia sólo prescribe los dos colores. La cota inferior Y^0,9100003 también es de orden menor que Y/√log Y, la escala superior que discute la nota. Las dos estimaciones son compatibles.

La diferencia se ve ya al elegir P como pertenencia a una clase de encuentro. Un cambio de color fija una de las clases y permite cualquier otra en el extremo opuesto. No se ha obtenido una cota inferior para la intersección de dos árboles inversos prescritos.

## Reproducción

[Lean local](evidencia_lean_principia.txt) certifica C245, el testigo de banda y las equivalencias de B236 para T. La comparación de mapas clásico y atajado y A235 tienen prueba escrita. El [control](control_puente_principia.py) contrasta las dos expresiones en enteros. [Evidencia](evidencia_puente_principia.txt). No se recompiló el proyecto ajeno ni se repitió el censo de conos.

    python3 -B control_puente_principia.py --maximo 100000
    python3 -B preparar_relevo.py --salida "$D/lean" PuentePrincipia
    (cd "$D/lean" && export LEAN_PATH=. && while read -r n; do lean -o "$n.olean" "$n.lean" || exit 1; done < orden.txt)
