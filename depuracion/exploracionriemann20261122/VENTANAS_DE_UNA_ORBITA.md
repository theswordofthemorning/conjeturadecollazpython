# Perdices. Cuánto dura un factor común dentro de una sola órbita

La pregunta de la [nota de Alpöge, p. 4](https://alpo.ge/remark.pdf) sugiere buscar varios objetos que ganen divisibilidad mientras su tamaño real sigue controlado. En Collatz podemos mantener fija la semilla y mover una ventana un paso cada vez. En esta familia hay un reloj exacto para cada factor. Mientras sobrevive, **su multiplicidad se mantiene constante**. Se pierde al primer cambio en el número de salidas impares.

El 63 da un ejemplo con ventanas de 12 pasos. Compare el número al principio con el que está doce pasos más adelante. Al comienzo son 63 y 103. La diferencia es 40=5·2³. El factor 5 se conserva al desplazar tres veces la ventana y desaparece en el cuarto desplazamiento.

| Inicio | Final | Salidas impares | Factor común de la ventana |
|---:|---:|---:|---:|
| 63 | 103 | 8 | 5 |
| 95 | 155 | 8 | 5 |
| 143 | 233 | 8 | 5 |
| 215 | 350 | 8 | 5 |
| 323 | 175 | 7 | 1 |

## El reloj de una ventana

En una órbita positiva xᵢ=Tⁱ(n) del atajo, fije un largo L≥1. Sea sᵢ el número de salidas impares en esos L pasos. La palabra Wᵢ determina los enteros

    Δᵢ=2ᴸ−3^(sᵢ),        Bᵢ=2ᴸx[i+L]−3^(sᵢ)xᵢ,        dᵢ=mcd(|Δᵢ|,Bᵢ).

El factor dᵢ es el que se cancela en la fracción Bᵢ/Δᵢ del punto periódico racional de la palabra. La fracción puede ser negativa. La identidad del punto periódico es clásica, y la invariancia por rotación está expresamente descrita en el preprint 245 de rStation. Aquí seguimos sólo las ventanas que aparecen efectivamente en una trayectoria determinada. [Lagarias, teorema 2.1](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf#page=3) · [Numeradores de ciclos, §2](https://rstation.ai/problems/collatz/papers/245/v1).

El entero Δᵢ es impar. Al reducir Bᵢ módulo Δᵢ se obtiene 2ᴸ(x[i+L]−xᵢ), por lo que **dᵢ=mcd(|Δᵢ|,|x[i+L]−xᵢ|)**. Suponga que los extremos son distintos y ponga K=v₂(|x[i+L]−xᵢ|), el número de veces que la diferencia se divide exactamente entre dos. Entonces

    dᵢ=dᵢ₊₁=…=dᵢ₊ₖ,       mcd(dᵢ,dᵢ₊ₖ₊₁)=1.

En particular, todo divisor de dᵢ mayor que uno dura **exactamente K desplazamientos adicionales**. Si los extremos coinciden, la órbita ya repite un valor y las ventanas posteriores son rotaciones con el mismo factor indefinidamente. La fórmula de coprimalidad sigue siendo cierta pero vacía de información cuando dᵢ=1.

Para demostrarlo compare las paridades de los dos extremos. Mientras coinciden, la diferencia después de un paso es la diferencia anterior multiplicada por 1/2 o por 3/2. Su valoración binaria baja exactamente una unidad. La palabra de la ventana rota, su peso sᵢ se mantiene y su factor dᵢ también. Para un paso impar, Δ es coprimo con tres porque sᵢ≥1. Para un paso par basta que Δ sea impar. En el reloj K las paridades son opuestas y s cambia en una unidad al siguiente desplazamiento. Dos valores consecutivos de ese peso dan diferencias 2ᴸ−3ˢ y 2ᴸ−3^(s+1). Cualquier divisor común es impar y divide tres veces el primero menos el segundo, que es 2^(L+1). Por eso el divisor común es uno. [Lean verifica la ruptura y el instante exacto de desacuerdo de paridades](VentanasUnaOrbita.lean).

## De divisibilidad a tamaño

Como dᵢ es impar, si los extremos difieren se tiene

    2ᴷ dᵢ ≤ |x[i+L]−xᵢ|.

En una hipotética fuga positiva, reinicie la órbita en su valor más pequeño xᵢ. Todos los extremos posteriores son estrictamente mayores. La cota de [Pandas](../revision20261209/PANDAS_FUGA.md) para el producto corrector da x[i+L] < (19/16)(3^(sᵢ)/2ᴸ)xᵢ. Juntas, las dos desigualdades exigen

    3^(sᵢ)/2ᴸ > (16/19) · (1+2ᴷ dᵢ/xᵢ).

Éste es un margen por ventana. Para un inicio arbitrario de la misma fuga, si g=3^(sᵢ)/2ᴸ, también se tiene 2ᴷdᵢ ≤ xᵢ·max(|g−1|, |19g/16−1|). Queda abierta la parte necesaria para atacar la fuga: forzar en alguna ventana un factor o una persistencia tan grandes que la distancia exigida exceda la disponible. K puede ser cero y dᵢ puede ser uno. El déficit de los determinantes de noviembre sigue abierto.

## Qué promedio se puede calcular ya

Fije una palabra W de L bits y deje variar los enteros positivos con esa palabra. Escriba sus semillas como n₀+2ᴸu. Los extremos son Tᴸ(n₀)+3ˢu y la diferencia es Tᴸ(n₀)−n₀−Δu. Dado que Δ es impar, para cada k≥0 hay **exactamente una clase de u módulo 2ᵏ** con diferencia divisible por 2ᵏ. Así la fracción de semillas con al menos k desplazamientos de persistencia de un factor dado de d(W)>1 es 2⁻ᵏ. La fracción con exactamente k es 2^(−k−1). Un posible entero periódico en la clase individual tiene densidad cero. Esta cuenta es exacta incluso si se elige la palabra por su d(W). Para una sola órbita tenemos el reloj determinista anterior. Trasladar la ley geométrica a las frecuencias temporales de una fuga exigiría una hipótesis adicional.

Un [cotejo directo](cotejar_ventanas_una_orbita.py) recorrió 262144 semillas para L=12, con 64 levantamientos por palabra. Reprodujo la ley binaria en las 4096 palabras y comprobó 40656 pérdidas de divisor dentro del horizonte. El certificado Lean 4.32.2 cubre los dos lemas indicados. La identidad del mcd, la unión de los lemas y la desigualdad con Pandas tienen prueba escrita. [Resultados del cotejo y axiomas](evidencia_ventanas_una_orbita.txt).

Las [llegadas a un destino común](LLEGADAS_COMUNES.md) dan familias simultáneas arbitrariamente grandes en una fuga, y acotan el mcd de sus excesos para una lista fija de orígenes.
