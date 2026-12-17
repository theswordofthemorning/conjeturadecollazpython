# Ratón, Leonas, Cigarras y Vicuñas · Flechas que la órbita no visita

17 de diciembre de 2026 · C162, B153 y A152 · [Flechas intermedias](BLOQUE_INTERMEDIO.md) · [Evidencia](evidencia_ventana_flecha.txt)

En los positivos T divide el par por dos y lleva el impar x a (3x+1)/2, prolongado tras 1. Fijar un mínimo de componente m>1 bajo M con primera visita exterior en fecha física J. Una visita de índice n es Tʲ(m)=zₙ=27n+20 en fecha j≥2. Es exterior cuando cₙ=24n+17>M. Una flecha activa de la cadena desde m se llama omitida si su índice no figura en las visitas 2≤j<J.

**Puede haber flechas omitidas.** Incluso en la muestra de mínimos de la [ley de escala](MINIMOS_ESCALA.md) se fuerza una cantidad proporcional a ln(M/X) con probabilidad tendiente a uno.

## Dónde podría aparecer la visita

Sean n y k dos récords sucesivos con n activo y k activo o primera marca exterior. Toda flecha intermedia tiene índice l<n y su fuente sₗ está conectada con sₖ bajo cₙ−1. En efecto, las flechas desde sₗ hasta sₖ ya están activas a ese techo. Como k>n, la primera marca exterior de sₗ bajo cₙ−1 es k.

Si hay una visita a zₗ antes de la salida, volver a su fecha de evento, dos pasos antes. La entrada vale 36l+26 o 108l+80. Ambas tienen las mismas primeras marcas que sₗ para cualquier techo, por [racha y triple](PrimeraMarca.lean). Por tanto la primera marca de precio ≥cₙ desde esa entrada tiene índice k. No puede quedar después de la salida bajo M, pues ésta también supera cₙ−1. Cada marca aparece a lo sumo una vez hasta la primera salida inclusive. Una repetición de su valor físico desde la fecha dos obligaría a repetir el recorrido y adelantaría la salida, o bien esa salida no ocurriría. Así k es precisamente la visita ya conocida. La visita l debe quedar antes de k y después de n, pues n bloquearía el paso hacia k. [VentanaFlecha.entre](VentanaFlecha.lean) formaliza este argumento, incluso cuando k corresponde a la salida.

## Una familia infinita sin visitas intermedias

Desde la visita récord a zₙ exigir la palabra de paridades

    0100 1ʳ 00,     r≥8.

Las cuatro primeras imágenes tienen residuos 10, 2, 1 y 14 módulo 27. La cuarta, u, satisface 16u=81n+62. Al ser impar, u=54l+41 con 0≤l<n. Los r pasos impares llevan el residuo de 14 a 8 y después a 26, donde permanece hasta acabarlos. El valor resultante y es divisible por cuatro. Las dos divisiones dan residuos 13 y 20. Se llega a zₖ=y/4, sin ninguna otra visita intermedia. Además y≥(3/2)^8u>4zₙ, así que k>n.

La identidad y+1=(3/2)^r(u+1) con u+1=3(18l+14) implica sₖ=18l+13. En detalle, 18l+14 contiene exactamente r factores de dos por la imparidad de y+1. Al reemplazarlos por tres se obtiene (y+1)/3=36k+27. La parte impar restante no es múltiplo de tres. Se aplica el [obstáculo de las dos ramas](BLOQUE_INTERMEDIO.md). El recorrido hasta el siguiente récord debe contener una flecha adicional y no hay lugar donde visitar su índice.

[RachaOculta](RachaOculta.lean) y [BloqueOculto](BloqueOculto.lean) verifican la familia para todo r≥8. [FlechaOmitida.omitir](FlechaOmitida.lean) identifica la flecha omitida con origen en el destino de la flecha de índice n. Se aplica si el bloque termina a más tardar en J.

## Frecuencia mínima de las omisiones

Cada longitud r da un cilindro de probabilidad 3^(r+1)/4^(r+6) bajo los bits auxiliares de probabilidad 3/4 de impar. Son disjuntos y al sumar desde r=8 se obtiene P=19683/67108864. Por el [argumento de bloques](BLOQUE_INTERMEDIO.md), restringiendo primero a r≤d fijo y luego tomando d grande, se obtienen al menos (λP−ε)ln(M/X) flechas omitidas con probabilidad tendiente a uno para cada ε>0 en la [muestra del ritmo](RITMO_RECORD.md). Para definir la variable en toda la muestra asignar cero si no existe salida. Las hipótesis incluyen la ley de mínimos y su dependencia de la cota positiva de Weaver.

En particular, se puede usar el coeficiente 0,000213032194, estrictamente inferior a λP. Es una cota para las omisiones. Algunas de estas flechas ya están cubiertas por los [certificados de separación](TESTIGO_INTERMEDIO.md), así que los dos coeficientes inferiores no se suman directamente.

Para mejorar la longitud total se puede agregar la cola desde r=18. El segundo récord de esos bloques está al menos a 24 pasos y no hay visitas intermedias. Por tanto ninguno empieza por uno de los certificados de longitud hasta 23. El peso añadido es 3¹⁹/4²³, con lo que la masa conjunta es (7873394728293+3¹⁹)/4²³. Multiplicar uno más esta masa por el extremo inferior de λ da un valor estrictamente mayor que 0,807609095740. Así se puede usar este último coeficiente en la [cota de longitud](TESTIGO_INTERMEDIO.md) con las mismas hipótesis, truncando de nuevo la cola antes de aplicar el argumento de bloques.

## Ejemplo comprobado por la red íntegra

Bajo M=6451649 el mínimo m=176799 da la cadena

    176799 → 335643 → 377599 → 403227 → 453631.

Los índices de las flechas activas son 37293, 20977, 268818 y 25201. La fuente final tiene índice 726630. Las visitas ordinarias hasta la primera salida inclusive se dan en las fechas 7, 11, 20 y 36 con índices 37293, 20977, 268818 y 726630. Falta exactamente 25201. El bloque desde la fecha 20 tiene r=10. El [control](control_ventana_flecha.py) reconstruye las componentes añadiendo todas las bajadas bajo el techo y coteja además dos orígenes por cada longitud r de 8 a 128. La [evidencia](evidencia_ventana_flecha.txt) separa este ejemplo y el cálculo de la masa de la prueba en Lean.
