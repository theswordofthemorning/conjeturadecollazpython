# Vicuñas. El menor más cercano que visita antes del descenso puede estar a distancia trece

En la [rampa de la quinta división](QUINTA_DIVISION.md), para **cada b≥300** se puede imponer una continuación binaria en la que, en densidad, ninguno de m−1,…,m−12 visita al candidato antes del primer descenso D. El m−13 sí llega en J=3b+5. Al cruzar con la criba de cualquier menor, una proporción positiva tiene simultáneamente su primera visita absoluta en J y su visitante más cercano de todo el tramo a distancia 13. Los otros seis vecinos ya certificados también llegan en J.

Para b=300, dos continuaciones del mismo prefijo dan un caso concreto: en ambas, J=905. En la de divisiones consecutivas llega después m−12 en el paso 947 y D=951. Al cambiar sólo la decisión de paridad en ese paso y continuar dividiendo se obtiene D=953 y queda fuera también m−12. Las dos afirmaciones son de densidad en sus progresiones y toleran relojes arbitrarios de los visitantes.

## Evitar a un vecino con un solo paso impar del candidato

Después de una palabra binaria fija, supóngase que candidato y alumno no coinciden simultáneamente en sitio y peso. Tómense pasos pares del candidato. Una primera cita equilibrada nueva en un paso par sólo puede venir de un alumno en z con un impar menos que el candidato en 3z+1. De otro modo las dos entradas tendrían o bien la misma paridad y el mismo valor y peso desde antes, o bien pesos finales distintos. El orden de los dos pesos y la identidad afín 3z+1 se conocen antes de elegir el bit.

Al aparecer ese peligro, se hace impar al candidato. El alumno toma entonces un paso par. El nuevo par, en el orden alumno y candidato, es (v,9v+2) y el candidato lleva dos impares más. Se prescriben desde ahí divisiones del candidato. Las primeras cuatro obligan v≡14 módulo 16. Para v=16k+14 los tres primeros pasos del alumno llevan a 18k+17 con dos impares; el candidato está en 18k+16 con cero. Aunque los pesos ya se igualaron, los sitios difieren en uno. El cuarto paso del alumno es impar y sigue una ventaja estricta de peso del alumno mientras el candidato divida. La prescripción se puede prolongar cuatro pasos para justificar el cálculo incluso si el descenso ocurre antes. Por tanto **un único impar en toda la continuación** basta para impedir la cita. La pendiente posterior termina por debajo de uno.

## Por qué funcionan a la vez las doce exclusiones

En t=3b el candidato lleva 2b impares y en las cinco divisiones conserva esa cuenta. Para los primeros once alumnos, la fase con signo de magnitud 5+d determina sus pesos en J.

| Distancias d | Situación al terminar los cinco pasos |
|---|---|
| 1, 3, 6, 7, 10, 11 | Sus magnitudes 6, 8, 11, 12, 15 y 16 ya alcanzaron 1 en la dinámica F. Antes de las cinco divisiones llevan al menos dos impares más que el candidato desde b=30. Cada bloque anterior adicional aumenta la ventaja en uno. |
| 2, 4, 5 | En t tienen igual peso que el candidato y magnitud formal 7 o 10. El resto de su entrada en las cinco divisiones es el de 5−7 o 5−10 módulo 32. Los dos añaden cuatro impares. |
| 8, 9 | En t su magnitud formal es 5 y llevan un impar menos. El resto de su entrada es 5/3−5≡18 módulo 32. Añaden tres impares y acaban con ventaja de dos. |

Los modelos cíclicos de la tabla ya están en el ciclo de 5 en t=90 y los siguientes bloques repiten la fase y la diferencia de peso. El vecino duodécimo queda fuera de la cita en J por la [clasificación de los siete orígenes](QUINTA_DIVISION.md). Se aplica a él la maniobra anterior. Los otros once pierden como máximo un punto de ventaja a lo largo de toda la continuación. Por persistencia de una cita equilibrada y por el control de todos los prefijos, quedan excluidos desde el comienzo hasta el descenso. En cualquier progresión binaria fija se quitan las visitas desequilibradas a reloj arbitrario mediante la [imagen pequeña](../revision20261209/RADIO_ANTES_DEL_DESCENSO.md#por-qué-basta-comparar-al-mismo-paso).

Si la continuación empleó e∈{0,1} impares, el primer cruce de pendiente en enteros suficientemente grandes ocurre en D=⌊(2b+e)log₂3⌋+1. La clase ocupa la fracción 2^(J−D) dentro de la progresión anterior. La ley de primera visita hasta J depende sólo de los restos ternarios una vez fijado el prefijo inicial. Por tanto al pedir además que ningún menor visite antes de J se conserva, dentro de la nueva clase con 3|m, la misma densidad pᵦ de la [ley límite](LIMITE_QUINTA_DIVISION.md). En particular la intersección tiene densidad relativa ≥0,719889·2^(J−D) dentro de la progresión inicial de múltiplos de tres.

[Lean](VicunasGuardia.lean) verifica el cambio de rama y los cuatro pasos que lo hacen suficiente. El [cotejo por enteros](cotejar_vecino_trece.py) rehace los catorce recorridos, el cambio de paridad si hace falta y el descenso físico. [Resultados reproducibles](evidencia_vecino_trece.txt).
