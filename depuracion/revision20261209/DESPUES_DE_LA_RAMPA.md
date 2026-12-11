# Vicuñas. El primer encuentro nuevo después de una rampa

**Ejemplo para leer el mapa.** El 15 pasa por 23, 35, 53, 80, 40 y 20. El 13 llega a 20 en un paso. El ejemplo y su clase binaria ya estaban [certificados con un alumno de un impar](ENCUENTROS_CON_MENORES.md). Ahora podemos preguntar por **el primer sitio** aun cuando todos los alumnos menores tuvieron tiempo ilimitado para buscar un encuentro anterior.

**Regla general.** Tome un múltiplo impar de tres cuya órbita comienza con t≥4 salidas impares y después hace al menos dos divisiones por dos. La primera división conserva todos los supervivientes. En la segunda **caen todos**, todavía por encima de m. En cada una de estas clases, entre **97,0279 % y 97,8313 %** reciben precisamente allí su primera visita de cualquier alumno menor con reloj ilimitado. Fijando t y haciendo crecer v₃(m), la proporción tiende a uno y las proporciones de excepción son sumables en v.

## Una división que conserva toda la protección

Sea m=2ᵗu−1 con u impar y t≥1. Tras t pasos impares del atajo la cima es y=3ᵗu−1 y es par. Su mitad es 1 módulo 3. La única entrada a esa mitad es y, pues todo paso desde un impar llega a 2 módulo 3. Para t≥2 la mitad supera a m, como se ve de (3/2)ᵗ>2. Ningún alumno menor puede empezar allí. Por tanto la primera división par añade **exactamente cero** visitas en todos los candidatos de estas rampas, cualquiera que sea el presupuesto del alumno. Para t=1 la división desciende cuando m>1 en esta clase.

## La segunda división garantiza un encuentro

La condición de dos divisiones es 3ᵗu≡1 mod 4. Escriba 3^(t−1)u=4v+3 y tome a=(m−1)/2=2^(t−1)u−1. Después de t−1 pasos impares desde a se llega a 4v+2, luego a 2v+1 y finalmente a 3v+2. En el candidato, después de t pasos impares se llega a 12v+8, después a 6v+4 y luego al mismo 3v+2. Así el alumno tarda t+1 pasos, uno menos que el candidato. Para t≥4, (3/2)ᵗ>4 garantiza que todos los sitios posteriores a la salida hasta el encuentro superan a m. La identidad de encuentro también vale para t=1, 2, 3, cuando puede haberse producido el descenso. [Certificado general en Lean](VicunasCorte.lean).

Esta coincidencia entre a y 2a+1 ya fue descrita por Septembrino para a impar, en términos de la paridad del exponente y el cofactor módulo 4. La familia marca exactamente la igualdad 2a+1=m, que el trabajo de Lean Assurance Lab sobre visitantes más pequeños excluye de su hipótesis. La pregunta que resolvemos aquí es cuánto se adelanta **el primer visitante entre todos**. [Antecedente de la identidad](https://www.reddit.com/r/Collatz/comments/1lias5m/paired_sequences_p2p1_for_odd_p_theorem/) · [Umbral del trabajo de rStation, §1](https://rstation.ai/problems/collatz/papers/229/v1).

Los dos bits extra que prescriben las divisiones preservan las densidades ternarias de la [rampa](RAMPAS_SIN_TOPE.md), por el [control de llegadas tardías](VISITAS_SIN_TOPE.md) en progresiones fijas. Así quien elude las visitas durante la subida llega limpio a la primera división y recibe su primera visita en la segunda. Para t fijo y v creciente se aplica la [suma por valoración](VISITAS_POR_VALORACION.md). En particular, se realizan primeros encuentros a tiempos arbitrariamente grandes, con densidad relativa ≥97,0279 % en cada clase correspondiente. El argumento en ventanas de la ficha de rampas también sirve para t≤(log₂Y)/200, pues sólo se fijan dos bits binarios adicionales y el tamaño de la progresión cambia por un factor cuatro.

**Cuánta población representa.** Para cada t≥1 los m admitidos forman una clase módulo 2^(t+2), distinta de las de los otros t. Su densidad entre los impares es 2^(−t−1). Sumando, la condición de encuentro con (m−1)/2 se certifica para **la mitad de los impares**. Al exigir t≥4 queda **1/16 de los impares** y también 1/16 de los múltiplos impares de tres, por el teorema chino. Para justificar la suma infinita, toda la cola t≥T está en la clase −1 mod 2ᵀ. En esta familia de densidad 1/16, el encuentro llega antes del descenso para todos. Entre todos los múltiplos impares de tres, entre 0,970279/16 y 0,978313/16 tienen esos dos bits finales, t≥4 y su primer encuentro justo en t+2. Esto aporta por sí solo más del 6,06 % de esa población. Entre los impares con valoración exacta v, esa proporción converge a **1/16** al crecer v, ahora sumando todas las rampas t≥4. En efecto, los pesos binarios 2^(−t−1) son independientes de v, cada factor condicionado converge a uno y la cola geométrica es uniforme.

En el primer caso, m=192n+15, la cima es 972n+80 y las mitades son 486n+40 y 243n+20. Además del alumno (m−1)/2, el alumno 162n+13<m llega a la segunda mitad en un solo paso impar. La garantía de primer encuentro pasa aquí de un presupuesto finito a tiempo ilimitado para todos los alumnos. [Caso previo en Lean](VicunasMenores.lean).

## Otro alumno que necesita sólo un paso

Para cada k par positivo elija el único entero t tal que

    2ᵏ < (3/2)ᵗ < (3/2)·2ᵏ.

Existe por el redondeo t=⌊k ln 2 / ln(3/2)⌋+1 y la factorización única excluye empates. Escoja u≡3⁻ᵗ mod 2ᵏ, m=2ᵗu−1. Los primeros t pasos parten de impares y los k siguientes son divisiones. Se puede pedir además 3|m por el teorema chino. El sitio x=(3ᵗu−1)/2ᵏ supera a m, como todos los anteriores después de la salida. Dado que k es par, x≡2 mod 3. Luego a=(2x−1)/3 es impar, positivo y llega en un paso. Con A=(3/2)ᵗ/2ᵏ, el criterio exacto para a<m es (3−2A)(m+1)>2−2^(1−k). Siempre se cumple para m suficientemente grande en la clase porque A<3/2.

Los primeros pares (t,k) son (4,2), (7,4), (11,6), (14,8), (18,10), (21,12). Hemos obtenido relojes arbitrariamente grandes en los que hay un encuentro garantizado antes de descender. Que este encuentro sea **el primero** se ha cuantificado arriba para (4,2). Para k>2, el alumno (m−1)/2 ya hizo contacto en la segunda división. [Cotejo aritmético y ejemplos](cotejar_salida_rampa.py) · [Evidencia](evidencia_salida_rampa.txt) · [Caso de seis pasos en Lean](VicunasMenores.lean).

La salida por [una división seguida de un impar](UNA_DIVISION.md) da un resultado distinto para el primer visitante y permite estudiar la segunda subida entera.
