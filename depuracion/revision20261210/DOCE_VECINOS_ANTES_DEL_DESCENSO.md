# Vicuñas. Los siete modos de perder vecinos antes del descenso

Sea m=8ᵇu−5. Entre los doce enteros positivos inmediatamente inferiores, el conjunto típico de distancias que visitan antes del descenso es {2,4,5,8,9}. Ahora se puede describir también la primera escala excepcional. Divida esos cinco vecinos en tres grupos A={2}, B={4,5}, E={8,9}. **Cada uno de los siete subconjuntos no vacíos de grupos ausentes tiene probabilidad Θ(1/√b)**, exigiendo que visiten todos los grupos restantes y que ninguno de los otros siete vecinos visite. En particular, tanto tener el vecino visitador más próximo a distancia 4 como tenerlo a distancia 8 o carecer de visitante entre los doce ocurre con esa escala.

Las probabilidades son densidades naturales en u para cada b y se admite cualquier reloj del visitante. Los grupos de esta nota se indexan por distancias físicas fijas, a diferencia de los alumnos a distancia 2ᵉ−5 del [intervalo de exponentes](INTERVALO_DE_VISITANTES.md). El resultado cuantifica la excepción de la [clasificación por cuencas](CUENCAS_Y_VECINOS.md).

## Cuatro estados después de la rampa

Ponga t=3b y v=3^(2b−1)u. En t, los sitios del candidato C y de A,B,E, con sus pesos tras restar a todos 2b−1, son respectivamente

| Estado | Sitio | Peso relativo |
|---|---:|---:|
| C | 3v−5 | 1 |
| A | 3v−7 | 1 |
| B | 3v−10 | 1 |
| E | v−5 | 0 |

Estas identidades rigen para b≥3. Bajo F(z)=|T(−z)|, las magnitudes de los cinco vecinos acaban los primeros nueve pasos en 7,10,10,5,5 y en adelante repiten una vuelta del ciclo de 5 cada tres pasos añadiendo dos impares. El candidato vuelve a 5. Los vecinos a distancia 1,3,6,7,10,11 alcanzan el ciclo de 1, y el de distancia 12 está en el ciclo de 17. Por la [separación de frecuencias](CUENCAS_Y_VECINOS.md) la probabilidad de que visite alguno de esos siete es O(exp(−cb)). En el horizonte del descenso, las visitas con reloj o peso distintos del candidato tienen densidad cero para estos doce desplazamientos fijos.

Para cada patrón, elija v en la clase indicada módulo 2ʰ. Tras h pasos adicionales sólo hay dos estados; C comparte el suyo exactamente con los grupos que no figuran en la primera columna. La última columna da el estado canónico (desfase no negativo, aditivo firmado) entre las dos clases supervivientes.

| Grupos que aún faltan | h | v módulo 2ʰ | Estado residual |
|---|---:|---:|---:|
| A | 8 | 178 | (1,−1) |
| B | 9 | 411 | (2,−4) |
| E | 7 | 53 | (1,−1) |
| A,B | 8 | 207 | (1,−1) |
| A,E | 8 | 198 | (1,2) |
| B,E | 9 | 138 | (1,−1) |
| A,B,E | 9 | 297 | (2,−1) |

Se verifica cada fila por iteración física y cancelación de las pendientes. El coeficiente de la coordenada de menor peso sobre la prolongación de v es impar, así que la futura ley binaria es la de la pareja residual. Incluso en la última fila, los cinco vecinos típicos ya comparten entonces un mismo estado, distinto del candidato.

## La escala de cada excepción

Los h pasos de la tabla caben antes del descenso para todo b suficientemente grande, pues después del corte se garantizan ⌊b log₂(9/8)⌋ pasos. Si la pareja residual evita el nivel cero durante otros 2b−h cambios de nivel, no se habrá fundido en esa cantidad de pasos físicos. La cota inferior por reflexión es la del paseo desde su nivel inicial g≥1. El descenso posterior a t+2b cuesta O(exp(−cb)); los otros siete vecinos atípicos también cuestan O(exp(−cb)). Así cada fila de masa inicial 2^(−h) aporta al menos c_fila/√b al patrón exigido. Las constantes son estrictamente positivas. Para b=16384 el cotejo racional da como mínimos, por millón de u, 17, 17, 34, 17, 17, 8 y 17 en el orden de la tabla. Se usa una sola vez la cola del descenso y se suman las siete desviaciones de peso de los vecinos atípicos.

En sentido inverso, si un grupo falta antes del descenso, sigue sin fusión con C al final del plazo determinista garantizado. Se tienen tres parejas iniciales fijas, independientes de b en las coordenadas de la tabla. [Cigarras](CIGARRAS_ORDEN_DE_LA_COLA.md) da O(1/√b) para su unión. El conjunto típico completo tiene por tanto probabilidad 1−Θ(1/√b). Los grupos B y E son indivisibles en densidad, ya que sus miembros estaban juntos desde t, antes del descenso.

## Coeficientes y posición del vecino más próximo

Sea α=ln(9/8)/(ln 2−(ln 3)/2) y H=⌊αb⌋. Si se usa el equivalente de Leen para parejas fijas, cada probabilidad excepcional, multiplicada por √b, tiene un límite estrictamente positivo. Para una bipartición concreta se toma el coeficiente de la [ley de las últimas dos clases](TRES_TRAYECTORIAS.md) para C,A,B,E y se divide por √α. En efecto, el tiempo adicional del primer descenso está en H±⌈b^(2/3)⌉ salvo una fracción exponencialmente pequeña. Para cada pareja, la probabilidad de una primera fusión dentro de esa ventana es o(1/√b) al restar sus dos equivalentes en los extremos. Hay seis parejas; tener tres clases todavía distintas en H tiene probabilidad o(1/√b). Esto permite trasladar el coeficiente al descenso, inclusive para el patrón en que faltan las tres.

Algunas combinaciones necesitan sólo capacidades de **parejas**. Escriba κ_d=2f(0,d)/√π para semillas separadas por d con peso igual, donde f es el número medio de salidas de nivel cero. Sea R la distancia al vecino visitante más próximo, con infinito si no existe. Entonces, bajo el mismo equivalente,

    √b P(R≠2) → κ₂/√α,
    √b P(R=4) → (κ₂+κ₃−κ₅)/(2√α),
    √b P(R≥8) → (κ₂+κ₅−κ₃)/(2√α).

Para verlo basta el trío C,A,B, con distancias dos, cinco y tres entre C-A, C-B y A-B. Para que R=4, A debe estar separado y B fundido con C. Su indicador es la mitad de la suma de los indicadores de separación de C-A y A-B, menos el de C-B y menos el del trío completamente distinto. Para que falten A y B se usa la combinación complementaria. Los posibles vecinos atípicos sólo añaden error exponencial. En particular **κ₂+κ₃>κ₅**: las filas donde falta A y visita B aportan una brecha estricta. La [identidad de las capacidades de partición](CAPACIDADES_DE_PARTICIONES.md) demuestra también esa desigualdad sin acudir al equivalente de Leen.

[Cotejo desde las semillas y las siete progresiones](cotejar_doce_vecinos.py) · [Evidencia](evidencia_doce_vecinos.txt). La prueba de los órdenes es poblacional. La transferencia de coeficientes y su dependencia externa se expresan por separado.
