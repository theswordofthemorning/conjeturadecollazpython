# Ratón y Leonas · El visitante más cercano y el primero en reunirse

15 de diciembre de 2026 · [Radios mínimos](RADIOS_MINIMOS.md) · [Copa anterior](COPA_RADIOS.md) · [Cifras para certificar la ganancia](CIFRAS_PLAZO.md) · [Evidencia](evidencia_primer_plazo.txt)

**Hay 385 padres donde una primera reunión nueva exige alejarse más que el radio mínimo.** Si se mantiene el filtro conservador de la tanda anterior, son 394. Al variar la distancia, el plazo común suficiente para ganar en todos los padres pasa de 36 a 35. En ambos casos la pregunta es de existencia. Aquí no se recalcula una masa agregada.

Se mantiene T en positivos con (3x+1)/2 para el impar y x/2 para el par, incluso tras 1. El peso cuenta entradas impares desde el tiempo cero. Cada n=r+589824t pertenece a uno de los 1918 padres que no tenían visitante inicial de radio 128. Se busca un [visitante admisible en la cola](RADIOS_MINIMOS.md#el-mismo-parámetro-en-el-centro-y-el-visitante) para X+d, con X=T¹⁶(n), d entero distinto de cero. El mismo t ha de hacer que X y X+d se reúnan con igual peso en L pasos.

## Cuatro preguntas distintas

| Condición de la reunión | Máximo entre los 1918 primeros plazos L | Cuántos padres se retrasan respecto de la fila anterior |
|---|---:|---:|
| Cualquier encuentro de la forma anterior | 33 | — |
| Fuera del corte binario 19 | 34 | 160 |
| Fuera además de las subclases efectivamente cubiertas por los ocho niveles | 35 | 21 |
| Fuera del corte 19 y sin ningún nivel disponible | 35 | 22 |

Las seis progresiones de la visita a X−1 en el corte 32 pertenecen a otros padres. Tampoco hay reducción por los desplazados iniciales de radio 128. Por eso la tercera fila mide una ganancia efectiva respecto al [35,82711 % anterior](DESPLAZADOS.md). La cuarta corresponde al [filtro suficiente usado con radios mínimos](COPA_RADIOS.md#regla-antes-de-contar). En cada una de las dos últimas filas, cinco padres admiten el mismo radio mínimo con el signo opuesto al elegido entonces.

| Padre de peso 16 | Libre | Sin corte 19 | Ganancia efectiva | Filtro suficiente |
|---:|---:|---:|---:|---:|
| 65535 | 33 | 33 | 33 | 33 |
| 262143 | 31 | 31 | 33 | 33 |
| 327679 | 32 | 34 | 35 | 35 |
| 458751 | 32 | 34 | 34 | 34 |
| 524287 | 31 | 31 | 31 | 34 |

**En 458751**, la distancia +8912025, que era la mínima, necesitaba 36 pasos con el filtro suficiente. La distancia +9290376 permite 34. Usando n=7015545323585535 y m=6236040287644159 el encuentro se produce en 586611415415 a los pasos 50 y 53. En **327679**, incluso con el descuento exacto de los ocho niveles, el primer plazo con ganancia es 35. Éste es ahora el último padre.

## Por qué se pueden agotar todas las distancias

En cada L la [cota necesaria](DOS_POR_CIFRA.md#cuánto-obliga-la-distancia) da |d|≤⌊(2ᴸ−1)/6⌋. Toda palabra del visitante tiene j≤19 y su cantidad de impares v satisface v≤p y 2ʲ·3^(p−v)≤589824, con p=w₁₆(r)+2. Si los impares ocupan las posiciones i₁,…,iᵥ, el numerador añadido al término lineal es la suma de 2 elevado a iₐ por 3 elevado a v−a, a=1,…,v. La división por 2ʲ determina un único resto de partida y el sitio final queda determinado módulo 3ᵛ. Se comparan todos sus traslados dentro del radio necesario, incluidos los que sólo dan un menor después de cierto índice.

Al fijar X módulo 2ᴸ, la reunión da toda una subclase. Para el tercer criterio falta comprobar que alguna prolongación quede fuera de los ocho niveles. Escribir X+1=2ˢq con q impar. El caso s≥L obligaría a L impares en ambos sitios y 2ᴸ divisor de d, imposible por el límite del radio. Con s<L, el primer par determina W=3ˢq módulo 2^(L−s). Se buscan todas las lecturas de W módulo 2²¹ que prolongan esa misma cifra. Basta que en una no funcione ningún nivel disponible hasta s. Al exigir que toda la clase quede fuera de esa cobertura la cantidad de cifras puede cambiar, como muestra [el análisis de las ocho excepciones](CIFRAS_PLAZO.md).

## Control

El [primer recorrido](control_primer_plazo.py) genera los visitantes por las posiciones impares y usa los estados de la [copa](COPA_RADIOS.md#cómo-se-cuentan-las-continuaciones). El [segundo](verificar_primer_plazo.py) enumera los orígenes físicos de cada palabra y abre las cifras del parámetro t. Para cada fecha declarada comprueba la existencia en esa fecha y la imposibilidad un paso antes. Como las reuniones se prolongan, quedan descartados todos los plazos anteriores. Los dos verifican las cuatro fechas en los 1918 padres.

    python3 -B control_primer_plazo.py --salida . --tope 36
    python3 -B verificar_primer_plazo.py --salida .

En [cada fila](primer_plazo_20261215.jsonl) se guardan el padre, [L libre, visitante], L con filtro suficiente, visitante elegido, cantidad de restos X para él, testigo, número de visitas candidatas y favorables a ese plazo y el bloque del descuento exacto. Este último guarda [L sin corte 19, L de ganancia, visitante, cifras fijadas, testigo]. Los visitantes tienen las cinco coordenadas del [radio mínimo](RADIOS_MINIMOS.md) y los testigos guardan [t, n, menor, sitio]. Entre varias visitas válidas al primer plazo se usa el orden lexicográfico anterior. El primer plazo está acotado a esta forma de reunión con igual peso después de la visita.
