# Ratón y Leonas · Reuniones a los 21 pasos desde PI

15 de diciembre de 2026 · [Regla](NIVELES_PIP.md) · [Unión anterior](CUATRO_CALENDARIOS.md) · [Filas](niveles_pip_20261215.jsonl) · [Serie](cruce_niveles_pip_20261215.jsonl)

**La unión de las reducciones contabilizadas en los 6800 padres alcanza el 37,78020 %.** Se gana cerca de 0,00550 puntos. Para rachas largas se obtiene además el conjunto exacto de orígenes con visita afín en este plazo, incluidos los que quedan fuera.

## Primer nivel y familias

Tomar T en positivos, con T(n)=n/2 en pares y (3n+1)/2 en impares. Se sigue tras 1. Se usan n, a, q y W de [los dos lados](NIVELES_PIP.md). En cada uno de los 1544 prefijos de tipo I y para a≥1 fijo, las salidas PI dan 2¹⁹ valores W≡3 módulo 4 en el módulo 2²¹. Son equiprobables en densidad natural. En efecto, T²⁰(b)+1+3¹⁵t=2ᵃq y W=3ᵃq. Cada W impone un único t módulo 2^(a+21). Es una progresión infinita y los 21 pasos incluyen PI.

Para la izquierda usar Y=W/3ᵏ, 1≤k≤min(a+1,21). Para la derecha Y=3ᵈW con el d admitido en la fila. Se exige la misma altura en el corte 21 desde Y−1 y W−1, con diferencia de peso k o −d respectivamente. Mantener ambos requisitos conserva la reunión al levantar un resto. Los niveles izquierdos consecutivos 1 y 2, 3 y 4, 5 y 6, 7 y 8 dan los mismos conjuntos cuando existen ambos. En efecto, si U≡3 módulo 4 entonces U−1 y 3U−1 coinciden tras dos pasos, con una entrada impar más desde U−1. Se aplica a U=W/3ᵏ con k par.

El primer acierto izquierdo es 1 en 62799 restos, 3 en 2756, 5 en 126 y 7 en uno. Ningún otro nivel añade casos hasta 21 pasos. Desde a≥7 se dispone de los ocho primeros. La columna de la unión da una condición suficiente desde entonces. **Desde a≥93 es el total exacto de F en el corte 20+a+21** por el [criterio](SALIDA_UNIVERSAL.md). También decide si hubo F en algún momento hasta allí por prolongación.

| Nivel derecho | Padres | Izquierda | Derecha | Unión | Sin reunión de la lista |
|---|---:|---:|---:|---:|---:|
| Ninguno | 1536 | 65682 | 0 | 65682 | 458606 |
| 2 | 1 | 65682 | 62799 | 127173 | 397115 |
| 4 | 7 | 65682 | 4040 | 69696 | 454592 |

La ausencia en el plazo no decide lo que sucede después. Tampoco excluye una reunión ajena a la fórmula afín de paso 9·2ᴴ.

## Contar los mismos orígenes una sola vez

X=T¹⁶(n)=16c+2 y T²⁰(n)+1=9c+3. Las reglas anteriores en esta salida se leen en c módulo 2¹⁷. Se descuentan los desplazados hasta radio 128, las palabras de [cuatro entradas](CUATRO_ENTRADAS_PIP.md) y [los tres calendarios añadidos](CUATRO_CALENDARIOS.md). El denominador es 6800·2⁴¹. Cada c aporta 2²⁰ unidades antes de aplicar los filtros de salida. Se conservan los 21 bits de W junto a la condición en c.

Con a entre 1 y 16 cada W fija c por 9c+3≡2ᵃ·3^(−a)W módulo 2¹⁷, y pesa 2^(16−a) unidades. Para a≥17 hay un solo c y todos los W de cada longitud tienen la misma masa. El conjunto de éxitos ya es constante como lista de W, de modo que la suma geométrica por W vale una unidad. Así se cuentan todas las longitudes. El caso a=16 también da una unidad por W pero en otro c.

| Nivel | Unidades propias | Ya incluidas | Nuevas | Nuevas sólo a la derecha |
|---|---:|---:|---:|---:|
| Ninguno | 6461856940032 | 5646989823488 | 814867116544 | 0 |
| 2 | 8237598720 | 5128179200 | 3109419520 | 2507781632 |
| 4 | 31289997312 | 26402693120 | 4887304192 | 940961792 |

Las 822863840256 unidades nuevas suman 803577969/14602888806400 de los 6800 padres. Su unión acumulada es 88272013746279/233646220902400. Al incluir las reducciones previas fuera de estos padres se obtiene 20120824116011111/20266198323167232 de los positivos. Se contabilizan enlaces con menores. Para deducir la llegada a 1 por inducción se necesitan también los orígenes que faltan.

## Evidencia

    python3 -B control_niveles_pip.py --ruta .
    python3 -B verificar_niveles_pip.py --ruta .

El [primer cálculo](control_niveles_pip.py) realiza la búsqueda de reuniones por prefijos y proyecta desde c hacia los W compatibles. El [segundo](verificar_niveles_pip.py) calcula las alturas, los pesos y 2²¹T²¹(Y−1)−3^vY para cada Y impar módulo 2²¹, con v su peso. Proyecta los aciertos desde W hacia c. Coinciden las 1544 filas, como recogen [el conteo](evidencia_niveles_pip.txt) y [el contraste](evidencia_verificar_niveles_pip.txt). Las filas guardan r, testigos derechos (d,m,j,pendiente), unidades propias antes del descuento, nuevas por izquierda, nuevas por derecha, unión nueva y unidades PI libres antes de aplicar la regla. La [serie](cruce_niveles_pip_20261215.jsonl) agrupa por d, con cero para la ausencia. Fórmula y copa indican aquí izquierda y derecha tras descontar lo previo. La intersección se resta una vez.
