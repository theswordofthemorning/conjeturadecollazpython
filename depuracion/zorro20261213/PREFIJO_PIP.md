# Ratón y Leonas · El calendario de un prefijo entero

15 de diciembre de 2026 · [Los tres pasos](TRES_PASOS_MAS.md) · [Otros padres](PREFIJOS_PIP.md) · [Control](evidencia_familia_tardia.txt)

**Fijar el origen determina la primera fecha de encuentro afín en toda una octava parte del padre 578671.** Se toma n=4707439+4718592u, u≥0. Desde el corte 16 las tres entradas son par, impar, par. En efecto, T¹⁶(n)≡2 módulo 8 y el coeficiente de t en T¹⁶(578671+589824t) es impar.

Usamos [T, los pesos y la visita F](TRES_PASOS_MAS.md#convención-y-límite). Los dos primeros casos se leen directamente en u.

| Índice | Primer corte H con F | Menor y reloj |
|---|---:|---|
| u=2v | 20 | 2385833+4782969v en 0 |
| u=4v+3 | 21 | 14340430+14348907v en 0 |
| u=4t+1 | 23+s | Depende de U módulo 4 |

En la última fila n=N=9426031+18874368t. Se descompone L=7165977+14348907t=2ˢz con z impar y se toma U=3ˢz. Así T²¹(N)=3L−1 y T^(21+s)(N)=3U−1.

* Si U≡1 módulo 4, el origen sale de la racha con PI. El único menor admisible en H es M=(8N+7)/9 en H+3 pasos, por [la prueba del extremo](TRES_PASOS_MAS.md).
* Si U≡3 módulo 4, sale con PP. El menor L−1 llega en s+2 pasos. Tras s impares está en U−1 y lee PI, con destino (3U−1)/4. El origen llega a ese mismo sitio por dos pares. No se pide unicidad en esta rama.

La exclusión de F antes de H sólo necesita la ausencia de un menor en el centro de la racha y la imposibilidad del reloj cero al primer par. Por eso vale en ambas salidas. En las dos primeras filas, las inversas en 19 y 20 respectivamente sólo permiten la identidad en toda la progresión.

## Cuánto abarca

En densidad natural de índices u, las primeras dos filas ocupan 1/2 y 1/4. Cada s≥0 de la tercera ocupa 1/2^(s+3) y sus dos salidas se reparten por mitades, porque el coeficiente de t en L es impar. El calendario abarca cada u, incluido cualquier índice de una familia de densidad cero. La razón es que L es un entero positivo y su valoración es finita. La suma de las densidades sirve de control.

Los plazos H son finitos para cada origen y no tienen cota común. Lo mismo ocurre con el mínimo reloj del menor en la primera visita. Una rama con una espera creciente al cambiar n es compatible con la reducción de cada n a un menor.

[TodosLosIndices](TodosLosIndices.lean) y [PrefijoPIP](PrefijoPIP.lean) formalizan las dos salidas y las fechas. Lean 4.32.2 usó a lo sumo propext, Classical.choice y Quot.sound en `#print axioms`. Los cálculos de densidad se deducen por escrito. El [control independiente](control_familia_tardia.py) coteja trayectorias, inversas y pendientes para los dos últimos cortes de cada caso ensayado.
