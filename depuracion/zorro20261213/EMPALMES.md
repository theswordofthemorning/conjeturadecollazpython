# Gatas, Leonas y Perdices · Retrasar la primera llegada sin salir de la caja

[Cajas mínimas](CAJAS.md) · [Permutar los mismos tramos](PERMUTACIONES.md) · [Control exacto](control_empalmes.py) · [Resultados](evidencia_empalmes.txt) · [Clases](empalmes_20261213.jsonl)

Para **cada una de las cuatro cajas mínimas** hay clases completas de vecinos (n,n+1), n impar, cuya primera llegada al destino de la caja tarda tanto como se quiera. No ocurre 00 ni hay un retorno equilibrado intermedio. Hasta la llegada Tⁱ(n)≥n y ambos sitios se mantienen por debajo de 2²¹n. La prueba es escrita y usa extremos racionales de siete tramos. Los certificados de [Cajas](CAJAS.md) cubren las exclusiones y los ejemplos directos.

En [Vigentes](VIGENTES.md) había muchos retornos antes de la primera fusión. Aquí se cambia de tramo cuando los pesos aún difieren. Mantenemos el mismo T, los mismos pesos y los mismos destinos que en Cajas. La pendiente de un lado con peso p en tiempo i es S=3ᵖ/2ⁱ.

## Pegar por el estado (1,−1)

Llamar v al sitio de menor peso m. El otro es 3v−1. Tras el primer paso desde un n impar tenemos v=(n+1)/2 y W=2·3ᵐ/2ⁱ=1. En cada nueva visita a ese estado las pendientes de los dos lados son W/2 y 3W/2 en orden de peso.

Una fila (h,r) de la tabla se lee empezando en el **tiempo local 1** de (r,r+1). Para U, D y E parar en h−1, justo antes del retorno, y para las salidas en h. ℓ cuenta pasos físicos añadidos y s el incremento del peso mínimo. Las letras se definen para esta tabla. E aquí es el ejemplo de 60 pasos.

| Pieza | h | r | ℓ | s | Uso |
|---|---:|---:|---:|---:|---|
| U | 55 | 10115957110341615 | 53 | 34 | volver a (1,−1) |
| D | 56 | 20231914220683231 | 54 | 34 | volver a (1,−1) |
| E | 60 | 959084733073588219 | 58 | 39 | volver a (1,−1) |
| G | 2 | 1 | 1 | 1 | retorno equilibrado |
| Z₇ | 85 | 2147370423861796143217823 | 84 | 52 | fusión con K=7 |
| Z₈ | 70 | 1046490367447873666175 | 69 | 43 | fusión con K=8 |
| Z₉ | 73 | 8822923322219791646703 | 72 | 48 | fusión con K=9 |

Las primeras tres piezas intercambian los lados de mayor y menor peso. No tienen otra visita a (1,−1) entre sus extremos. Las cuatro salidas sólo lo visitan al inicio. El [control de las trayectorias](control_cajas.py) verifica la caja de cada pieza. U, D y E caben en (7,3563) y cada Z en su caja mínima. Ninguna pieza trae una igualdad o un retorno equilibrado antes de la salida.

Al leer i bits del origen, el sitio v depende del entero libre t por v=v₀+3ᵐt. Imponer v≡(r+1)/2 módulo 2^ℓ fija exactamente ℓ bits más porque 3ᵐ es impar. El otro sitio se ajusta automáticamente. El levantamiento por potencias de tres mantiene las paridades y da al nuevo sitio de menor peso coeficiente 3^(m+s). La diferencia entre v y el representante local puede ser negativa, lo que no altera la identidad afín. Las pendientes globales durante el tramo son las pendientes locales desde tiempo 1 multiplicadas por W, emparejando los lados por peso al entrar. Al salir de un bucle W se multiplica por 3ˢ/2^ℓ.

Cada palabra así construida produce una clase completa módulo 2ᴴ. Dentro de una misma salida y plazo, palabras diferentes producen clases disjuntas. Se leen las fechas de regreso a (1,−1), cuyos incrementos 53, 54 y 58 identifican cada letra.

## Control de los dos lados durante toda la palabra

Escribir R=3³⁴/2⁵⁴ y A=3³⁹/2⁵⁸. U, D y E multiplican W por 2R, R y A respectivamente. Empezar con E,E,D. Se llega a W₀=A²R≈183,013 dentro de [192R,192). Para cada grupo colocar una U y g letras D, tomando g mínimo para obtener W′=2WR^(g+1)<192. Se conserva W′≥192R. Como 2R⁸>1>2R⁹, g es 7 u 8. Se puede colocar U en cualquier posición del grupo. Antes de U el nivel decrece hasta al menos W′/(2R)≥96. Desde U hasta el fin decrece desde un valor inferior a 384.

Con b grupos se obtienen al menos 8ᵇ clases disjuntas para cada salida. La posición de U no altera el producto. Todas tienen el mismo plazo y peso final para esa salida de parámetros hₑ,sₑ.

    H = 170+hₑ+53b+54Σg ≤ 255+485b
    s = 112+sₑ+34Σ(g+1).

Los [extremos locales exactos](evidencia_empalmes.txt) se calculan desde el tiempo local 1, incluidos los extremos del tramo. Para E son ≥17/16 en el lado local inicialmente impar, ≥1/4 en el otro y <2400 en ambos. Para U y D son ≥1/32 y <316. En las cuatro salidas son ≥3/512 y <5400.

- En E,E,D se entra con 1,A,A² respectivamente y 14<A<15. La primera E recibe el lado impar en la posición local impar. En la segunda basta A/4 y en D basta A²/32.
- En los grupos basta 96/32 por abajo y 384·316 por arriba.
- En la salida basta 192R·3/512>1 por abajo y 192·5400<2²⁰ por arriba.

Así la pendiente del lado inicialmente impar supera uno en cada prefijo positivo. Ambas pendientes están entre 1/4 y 2²⁰. En particular se evita el descenso del impar incluso para el menor representante.

## Duración desde un origen fijo

Los b comienzos de grupo dan valores v distintos. Al repetirse v se repetiría el par ordenado por pesos, incluida la diferencia de pesos. Desde allí T y los cambios de diferencia son deterministas. Se adelantaría la primera llegada al destino, también cuando el destino es un retorno. Por la [suma de los términos aditivos](VIGENTES.md#de-las-pendientes-a-la-altura-real) cada sitio dividido por su pendiente vale a lo sumo n+1+4H/3. Al comenzar cada grupo, v tiene pendiente W/2<96 y uno de como máximo dos restos módulo 2⁵³, según se empiece por U o D. Luego

    b ≤ 2 + 192(n+1+4H/3)/2⁵³.

La primera E fija n≡382623980770164731 módulo 2⁵⁹, de modo que n>2⁵⁸. Al sustituir H≤255+485b se obtiene b<n/2⁴⁰ y H<n/2³⁰. Por ello v<256n en todos los comienzos y cada sitio de cada prefijo es menor que 2²¹n.

Afinamos con las [subpalabras de Perdices](../perdices20261007/COMPLEJIDAD.md). Sea θ=log en base 1/R de W/(192R), en [0,1), y γ=log en esa base de 2R. La fase se incrementa en γ módulo 1 y la suma de los g de los j grupos siguientes es ⌊θ+jγ⌋. Hay a lo sumo d+1 patrones de longitudes en d grupos, pues cada j añade a lo sumo un punto de corte. Cada patrón tiene a lo sumo 9ᵈ elecciones de posiciones. Como (2R)⁵⁴R⁴³¹>1, se tiene γ>431/54. Las letras fijan más de 53d+54(dγ−1)>484d−54 bits del v de comienzo. Tomando

    d = ⌈(⌈log₂(256n)⌉+54)/484⌉

cada posibilidad fija v por completo. Quedan a lo sumo d−1 comienzos con menos de d grupos disponibles. Así b≤d−1+(d+1)9ᵈ. Como 9¹⁵²<2⁴⁸⁴ estrictamente, incluso con el factor d+1 se obtiene **H=O(n^(1/152))** para esta construcción. No se acota el primer descenso de un positivo arbitrario.

## Cotejo y variación

    python3 -B control_empalmes.py --hasta 2

Se realizan físicamente las cuatro salidas para todas las posiciones de una U en nueve letras y de dos U en dieciocho letras. En este último ensayo entran 153 palabras frente a las 81 de la receta repartida. Todas cumplen las dos condiciones. [Al ampliar el ensayo](PERMUTACIONES.md) aparecen los primeros casos que pierden ambas.
