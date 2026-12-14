# La cota exponencial de Rozier con cualquier número fijo de pares

[Un par y la constante polinómica](UN_PAR_DE_ROZIER.md) · [Cadenas con cambios de referencia](PRECIO_DE_LAS_IMITACIONES.md) · [Reducción en Lean](SumaDePares.lean)

Para el atajo T de los enteros positivos, n se divide entre dos en el caso par y pasa a (3n+1)/2 si es impar. Se incluyen las entradas de índices 0,…,j−1 y se sigue después de visitar 1. Escribimos q=s(j,n) para el número de impares e y=T^j n. Todos los cuantificadores siguientes son deterministas.

**Fijados E≥0 y ε>0, existe c>0 tal que, si j−q≤E, se tiene n≥c·2^((1−ε)j).** La constante depende de E y de ε, sin valor efectivo aquí. Con E=1 se recupera la conclusión exponencial del [teorema 2.1 de Rozier](https://arxiv.org/html/2306.15284v2#S2). En esta derivación se usa el [teorema 2 de Evertse](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=5), sin abc. La [otra verificación con abc](abc/VERIFICACION_ABC.md) para un único par sigue siendo la que tiene formalización completa de extremo a extremo.

Una primera prueba consiste en usar [el producto de los cambios](PRECIO_DE_LAS_IMITACIONES.md). Los índices impares se cubren con −1 y los pares con 0. Hay a lo sumo 2E+1 tramos de paridad constante y los cambios cuestan uno. De hecho esto prueba la misma cota si se fija el número de **rachas** de paridad, aunque cada racha sea arbitrariamente larga.

## Una forma más fuerte con factores primos

Fijemos además M impar positivo. Escribamos n+1=uv, donde v divide alguna potencia de M. Por ejemplo se puede retirar de n+1 toda su parte soportada en una lista fija de primos impares. Para 0<n<2^j y b≥0 con 2^b divisor de y+1 se tiene

    u ≥ c(E,M,ε) · 2^((1−ε)j+b).

El exponente b puede tomarse igual a v₂(y+1). Es el número de entradas impares consecutivas que se pueden añadir al final. El factor 2 debe quedar fuera de M, como muestra el origen 2^j−1.

Para probarlo sean k₀<…<kₑ₋₁ las posiciones pares, con e=j−q. La identidad exacta que subyace a la [fórmula modular de Rozier, 2019, teorema 1](https://arxiv.org/pdf/1805.00133#page=4) es

    2^j (y+1) = 3^q (n+1) + Σ_{i<e} 2^kᵢ 3^(q−kᵢ+i).

En el paso impar se tiene 2(Tx+1)=3(x+1) y en el par 2(Tx+1)=(x+1)+1. El término nuevo del par de índice kᵢ recibe un factor tres por cada impar posterior. El archivo [SumaDePares](SumaDePares.lean) define la lista por recurrencia, prueba su longitud, la identidad y la cota de cada término. Todos los sumandos son estrictamente positivos y no hay subsumas nulas. El [control directo](control_cambios_fantasma.py) comprobó la identidad y la altura en los [131054 casos](evidencia_cambios_fantasma.txt) con 1≤j≤16 y 0<n<2^j.

Tomemos S formado por ∞,2,3 y los primos de M, T={2} en la notación de Evertse. Cada término de la suma de correcciones es una unidad de S, así que su producto de valores absolutos sobre S es 1. Para el primero X₀=3^q uv ese producto es a lo sumo u |X₀|₂, pues 3^q v es impar y todos sus primos están en S. La suma es divisible por 2^(j+b). Con exponente 1/r y H≥máx |Xᵢ|, la fórmula (14) de Evertse da, cancelando |X₀|₂,

    2^(r(j+b)) ≤ C H u^r.

C puede ser un solo entero positivo para las E+1 dimensiones posibles. Es exactamente la especialización externa `SumaDePares.Estimacion`, donde el divisor impar permitido se amplía a cualquier divisor de una potencia de 3M. Para n<2^j se tiene H=6^j como cota superior. Usar 6≤2³ y r≥3 da

    2^((r−3)j+rb) ≤ C u^r.

El paso desde la especialización entera está formalizado en `desde_estimacion`. Basta elegir r con 3/r≤ε y extraer la raíz. La primera afirmación se recupera con u=n+1≤2n y b=0. Si n≥2^j la cota inicial se cumple directamente. La afirmación reforzada sobre u mantiene la restricción de tamaño.

## Variación del patrón y límite del argumento

La prueba con signos admite tramos periódicos distintos para cada j. Una palabra binaria de período de longitud h y peso s induce en una vuelta la transformación afín (3^s x+B)/2^h, con 0≤B≤3^h−2^h por inducción en h. Su punto fijo es c=B/(2^h−3^s). Supongamos que el tramo consta de un número entero de vueltas y que su entrada no coincide con c. La diferencia con c se multiplica exactamente por 3^s/2^h en cada vuelta.

Para m≤R tramos de este tipo, sea D el producto de los valores absolutos de los denominadores sin reducir y L la suma de las longitudes de los períodos, una vez por tramo. Se tiene D≤3^L y |Dcᵢ|≤3^L. En la [prueba de los cortes](PRECIO_DE_LAS_IMITACIONES.md#identidad-en-los-cortes) se sustituyen a₀ por D(n−c₀) y los demás aᵢ por D(cᵢ₋₁−cᵢ). Los prefijos son múltiplos enteros no nulos de 2^tᵢ porque el final de cada tramo tampoco coincide con su punto fijo. El producto es a lo sumo 2^(R−1) 3^(RL) (n+1). Resulta

    n+1 ≥ c(R,ε) · 2^((1−ε)j) / 3^(RL).

Es una extensión escrita de la desigualdad aritmética con signos. Si L=o(j) y R es fijo, el exponente de crecimiento inferior sigue tendiendo a uno. La condición sobre el punto fijo es esencial. La repetición de las paridades del ciclo de 1 desde el propio 1 violaría la conclusión.

Para las tres proporciones de [Tres niveles](TRES_NIVELES.md) el déficit de impares crece linealmente con j. Estos argumentos sí exigen que una familia de orígenes demasiado pequeños en esas proporciones tenga cada vez más tramos, pero no impiden que se produzca tal crecimiento.
