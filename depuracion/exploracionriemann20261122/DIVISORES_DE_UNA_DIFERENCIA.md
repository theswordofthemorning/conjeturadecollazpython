# Perdices. Tres divisores de la diferencia entre dos valores de una órbita

La reconstrucción de Michael Rubinstein precisa qué cambia al variar la familia auxiliar en el argumento de Alpöge y Claude. Al aplicar la fórmula del producto se mantiene fijo el determinante de Gram. Para leer su valoración en cada primo se puede escoger una torsión apropiada para ese primo. El §14 explica también la necesidad de controlar los denominadores. Tomamos de ahí la pregunta sobre un entero fijo. [Alpöge, pp. 1 y 4](https://alpo.ge/remark.pdf) · [Rubinstein, §14, pp. 40–41](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf#page=40).

En Collatz elija dos fechas i<j en **la misma órbita** del atajo y dos valores distintos. El entero fijo será D=|xⱼ−xᵢ|. Los pasos anteriores, posteriores e intermedios pueden imponer tres factores coprimos sobre D. En el tramo real 15 → 23 → 35 → 53 se obtiene la igualdad

    53−23 = 2 × 3 × 5.

- **Futuro.** Desde 23 y 53 ambos dan un paso impar. Sus siguientes valores, 35 y 80, tienen paridades distintas. El acuerdo dura un paso, de modo que D tiene exactamente un factor 2.
- **Pasado.** 23 y 53 vienen respectivamente de 15 y 35 por un paso impar. Al restar las dos ecuaciones del atajo se obtiene 2D=3(35−15). Por tanto 3 divide D.
- **Tramo intermedio.** Entre 23 y 53 hay dos pasos impares. El coeficiente es 9/4 y el entero aditivo es 4·53−9·23=5. El factor de cancelación de la ventana es mcd(|4−9|,5)=5 y divide D.

## Criterio para cualquier pareja y para una familia

Sea K la valoración binaria de D. Las dos órbitas hacia adelante, desde i y j, comparten exactamente K paridades iniciales. Para el pasado, elija a≤i de modo que coincidan las palabras de los a pasos **inmediatamente anteriores** a i y a j. Sea s su número de salidas impares. La palabra puede ser vacía. Las ecuaciones afines para ambas historias tienen el mismo aditivo. Restarlas da 2ᵃD=3ˢ|x_{j−a}−x_{i−a}|, luego 3ˢ divide D. [Duración exacta del acuerdo futuro](VENTANAS_DE_UNA_ORBITA.md).

En los h=j−i pasos intermedios, sea q el número de salidas impares. Si q>0, defina d=mcd(|2ʰ−3ᑫ|,D). Por la identidad afín y la imparidad de 2ʰ−3ᑫ, es también el factor de cancelación del punto periódico racional de la palabra. Es coprimo con 6, pues 2ʰ−3ᑫ es impar y no es múltiplo de 3. Para q=0 use d=1. Al reunir los tres divisores se obtiene

    2ᴷ · 3ˢ · d  divide a  D.

Para m≥2 fechas de la misma órbita con valores distintos dentro de un intervalo de anchura W, forme el entero fijo V=∏_{i<j}|xⱼ−xᵢ| tomando las parejas de las fechas escogidas. Cada pareja puede usar su propia longitud de pasado. Entonces el producto de todos sus 2ᴷ3ˢd divide a V, que a su vez es a lo sumo W^(m(m−1)/2). Esto permite comparar divisibilidad y tamaño sobre una familia de **una sola semilla** sin suponer independencia entre parejas. Los factores pueden ser pequeños. Para cerrar el déficit estimado de orden 2^(0,95L) del [ensayo de noviembre](EXPLORACION.md) faltaría una cota inferior forzada por la dinámica que, en alguna familia de una hipotética fuga, excediese el espacio disponible. La identidad por sí sola también se cumple en los tramos que acaban en 1.

[Lean](DivisoresUnaDiferencia.lean) verifica la deducción del factor ternario y el producto de divisores coprimos. La identificación de las palabras del pasado y el producto sobre todas las parejas se justifican arriba. El [cotejo](cotejar_divisores_diferencia.py) usa el entero aditivo para calcular d independientemente del mcd con D. [Evidencia](evidencia_divisores_diferencia.txt).

El [reloj modular](RETORNOS_CON_TRES_DIVISORES.md) fuerza simultáneamente los tres divisores en retornos de la misma órbita.
