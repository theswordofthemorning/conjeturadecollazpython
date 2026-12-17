# Ratón, Leonas, Cigarras y Vicuñas · El origen que apunta al hijo R

17 de diciembre de 2026 · C158, B149 y A148 · [Atajo](ATAJO_DERECHO.md) · [Grafo](GRAFO_TERMINALES.md) · [Evidencia](evidencia_fuente_entrante.txt)

## El criterio

Para cada p≥0 se puede escoger un segundo origen que comparte una hoja con yₚ=81p+20. Se decide exactamente cuándo su código elegido es menor que 2p+1. **El criterio da descenso en 502 de las 6561 clases de p módulo 3⁸.** Para 2ʰ≤p<2ʰ⁺¹ y h≥6 basta el plazo h con límite de índices p+1. Fuera de las clases señaladas pueden servir otros orígenes o caminos.

Se usa T(a)=a/2 en pares y (3a+1)/2 en impares positivos, prolongado tras 1. Se incluyen las fechas 0…H en ambos extremos y todas las bajadas [P, D, R y V](LISTA_TERMINALES.md). Los lados xⱼ=9j+2 e yⱼ=81j+20 tienen códigos 2j y 2j+1.

## Construcción

Escribir

    4p+1=3ᵃu,    3∤u,    Q=2^(a+2)u,    s=2Q−1.

La bifurcación de índice 3p está en 72p+17. Su hijo D es 54p+13, que es también el hijo R de yₚ. Su hijo R es 48p+11. Éste tiene la única hoja s.

En efecto, s+1=2^(a+3)u y F(s)=3^(a+3)u=108p+27. Como u es impar y coprimo con tres, s es 3 o 7 módulo 12 y F(s)≡3 módulo 4. Es terminal y corresponde a la fuente 3p. Sea l su [índice distinguido](AISLAMIENTO_RED.md#un-índice-distinguido-por-terminal). El [reloj propio](RELOJ_FUENTE.md) de xₗ es a+1. Hasta el plazo anterior sólo tiene s. En a+1 incorpora todas las hojas de 54p+13 y por tanto comparte alguna con yₚ a fecha cero. [FuenteEntrante](FuenteEntrante.lean) formaliza la construcción y el descenso si el código de l es menor. La existencia de la hoja compartida se mantiene aunque ya hubiera otro encuentro.

## Cuándo sirve

El [código elegido](INDUCCION_IMPARES.md) de l es 2l salvo si l≡2 módulo 9, en cuyo caso xₗ=y_q con q=(l−2)/9 y se toma 2q+1. El código es menor que 2p+1 si y sólo si se cumple alguna de estas condiciones.

| Condición sobre a | Condición sobre Q |
|---|---|
| a≥6 | Cualquiera |
| a=5 | 1 módulo 3 |
| Cualquier a | 7 módulo 27 |
| a≥1 | 17 módulo 27 |

Para ver el cálculo, si Q≡1 módulo 3, se tiene s=6l+1 y l=(Q−1)/3. Se obtiene una representación derecha cuando Q≡7 módulo 27. En ella 27q+7=Q y siempre q<p. Si Q≡2 módulo 3, se tiene s=3l y l=(2Q−1)/3. La representación derecha corresponde a Q≡17 módulo 27. En ella 27q+7=2Q y q<p equivale a a≥1. Aparecen así las dos primeras filas de los [antecedentes derechos](ANTECEDENTES_Y.md#seis-ecuaciones) para el destino x₉ₚ₊₂.

En las demás clases se necesita l≤p porque se usa el lado izquierdo. Para a≤5, sustituir 3ᵃu=4p+1 da Q≤3p+1 exactamente en a=5 y da 2Q>3p+1 en todo el rango. Para a≥6 se cumple 2Q≤512(4p+1)/729<3p+2, luego s<3p+1 y l≤p. [ClasesEntrantes.clasificar](ClasesEntrantes.lean) verifica ambas implicaciones, incluidas las desigualdades estrictas. Si p<2ʰ⁺¹ y h≥6, entonces 3ᵃ≤4p+1<8·2ʰ≤3ʰ. [ClasesEntrantes.franja](ClasesEntrantes.lean) da a+1≤h y el descenso en la red.

## Conteo exacto

Se cuentan clases de p módulo 3⁸ con el mismo peso. La transformación p↦4p+1 permuta esas clases. Para a≤5, imponer un valor de Q módulo 27 coprimo con tres fija exactamente una clase de p módulo 3^(a+3). Para a=5 y Q≡1 módulo 3 la tercera fila ya está incluida en la segunda. La cuenta sin duplicidades es la siguiente.

| a | Fracción del total | Clases |
|---|---|---:|
| 0 | 1/27 | 243 |
| 1, 2, 3, 4 | 2/3^(a+3) para cada a | 162, 54, 18, 6 |
| 5 | 1/3⁶ + 1/3⁸ | 10 |
| ≥6 | 1/3⁶ | 9 |
| Total | 502/6561 | 502 |

Restringir a los yₚ elegidos exige p≡3,5,7 módulo 8. Por coprimalidad, en un periodo de 8·6561 índices la fracción condicional es la misma. En el [control](control_fuente_entrante.py) se comprueban por ramas los 52488 índices y se recuperan 1506 descensos de 19683 elegidos, 1457 mediante la derecha y 49 mediante la izquierda.

    python3 -B control_fuente_entrante.py --periodos 8

El conteo escrito y la enumeración son independientes de la formalización del criterio. El total se refiere sólo al origen distinguido de la fuente 3p. No mide la proporción de todos los descensos posibles en la red.
