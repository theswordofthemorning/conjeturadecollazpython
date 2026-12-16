# Ratón, Leonas, Cigarras y Vicuñas · Tres umbrales de seis quintos

16 de diciembre de 2026 · C94, B85 y A84 · [Escala](ESCALA_TOTAL.md) · [Red interior](RED_INTERIOR.md) · [Evidencia](evidencia_fibra_total.txt)

Se usa el mismo T positivo de la escala. Para h natural, L=2^(h+1) y H=⌊6h/5⌋ se admiten xₖ=9k+2 e yₖ=81k+20=x₉ₖ₊₂ con 0≤k<L. Cada valor es algún xₗ. Usamos la [elección de códigos](INDUCCION_IMPARES.md) y el primer destino xⱼ sin restricción sobre j.

## Contacto y regreso

Con la ficha de la [escala](ESCALA_TOTAL.md), defínase C=0 si r+b≤2 y C=2p+r+b−2 en otro caso. C es la primera fecha cuyo rango es al menos uno. Para j=3n+2, es además la primera fecha desde la que existe una ruta de bajadas hasta A=8j+1=24n+17. Para r+b≤2 se exhibe una ruta desde a. Para r+b>2, después de r+b−2 pasos desde a se alcanza A o 2A+1 y en este último caso se baja por V. El reloj excluye rutas anteriores, incluidas las que salen antes de acabar las divisiones pares. Véase [RelojTotal](RelojTotal.lean).

| Garantía para toda altura posterior, incluida la indicada | Desde h | Fallo precedente | Plazo en el fallo | Fecha necesaria |
|---|---:|---|---:|---:|
| Rango al menos uno de cada origen admitido | 13 | h=12, y de índice 2427 | 14 | 15 |
| Regreso de todo elegido admitido | 30 | h=29, y de índice 636291451 | 34 | 36 |
| Regreso de todo origen admitido | 35 | h=34, y de índice 20361326440 | 40 | 41 |

Los tres umbrales son permanentes y óptimos. Puede haber alturas anteriores aisladas en las que ya se cumpla una garantía. El contacto puede unir dos lados [antes de la llegada](RED_INTERIOR.md).

## Por qué sólo quedan pocos residuos

Poner q=2p+r=t−2. La identidad **2^q u=xₗ+4ᵖ** y 3∣u implican q≤h+5. En efecto, el mayor valor derecho más 16 es menor que 162·2ʰ, mientras que q≥h+6 exigiría al menos 192·2ʰ. Si q≥h+4 el valor tiene que ser derecho, pues un izquierdo más 16 es menor que 48·2ʰ. Entonces

**2^q u=81k+20+4ᵖ**, con u impar positivo múltiplo de 3.

- Si C>H, necesariamente q≥H+2. Desde h=20 esto contradice q≤h+5. En h=13,14 quedan h+4≤q≤h+5 y u∈{3,9}. En h de 15 a 19 sólo cabe q=h+5, u=3.
- Si t>H y h≥30, sólo caben h de 30 a 34 con q=h+5 y u=3.

En la primera franja corta q∈{17,18,19} y ninguno de los residuos de 2^q u módulo 81 es 21, 24 o 36. En las otras dos franjas q recorre 20…24 o 35…39. Sólo sobreviven 21 y 39 con p=1 y u=3. Ambos dan b=0 por 3^(r+b)u≡1 módulo 4. En h=16, C=19=H, lo que excluye el supuesto retraso. Para h≥30 la única llegada tardía posible es la fila de h=34. Su valor inicial es par y carece de código elegido.

[PlazoTotal](PlazoTotal.lean) formaliza el descarte aritmético y [UmbralTotal](UmbralTotal.lean) las garantías. [BordesTotal](BordesTotal.lean) certifica cada obstrucción por su ficha, incluida la ausencia de ruta hasta A en h=12. Los rangos miden información garantizada. Un cambio de rango puede dejar intacto el conjunto de hojas. El plazo de regreso no es una cota del tiempo hasta uno.
