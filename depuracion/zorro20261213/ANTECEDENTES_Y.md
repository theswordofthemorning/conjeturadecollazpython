# Ratón, Leonas, Cigarras y Vicuñas · Cuándo se entra por la derecha

16 de diciembre de 2026 · C82, B73 y A72 · [Regreso total](REGRESO_TOTAL.md) · [Clasificación directa](SEIS_CLASES_Y.md) · [Evidencia](evidencia_derechas.txt)

En positivos, T divide al par por dos y envía al impar a (3a+1)/2. Se continúa tras 1. Para índices naturales desde cero, xⱼ=9j+2 e yₖ=81k+20=x₉ₖ₊₂. La fecha de regreso es la primera t>0 con Tᵗ(yₖ)≡2 módulo 9. Llamamos antecedente derecho de xⱼ al índice k si ese regreso da xⱼ. Se cuentan índices, sin restringir altura ni plazo.

## Seis ecuaciones

Fijar 4j+1=3ᵉv con 3∤v y Q=2ᵉv. **Hay entre cero y dos antecedentes derechos.** Cada fila aplicable da uno y el único solapamiento es entre la primera y la última.

| p | b | r | Ecuación | Condición sobre Q |
|---:|---:|---:|---|---|
| 0 | 1 | e | 81k+21=3Q | 7 módulo 27 |
| 0 | 0 | e+1 | 81k+21=6Q | 17 módulo 27 |
| 1 | 1 | e | 81k+24=12Q | 2 módulo 27 |
| 1 | 0 | e+1 | 81k+24=24Q | 1 módulo 27 |
| 2 | 1 | e−1 | 81k+36=72Q | 5 módulo 9 y e≥1 |
| 2 | 0 | e | 81k+36=144Q | 7 módulo 9 |

Por la [lista inversa](REGRESO_TOTAL.md#lista-inversa-exacta), para cada antecedente hay p entre 0 y 2, b entre 0 y 1 y r≥0 con i=e+1−r−b≥0. Se tiene

    yₖ = 4ᵖa,     a+1 = 2ʳ·3ⁱ⁺¹v,     t=2p+r+2.

Entonces 4ᵖ(a+1)=81k+20+4ᵖ tiene valoración ternaria 1 si p es 0 o 1, y 2 si p=2. Esto fija i y deja las seis filas. En sentido inverso las congruencias aseguran k entero no negativo, incluyendo k=0. Cada fila da a+1 por la fórmula y 4ᵖa=yₖ, con a≡2 módulo 3. Es una ficha válida del regreso. [AntecedentesY.clasificacion](AntecedentesY.lean) certifica la equivalencia con las ecuaciones.

## La única pareja

Reducir cada ecuación módulo 81 da la última columna. Al reducir las cuatro primeras condiciones módulo 9 se obtienen 7, 8, 2 y 1. Sólo 7 coincide con una de las dos últimas. Por tanto **hay dos si y sólo si Q≡7 módulo 27**. En ese caso Q=27k+7 y el antecedente mayor tiene índice 48k+12. [AntecedentesY.dos](AntecedentesY.lean) y [UnicoApoyoY.pareja](UnicoApoyoY.lean) lo prueban. El ejemplo j=3 da e=0 y Q=13, sin entradas. Para j=15 se obtiene e=0 y Q=61, con k=2 y 108.

## Aplicación a un apoyo perdido

En la [red](RED_HUELLAS.md), L=2ʰ⁺¹ y H≥[D(h)](PLAZO_FUENTE.md#el-máximo-propio). Sea w el menor código elegido de una componente, K=⌊w/2⌋<L. Si contiene yₘ con m<K, lo llamamos [apoyo perdido](APOYO_OMITIDO.md). Para xⱼ=yₘ se tiene e=E+2 con E=ν₃(4m+1). Si hubiera dos antecedentes, Q=2ᴱ⁺²v=27k+7 daría k≡3 módulo 4. Además Q≤4(4m+1), luego 27k+7≤16m+4 y k<m. Así yₖ es elegido, está admitido y su índice izquierdo 9k+2 pertenece al dominio de la [biyección restringida](BIYECCION_RETORNO.md). Su código 2k+1<w contradice la cota para esa fuente a plazo suficiente.

Por [UnicoApoyoY.excluye y unico](UnicoApoyoY.lean), **un apoyo perdido admite a lo sumo un antecedente derecho incluso contando orígenes fuera de la red**. La existencia y el orden del que queda se estudian en [enlaces internos](INTERNOS_Y.md).
