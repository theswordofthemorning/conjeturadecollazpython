# Tritonas · La primera llegada de una potencia de dos

14 de diciembre de 2026 · [Plazo logarítmico](PLAZO_LOGARITMICO.md) · [Cálculo](control_potencias.py) · [Recorrido](RECORRIDO.md)

En S, la clase 8 módulo 12, las potencias de dos son x=2ᴴ con H=2k+1 y k≥1. Se estudia la [mejora](PLAZO_LOGARITMICO.md#qué-se-compara) en la fecha H. No existe en los exponentes impares de 3 a 121. La exclusión hasta 45 está en Lean. Lo restante es un recuento exacto con un criterio formalizado. Para cualquier mejora, incluso más allá del barrido, el entero W definido abajo tendría que ser múltiplo de 1024.

T divide al par por dos y lleva el impar a (3n+1)/2. Se cuenta en pasos de T sobre los positivos, aun después de 1. El peso de un tramo son los impares en sus sitios de entrada. El lado izquierdo alcanza por primera vez 1 en H. En esa fecha el lado derecho, que partió de 3x+2, vale 1+3^(k+1). Se obtiene levantando 2 por 3·2ᴴ, pues en H pasos desde 2 se alcanza 1 con k impares. Por tanto Acuerdo(x) equivale aquí a la llegada de 1+3^(k+1). La ausencia de mejora sólo describe el filtro. Las [tres progresiones infinitas](PROGRESION.md) muestran que la exclusión hasta 121 no se extiende a todos los exponentes.

La [clasificación por peso](PESO_POTENCIAS.md#límites-sin-restringir-el-peso) amplía la exclusión hasta H=255, prueba que el mínimo de d es 33 y exige 2³³∣W. El [orden directo hasta peso 38](ORDEN_DIRECTO.md) lleva la exclusión a H=269. Aquí se conserva el barrido directo hasta H=121.

## La condición exacta

Llamemos m=k+1. El testigo buscado es z positivo con 3∣z+1 y fecha j<H o bien j=H con z<x. Sean u y v los miembros de (z,3z+2) en el orden que debe dar Tʲu=1 y Tʲv=1+3ᵐ.

**Primero, v≤2ʲ.** Si u=3z+2 es inmediato por u≤2ʲ. Si u=z, toda llegada a 1 en j pasos obliga a z=2ʲ o 3z≤2ʲ, según todos los pasos sean pares o aparezca algún impar. Desde z=2ʲ el otro sitio a fecha j es 1+3^((j+1)/2) para j impar y 2+3^(j/2+1) para j par. Sólo podría servir j=H y z=x, excluido. En la otra rama, 3z+2>2ʲ obligaría a 3z+2=2ʲ+1, pues 3 no divide 2ʲ. Levantando 1 por 2ʲ, el sitio sería 1+3^(j/2) para j par o 2+3^((j+1)/2) para j impar. Ninguno sirve. Véase `distinto` en [Potencias.lean](Potencias.lean).

Para n≤2ʲ se tiene Tʲn≤3^q, con q el peso en j pasos. En efecto, más generalmente n≤2ʲb implica Tʲn≤3^q b. El paso par reduce el exponente de dos y el impar permite sustituir b por 3b, pues en ese caso n≤2ʲb−1 para j≥1. Por tanto el camino de v contiene **más de m impares**.

Cortar inmediatamente después del impar que deja exactamente m impares por delante. Sea t≥1 el número de pasos consumidos, l=j−t el número de pasos que quedan, d=2k−l. Así t≤d+1. El sitio Tᵗv es mayor que 2ˡ por la misma cota. Al escribir Tᵗv=2ˡ+w se conserva el peso de los l pasos siguientes y se resta 3ᵐ del sitio final. Se obtiene

    w>0,     Tˡw=1,     peso_l(w)=m.

Definir W=2ᵈw. Tras anteponer d divisiones, la condición es

    T^(2k) W=1,     peso_{2k}(W)=k+1.                         (1)

El exceso de impares sobre pares es dos en (1) y d+2 en el tramo desde w. Además, por [la desigualdad de pendiente](Vigentes.lean),

    3^(k+1) W ≤ 4ᵏ.                                            (2)

**Recíproco.** Dados el candidato en el orden señalado, Tʲu=1 y un corte t≤j con entrada impar en t−1, si Tᵗv=2ˡ+w, w>0 y W=2ᵈw cumple (1), se quitan las d divisiones y se vuelve a levantar w por 2ˡ. El segundo sitio es exactamente 1+3ᵐ. Es `criterio` en [ColaPotencias.lean](ColaPotencias.lean).

## El primer tramo posible

El conjunto de W de (1) crece por inclusión al aumentar k, ya que dos pasos desde 1 vuelven a 1 añadiendo un impar. Para k=21 se tiene W≤140 y ninguno sirve. Para k=22, W≤186 y sólo sirve 167. Así (1) admite solución exactamente para k≥22. En k=22 se tiene d=0 porque 167 es impar. El sitio 2⁴⁴+167 es 0 módulo tres, imposible como imagen de un impar, que sería 2 módulo tres. Esto excluye también H=45. Son `primera`, `unica` y `cuarentaCinco` en Lean. La condición (1) por sí sola deja de excluir exponentes a partir de ahí.

## Reconstrucción finita

Para cada W en (1) se recorren 0≤d≤v₂(W). Por (2) siempre d≤2k. Con l=2k−d se reconstruye el sitio 2ˡ+W/2ᵈ. Debe ser 2 módulo tres. Se toma obligatoriamente su antecesor impar y después i=0,…,d pasos inversos libres. Al llegar a v se usa j=l+1+i. Si v≡2 módulo tres se prueba z=v y, si v≡8 módulo nueve, también z=(v−2)/3. Se impone la condición de orden y se comprueba el otro miembro u hacia delante.

[El control](control_potencias.py) recorre el intervalo (2) una vez para k=60. Sólo en los W que cumplen (1) busca la primera llegada en una fecha par. La estabilidad al añadir vueltas por 1,2 justifica la lista de cada k anterior. Los saltos de 12 pasos usan los pesos y sitios de los 4096 restos, con el levantamiento afín. Se contrasta con el cálculo paso a paso de cada intervalo hasta k=36 y con la inversión desde 1 en ambas orientaciones hasta H=37.

| H | Cota entera de W | Cumplen (1) | Cortes con antecesor impar | Candidatos probados | Mejoras |
|---:|---:|---:|---:|---:|---:|
| 43 | 140 | 0 | 0 | 0 | 0 |
| 45 | 186 | 1 | 0 | 0 | 0 |
| 47 | 249 | 3 | 2 | 1 | 0 |
| 73 | 10487 | 277 | 181 | 202 | 0 |
| 101 | 588593 | 19857 | 13579 | 18004 | 0 |
| 121 | 10452085 | 356881 | 235182 | 293216 | 0 |

Se probaron todos los k de 1 a 60. La tabla muestra cortes de [la salida](evidencia_potencias.txt). Los candidatos cuentan pruebas de la otra coordenada, incluidas las dos orientaciones cuando corresponda.

## Por qué hacen falta diez factores de dos

La prueba que sigue es escrita y usa el recuento anterior para k<60. Denotar por r el peso del tramo de t pasos de v, con 1≤r≤t. Si en n pasos hay s impares en posiciones e₁<…<eₛ desde la posición cero, la fórmula es

    2ⁿ Tⁿa = 3ˢ a + A,     A = Σ 3^(s−b) 2^e_b,    1≤b≤s,
    3ˢ−2ˢ ≤ A ≤ 2^(n−s)(3ˢ−2ˢ).

Los extremos ponen todos los impares al principio o al final. Sean A el término del prefijo de v y p el peso de los j pasos de u. Definir D y C por

| Orden | D | C |
|---|---:|---:|
| v=3u+2 | r+1 | A+2·3ʳ−2ᵗw |
| u=3v+2 | r−1 | A−2·3^(r−1)−2ᵗw |

En ambos casos 3ᴰu=2ʲ−C y 2ᵗw≤2ʲ/3ᵐ por (2). Como A≤2ᵗ(3/2)ʳ y w≥1,

    |C| ≤ 3(3/2)ᵗ 2ʲ/3ᵐ.

Para k≥22, el factor ante 2ʲ es a lo sumo (3/2)(3/4)ᵏ<2/3, usando t≤2k+1. Luego 3ᴰu>2ʲ/3 y 3ᵖu≤2ʲ, por lo que p≤D.

**Caso p=D.** Aquí C es el término aditivo del recorrido de u, de modo que C≥3ᴰ−2ᴰ. La fórmula de la tabla y el máximo de A implican en ambos órdenes

    w ≤ (1−2^(r−t))((3/2)ʳ−1) + 2^(r−t).

Si d≤9, entonces t≤10. El máximo a 1≤r≤t≤10 es 19683/1024<20. Pero en 1,…,19 el exceso de impares en la primera llegada a 1 es como mucho cero. Añadir vueltas completas no lo altera, mientras que w exige d+2.

**Caso p<D.** En el paso s desde u sea pₛ el peso ya consumido y

    Eₛ = 3^(D−pₛ) Tˢu − 2^(j−s).

Nunca se anula porque D−pₛ≥1. En una entrada par Eₛ=2Eₛ₊₁. En una impar, poniendo b=D−pₛ−1, se tiene 2Eₛ₊₁=Eₛ+3ᵇ, luego 2|Eₛ₊₁|≤(1+3ᵇ)|Eₛ| por integridad y |Eₛ|≥1. Los b consumidos en los impares son distintos y están entre 1 y D−1≤d+1. Como E₀=−C y Eⱼ=3^(D−p)−1≥2, al multiplicar y usar la cota de C queda

    2·3^(k+1) ≤ 3(3/2)^(d+1) ∏_{b=1}^{d+1}(1+3ᵇ).

Para k≥60 y d≤9 el miembro izquierdo es estrictamente mayor que el derecho. Las [comparaciones enteras](control_defecto.py) y los diecinueve excesos están en [la evidencia](evidencia_defecto.txt). Para k<60 ya se excluyeron las mejoras por reconstrucción. Por tanto, en toda mejora d≥10 y **1024∣W**. Esta restricción todavía permite valores grandes de d.

## Reproducción y alcance

Tras [compilar PlazoLogaritmico](PLAZO_LOGARITMICO.md#comprobaciones) con el mismo `LEAN_PATH`,

```bash
set -eo pipefail
for f in Vigentes Potencias ColaPotencias
do
    lean -R .. -o "$LEAN_PATH/$f.olean" "$f.lean"
done
python3 -B control_potencias.py --k 60 --contraste 37 --bits 12 | diff -u evidencia_potencias.txt -
python3 -B control_defecto.py --hasta 10 | diff -u evidencia_defecto.txt -
```

Lean 4.32.2 comprueba el criterio, los umbrales de (1), la cota (2) y la exclusión hasta 45. Los axiomas consultados sólo usan propext, Classical.choice y Quot.sound. La exclusión de los siguientes exponentes hasta 121 es computacional. La divisibilidad por 1024 combina prueba escrita y cálculo finito. No se afirma que falten mejoras en todos los exponentes ni que todos los 1+3ᵐ lleguen a 1.
