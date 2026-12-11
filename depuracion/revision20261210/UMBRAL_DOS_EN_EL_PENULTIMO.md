# Vicuñas. La ganancia dos en el sitio anterior al descenso

Para el atajo positivo y un blanco par y≥2, sea Mₛ(y) la máxima ganancia 3ʳ/2ʰ de una llegada con ≤s impares, incluyendo el reloj cero. Sean aₛ la menor antepasada bajo ese presupuesto y bₛ el menor origen de ganancia Mₛ. Para **cada entero 0≤s≤⌊log₂ y⌋**,

    Mₛ(y)<2    ⇔    aₛ(y)>y/2,

con única excepción (y,s)=(2,1). Siempre que Mₛ<2 se tiene además aₛ=bₛ. Es un criterio para el entero y dado. Weaver 177 ya utiliza el umbral de ganancia dos en el modelo límite al fijar el reloj y trasladar clases suficientemente grandes. Aquí la precisión puede crecer con el blanco, se determinan todos los bordes y se controla el error para el conjunto de candidatos originales. [Weaver, §9 y teorema 5](https://rstation.ai/problems/collatz/papers/177/v1)

## Por qué basta comparar con dos

Si Mₛ≥2, el origen de una palabra ganadora vale ≤y/Mₛ≤y/2. Si Mₛ<2 y s≥1, la separación multiplicativa 1+gₛ entre potencias de dos y tres da 2/Mₛ≥1+gₛ. También se aplica a 2 aunque no sea una ganancia física, pues la comparación sólo usa dos exponentes enteros en la razón. Por el [intervalo del origen](ANTEPASADAS_ORDENADAS.md), aₛ≥y/Mₛ−s/3. Si 3ygₛ>2s(1+gₛ), se obtiene aₛ>y/2 y además las distintas ganancias de grado ≤s ordenan los orígenes en sentido inverso, ya que Mₛ<2. El desempate da aₛ=bₛ.

Para 7≤s≤512 se verifica en enteros 3·2ˢgₛ>2s(1+gₛ). Para 1≤s≤6 basta poner y=128 en la misma desigualdad. El presupuesto cero sólo permite duplicaciones inversas. Para s≥512, Rhin da 1/gₛ≤(2s+2)¹⁴ y 2ˢ>(4s)¹⁶. Esta última desigualdad se verifica en 512 y se conserva porque (1+1/s)¹⁶≤1/(1−16/s)<2. Así el corte cubre y≥2ˢ. Restan los 63 blancos pares de 2 a 126 y sus presupuestos admisibles. Se comparan el árbol inverso, los empates y la mínima física. En (2,1) se tiene M=3/2 y a=1=y/2. [Verificador entero](cotejar_umbral_dos_penultimo.py), [salida](evidencia_umbral_dos_penultimo.txt) y [lema racional en Lean](VicunasDesfaseFusion.lean)

## Biyectividad en los candidatos originales

Sea s(y) cualquier presupuesto entero no negativo dependiente del destino. Para cada y par que satisface y/2<aₛ(y), tome m=aₛ(y). En su primera llegada a y no pudo bajar de m, pues el sitio inferior también llegaría con ese presupuesto. El paso siguiente baja a y/2<m. Por tanto y es exactamente el último sitio anterior al primer descenso de m. No hay visitante menor con ≤s(y) impares **en y**. Recíprocamente, cada m con primer descenso finito cuya llegada al penúltimo y cabe en s(y), y sin visitante menor en y dentro de ese presupuesto, es aₛ(y). Esto establece una biyección. Dos y distintos no pueden producir el mismo m, porque su primer descenso tiene un único sitio anterior.

También hay biyección al quitar el presupuesto. En ese caso la ausencia de visita en y equivale a la ausencia de visitas en **todo** el tramo previo, por propagación. Así se describe exactamente el conjunto U(X) de m entre 2 y X que descienden sin visita previa. La variante acotada Uₛ(X) sólo comprueba el presupuesto en y, donde una llegada temprana puede gastar más impares al prolongarse hasta ese último sitio.

Si se sustituye la mínima real a por aₛ, el número de elementos de la diferencia simétrica satisface

    |U(X) △ Uₛ(X)| ≤ 2 · #{y≤2X pares : a(y)≠aₛ(y)}.

En efecto, todos los y comunes con a=aₛ aportan el mismo m o lo excluyen por el mismo corte. Cada otro blanco aporta como máximo una incorporación y una omisión. Aquí no se pierde el factor de multiplicidad del [test individual](PENULTIMO_Y_GANANCIA.md). Con s(y)=⌊σ log₂y⌋, la [ley del presupuesto](PRESUPUESTO_DE_LAS_ANTEPASADAS.md) transfiere a la diferencia simétrica estas cotas superiores, con α=log₃2 y δ=H₂(α).

| σ fijo | Cota para la diferencia simétrica hasta X |
|---|---|
| 0<σ<α | O(X^[1−(1−δ)σ/α]/(log X)^(3/2)) |
| σ=α | o(X^δ/√log X) |
| α<σ≤1 | O(X^(δ−ε(σ))) para algún ε(σ)>0 |

La primera equivalencia permite construir Uₛ(X) desde los blancos por ganancia para cualquiera de esos presupuestos, tratando (2,1) aparte. Estas cotas son superiores. Una discrepancia de orígenes en un blanco puede no modificar el conjunto U(X).

## Una cuenta sin reconstruir los orígenes

Con el presupuesto por defecto s(y)=⌊log₂y⌋ considere

    C(X) = #{y par : 2<y≤2X, Mₛ(y)<2, y≤X Mₛ(y)}.

Entonces, con S=⌊log₂(2X)⌋,

    0 ≤ |Uₛ(X)|−C(X) ≤ (S+1)(⌊2S/3⌋+1),
    |U(X)| = C(X) + O(X^(δ−ε)).

Cada blanco contado supera el corte de y/2 y su mínima física es ≤y/Mₛ≤X. Para un blanco adicional de Uₛ(X) se tiene X<y/Mₛ≤X+s/3. En [1,2) a cada grado r le corresponde sólo un reloj posible, por lo que intervienen a lo sumo S+1 ganancias. Para cada ganancia, el intervalo de y adicionales tiene longitud ≤2S/3. El borde y=2 ya se excluyó. Esta fórmula sólo cuenta descensos finitos sin visita previa y admite órbitas arbitrarias en el dominio. La complejidad para calcular C(X) es O(X·poly(log X)) por el [máximo por grados](MAXIMO_INVERSO_POR_GRADOS.md).

Hay una mejora del test individual. Cuando el descenso cierra antes o en L=B+⌊B/8⌋, B=⌊log₂m⌋, el propio candidato siempre cabe en s(y)=⌊log₂y⌋. En efecto, 3ʳ/2^(D−1)≤y/m<2 implica r<(log₃2)D y (9/8)log₃2<1. Si el ganador bₛ≥m, entonces Mₛ≤y/bₛ≤y/m<2. Por tanto bₛ=aₛ=m. Cada visita omitida en un plazo cerrado tiene su **propio** y discrepante y no hay otro m omitido en el mismo blanco. Se mantienen aparte los candidatos que agotan el plazo sin descenso. Para una omisión, cualquier visitante menor en y necesita más de s(y) impares.

## Controles enteros

| X | Ausencia real hasta el primer descenso | Lista con presupuesto | C(X), sólo ganancias | Incorporados a la lista | Omitidos de la lista |
|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 1 | 0 | 0 | 0 |
| 10 | 4 | 4 | 4 | 1 | 1 |
| 128 | 61 | 62 | 62 | 4 | 3 |
| 1024 | 499 | 508 | 508 | 19 | 10 |
| 8192 | 3996 | 4028 | 4028 | 62 | 30 |
| 65536 | 32034 | 32170 | 32170 | 338 | 202 |

En X=3 el blanco 4 tiene mínima 3 y ganancia 9/8, pero 4/(9/8)>3. Esto controla el borde superior que pierde la cuenta sólo por ganancia. El censo evalúa por separado las primeras llegadas de los orígenes, las máximas fraccionarias, el recorrido directo hasta cada primer descenso y el conjunto de fuentes reconstruido desde los blancos. En la prueba del [test individual](PENULTIMO_Y_GANANCIA.md), los 256 casos omitidos en plazo cerrado dieron 256 penúltimos distintos. Las biyecciones y las transferencias asintóticas tienen prueba escrita. La comprobación Lean cubre la implicación racional identificada arriba.
