# Ratón, Leonas, Cigarras y Vicuñas · Restricciones de aislamiento

16 de diciembre de 2026 · C72, B63 y A62 · [Red](RED_HUELLAS.md) · [Índices impares](INDUCCION_IMPARES.md) · [Medición](CONTROL_SUMIDEROS.md#reproducción) · [Evidencia](evidencia_sumideros.txt)

## Qué significa estar solo

Para T(a)=a/2 en pares y (3a+1)/2 en impares positivos, se cuentan pasos desde cero hasta H, también después de 1. En la red de los lados xₗ=9l+2 e yₗ=81l+20 con 0≤l<L, un lado está aislado si su componente sólo contiene ese vértice. Se distinguen las dos apariciones de yₗ=x₉ₗ₊₂ si ambas están admitidas. Compartir una sola etiqueta con otro lado impide el aislamiento, cualquiera que sea su índice.

## Lado izquierdo

[SolasRed](SolasRed.lean) da las siguientes condiciones necesarias para que xₖ esté solo. Se exige k<L y en la segunda fila k>0.

| Hipótesis | Identidad que crea un vecino | Restricción |
|---|---|---|
| k≡7 mod 8, H≥3 | T³(xₖ)=x((9k+1)/8) | 9k+1≥8L |
| 3∣k, H≥2 | T²(x(4k/3))=xₖ | 4k≥3L |
| k≡2 mod 9 | y((k−2)/9)=xₖ | Excluida |
| k≡8 mod 9, H≥3 | T³(x((8k−1)/9))=xₖ | Excluida |
| k≡7 mod 27, H≥4 | T⁴(y((16k−4)/27))=xₖ | Excluida |
| k≡15 mod 27, H≥2 | T²(y((4k−6)/27))=xₖ | Excluida |
| k≡41 mod 81, H≥5 | T⁵(y((32k−16)/81))=xₖ | Excluida |

En la tabla x(l)=xₗ e y(l)=yₗ. En las dos primeras filas el índice vecino es mayor que k. En el resto es menor. Las igualdades del límite se conservan porque l=L está fuera. Al plazo de 6h/5 para h≥20 siguen siendo necesarias las [tres clases izquierdas y su excepción](TRES_CLASES_IZQUIERDA.md). En particular las clases 63 módulo 64 y 303 módulo 512 requieren 9k+1≥8L para el aislamiento.

## Un índice distinguido por terminal

Al 1 se le asigna l=0. Para todo otro [terminal](TERMINALES_HUELLA.md#qué-se-conserva) s se asigna

    l=s/3       si s≡3 módulo 12,
    l=(s−1)/6   si s≡7 módulo 12.

**Es una biyección entre terminales s>1 e índices l≡1,5,7 módulo 8.** En efecto, sólo pueden corresponder 3l y 6l+1. Para l>0 y F=F(3l) se tiene F(6l+1)=3F. El primero es terminal exactamente si l≡1 módulo 4 y F≡3 módulo 4. El segundo lo es exactamente si l es impar y F≡1 módulo 4. Para l≡1 módulo 4 se obtiene uno solo, pues F es impar. Para l≡3 módulo 4, F=3(3l+1)/2 y sólo l≡7 módulo 8 da el segundo.

Cada terminal asignado aparece en el lado xₗ a fecha cero. R lleva de xₗ a 6l+1. Si s=3l, se permite también V desde 6l+1 hasta s. [IndiceTerminal](IndiceTerminal.lean) certifica la existencia, la unicidad en ambos sentidos y la pertenencia. Este índice explícito no tiene por qué ser el menor de todos los que comparten s.

## Lado derecho y componentes sin descenso

Si yₖ está solo, en cada fecha i≤H se cumple 2Tⁱ(yₖ)+1≥9L+2. La [regla del valor coprimo con 3](HuellaPrefijo.lean) produce en caso contrario un cruce con un lado izquierdo. Además, para **cada terminal** de la huella de yₖ, su índice distinguido l satisface

    l≥L,    y si l≡2 módulo 9, entonces l≥9L+2 o l=9k+2.

En efecto, cuando l=9j+2 se tiene también el lado yⱼ=xₗ. Si j<L, la única posibilidad permitida es j=k. Para un lado cualquiera de índice k que carece de camino a un índice menor, cada terminal conectado a él exige l≥k y, si l≡2 módulo 9, l≥9k+2. Estas dos versiones están en [aislada y minimo](IndiceTerminal.lean).

## Conteo por lado

Se cuentan sólo los lados de 2ʰ≤k<L=2ʰ⁺¹. Las dos últimas columnas separan los vértices aislados según el lado. El primer total incluye a los aislados y a los demás lados sin camino a índices menores.

| h | H | Sin descenso | Aislados x | Aislados y |
|---|---:|---:|---:|---:|
| 12 | 12 | 477 | 0 | 401 |
| 12 | 17 | 282 | 0 | 235 |
| 16 | 16 | 5105 | 19 | 4279 |
| 16 | 21 | 3397 | 13 | 2835 |
| 20 | 24 | 41749 | 161 | 34665 |
| 20 | 29 | 29286 | 113 | 24319 |
| 21 | 25 | 78007 | 299 | 64814 |
| 21 | 30 | 54664 | 203 | 45321 |

[control_sumideros.py](control_sumideros.py) coteja cada una de estas restricciones en los aislados y las identidades aritméticas para 0≤k≤65536. La asimetría del recuento no da una proporción universal.
