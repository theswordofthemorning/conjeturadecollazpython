# Ratón, Leonas, Cigarras y Vicuñas · La hoja inicial del regreso derecho

16 de diciembre de 2026 · C87, B78 y A77 · [Progresiones](INTERNOS_Y.md) · [Sustitución](RELEVO_Y.md) · [Evidencia](evidencia_giro_y.txt)

En enteros positivos T divide al par por dos y envía al impar a (3a+1)/2, incluso después de 1. Para k natural desde cero, xₖ=9k+2 e yₖ=81k+20. S(X) denota las hojas terminales alcanzables desde X por las [bajadas](HUELLAS_PREFIJO.md#cadenas-decrecientes), S(H,X) la unión de S(Tⁱ(X)) para 0≤i≤H.

## Caracterización sin techo

Considerar n≡8 módulo 16 cuyo primer regreso a un x termina en yₘ. Son exactamente n≡8 módulo 32 o n≡24 módulo 64 por las [seis clases](SEIS_CLASES_Y.md). Llamaremos giro a este regreso en la ficha. Se caracteriza por

    4m+1 = 3ᴱv,    3∤v,    27n+8 = 2^(E+4+c)v,    c∈{0,1}.

La fórmula se mantiene para **todo E≥0**. En las [seis ecuaciones](ANTECEDENTES_Y.md#seis-ecuaciones), para j=9m+2 el parámetro Q es 2ᴱ⁺²v. Módulo 16 sólo caben las dos filas p=1. Recíprocamente el bloque que empieza tras los dos pasos pares tiene a=(81n+20)/4, a+1=2^(E+2+c)·3v y b=1−c. La fecha del primer regreso es t=E+6+c. [GiroY](GiroY.lean) formaliza ambos sentidos. Los tipos con E≤5 son los de la tabla anterior.

## Una sola hoja

Sea s=2ᴱ⁺³v−1. **S(yₙ)={s}.** Para verlo, a≡5 módulo 9 y S(4a)=S(a). Desde 4a la rama par va a 2a y a a. La otra rama va por R a r=(8a−1)/3. Desde r sólo caben D hacia 2a o V hacia ⌊r/2⌋. En este último caso P conduce a (2a−1)/3, alcanzable desde a por R. La igualdad de hojas sigue en los dos sentidos.

El valor s es la [fuente](GRAFO_TERMINALES.md) de 3m. En efecto, s≡3 o 7 módulo 12 y F(s)=3ᴱ⁺³v=108m+27, donde F se obtiene reemplazando por tres los factores dos de s+1. La unicidad de la fuente identifica s. Poner d=E+1 y C=2ᴱ⁺²·3v−1. El valor a es C si c=0 y 2C+1 si c=1. Ambas son entradas del [reloj](RELOJ_FUENTE.md) de 3m con d pasos hasta la bifurcación. Como d>0, inicialmente sólo tienen la hoja s. Véanse [InicioArcoY](InicioArcoY.lean) y [SustituirY.fuente](SustituirY.lean).

## Etiquetas después de regresar

**Para H≥t se cumple S(H,yₙ)={s}∪S(H−t,yₘ).** Tras los dos pasos iniciales y d pasos del reloj se llega a A=72m+17 o a 2A+1. En ambos las hojas son {s}∪S(54m+13). Desde A se pasa por 108m+26 y 54m+13 hasta yₘ. Desde 2A+1 se pasa por 216m+53, 4yₘ y 2yₘ. En la segunda rama la [identidad de la clase 3 módulo 16](FechasTerminales.lean) da las hojas de yₘ ya en 216m+53. Así hasta el regreso no hay etiquetas ajenas a {s}∪S(yₘ). En la primera rama se usa que su llegada es tres pasos después de A. Prolongarla automáticamente otro paso podría incorporar etiquetas desde T(yₘ).

[EtiquetasArcoY.regreso y despues](EtiquetasArcoY.lean) prueban la igualdad en la fecha exacta y su extensión por concatenación. No hay condición de admisión sobre los extremos.
