# Ratón, Leonas, Cigarras y Vicuñas · El plazo del apoyo intermedio

16 de diciembre de 2026 · C90, B81 y A80 · [Progresiones](INTERNOS_Y.md) · [Recorte](RED_GIRO_Y.md) · [Evidencia](evidencia_giro_y.txt)

Con T positivo y los lados xₖ e yₖ de [la red](RED_GIRO_Y.md#red-comprimida), considerar dos regresos p→n→m de la [tabla de doce tipos](INTERNOS_Y.md#las-doce-progresiones). Sean (a,b) y (E,c) sus tipos. El primer tramo tarda a+6+b pasos y desde yₙ se garantiza el contacto con yₘ en E+3 pasos. El plazo suficiente de la visita, medido desde yₚ, es

    B = a+6+b+E+3 ≤ 20.

## Primer par de cada tipo

Para las filas i, j con datos (uᵢ,vᵢ,Dᵢ,Mᵢ) y (uⱼ,vⱼ,Dⱼ,Mⱼ), igualar el intermedio vᵢ+Mᵢq=uⱼ+Dⱼr. El primer q es el residuo de (uⱼ−vᵢ)Mᵢ⁻¹ módulo Dⱼ. Todas las soluciones son no negativas y crecen simultáneamente desde ese par inicial al aumentar q en Dⱼ. Aquí se consideran los q≥0 que resuelven la congruencia. El valor intermedio es al menos uⱼ, el menor representante de su clase.

[MinimoParY](MinimoParY.lean) comprueba los 144 testigos en el núcleo y prueba por coprimalidad que dan cotas inferiores para cualquier realización. La tabla expresa el menor máximo de los tres índices entre los pares con B≥b₀. Cada fila da un ejemplo que alcanza la cota, contrastado por [iteración de T](control_giro_y.py).

| b₀ | Mínimo de máx(p,n,m) | p | n | m |
|---|---:|---:|---:|---:|
| 9 | 664 | 664 | 280 | 118 |
| 10…13 | 936 | 936 | 296 | 281 |
| 14…15 | 14 440 | 14 440 | 10 280 | 9758 |
| 16 | 21 080 | 13 864 | 13 160 | 21 080 |
| 17 | 121 601 | 79 976 | 56 936 | 121 601 |
| 18 | 126 056 | 78 696 | 126 056 | 89 741 |
| 19 | 1 928 225 | 1 127 272 | 1 805 672 | 1 928 225 |
| 20 | 19 034 858 | 7 418 728 | 11 883 368 | 19 034 858 |

## Seis quintos y su frontera

Si p,n,m son menores que L=2ʰ⁺¹ y h≥11, **B≤⌊6h/5⌋**. Desde h=17 se alcanza 20. Para h de 11 a 16 las cotas de B son respectivamente 13, 13, 15, 16, 16 y 18. En h=10 el par 936→296→281 tiene B=13 y el plazo es 12. La frontera es la de esta garantía aritmética. El ejemplo no prueba que la conectividad falle con 12 pasos.

## Aplicación a los pendientes

Para h≥13 y H≥⌊6h/5⌋ se alcanza [D(h)](PLAZO_FUENTE.md). Sea D cualquier conjunto de índices de apoyos intermedios n en caminos p→n→m de [apoyos perdidos](INTERNOS_Y.md#caminos-y-ciclos), con p fuera de D en cada caso. **Reducir simultáneamente todos los yₙ de D a su hoja de fecha cero conserva la conectividad completa.** En efecto, ambos regresos son de la tabla, y el lado yₚ conservado aporta la [visita requerida](RED_GIRO_Y.md#una-visita-que-permite-el-recorte). [PlazoParY.perdidos](PlazoParY.lean) formaliza la aplicación sin hipótesis de convergencia.

En cada camino de q enlaces se pueden escoger los índices interiores de posiciones 1,3,… menores que q, contando desde 0. Se recortan ⌊q/2⌋. Incluso en un ciclo hipotético de q enlaces se puede tomar esa cantidad sin elegir dos posiciones contiguas. Es un corolario escrito por selección alterna. No se obtiene un descenso de w, porque el recorte conserva los mínimos.
