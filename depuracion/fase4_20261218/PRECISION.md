# Las cifras que deja cada impar

[Criba global](../zorro20261213/cruce20261218/LATERALES.md) · [Letras y signos](../zorro20261213/cruce20261218/CODIGOS.md) · [Mecanismo en Lean](lean/Precision.lean)

## Resultado y alcance

Sobre todos los positivos, con \(T(x)=x/2\) si es par y
\(T(x)=(3x+1)/2\) si es impar, se sigue incluso después de 1.
Para cada \(n>1\) se busca un positivo \(m<n\) y dos índices libres
que den el mismo sitio. El corte de las consultas es 46. La reunión
puede ocurrir después. Siempre se incluye la parte cubierta por Ratón.

| Pruebas acumuladas | Densidad natural garantizada de reunión con menor |
| --- | ---: |
| LATERALES a 46 | 99,90821407737949 % |
| LATERALES más ambas citas, F4-31 | 99,90821407839707 % |
| Precisión creciente desde LATERALES, F4-34 | 99,90860919806094 % |
| Precisión creciente más ambas citas, F4-37 | **99,90860919907434 %** |

Las fracciones exactas son los pisos. Los porcentajes de la tabla son
aproximados. Lean verifica el mecanismo de precisión. Los números de
las tablas son cálculos exactos externos por dos vías. **Quedan 6800
padres.** No se deduce una tasa de llegada a 1.

## Qué aporta cada paso

En el salón de Omar la observación útil es que un paso impar da un
dato nuevo al que intenta llegar desde atrás. Si dos sitios de fecha
30 difieren en \(2^h3^d b\), hasta fecha \(30+h\) hacen los mismos
pasos, con \(\Delta\) entradas impares. Al final difieren en
\(3^{d+\Delta}b\). Es [`crecer`](lean/Precision.lean), por la fórmula
de [Reinicios](../zorro20261213/Reinicios.lean).
En todo momento se conoce
\[
  X_j=T^j n\bmod 3^{D_j},\qquad
  D_j=\min(D,6+w_j-w_{30}),\qquad 30\le j\le46,
\]
donde \(w_j\) cuenta entradas impares en los primeros \(j\) pasos.
En un impar se multiplica por tres antes de dividir entre dos. En
un par basta dividir entre dos. Dos es invertible módulo cada potencia
de tres. Se usan las mismas cifras del origen que en la criba previa.

La [tabla inicial](../zorro20261213/cruce20261218/evidencia/per30.csv)
retiene las marcas de 16 y 30. Se parte de 261167652556696 unidades
repartidas en doce pesos \(w_{30}=19,\ldots,30\), 486 restos invertibles
módulo 729 y dos signos. La criba se aplica también en 30.
Se evalúan el sitio y el lado elegido. En el sitio se usan \(d=D_j\)
cifras y peso \(W=w_j\). Para la izquierda se resta uno a ambos.
Para la derecha se suma uno a ambos. La [regla de los signos](../zorro20261213/cruce20261218/CODIGOS.md)
determina qué lado recibe una reunión. Las tres consultas respetan
\(W-d\ge13\).

## Por qué alcanza con 25 pasos del visitante

Para un sitio positivo \(y\), una palabra de \(l\) pasos y \(a\le d\)
impares es una marca si su destino es \(y\bmod 3^a\) y
\[
   3^W2^l<3^a2^j.
\]
La primera condición significa que el destino de un representante de
la palabra es congruente con \(y\) módulo \(3^a\).
[`visitante`](lean/Precision.lean) prueba que hay un inicio positivo
que llega exactamente a \(y\) con ese peso. Se toma el representante
binario \(r<2^l\) y se demuestra \(T^l r<3^a\). El visitante es
\(r+2^l\lfloor y/3^a\rfloor\). El orden estricto de precios permite
aplicar la [comparación anterior](../zorro20261213/cruce20261218/LATERALES.md#de-30-a-8192)
con el control de los inicios pequeños.

Además \(2^{20}<3^{13}\le3^{W-a}<2^{j-l}\). Luego \(l+21\le j\).
[`hasta46`](lean/Precision.lean) prueba la existencia con \(l\le25\).
La misma fuente verifica la monotonía en \(d\), la invariancia por
el módulo conocido y la precisión de los lados. El límite de 25
depende de \(W-d\ge13\). Una tabla que conozca más cifras iniciales
puede requerir visitantes más largos.

## Dos recorridos

* [Por signos](control/pesoInicial.cpp) se propagan las letras con sus
  dos hijos. Se eliminan prefijos del visitante de pendiente menor o
  igual a uno, pues el sufijo todavía llega al sitio con precio al
  menos igual. Para cada continuación y consulta el requisito de
  supervivencia es un umbral mínimo sobre \(w_{30}\).
* [Por enteros](control/sitios.cpp) se ensayan \(X=c+729i\) con
  \(0\le i<2^{16}\). Las paridades físicas se obtienen con \(T\).
  Para ambos signos finales se recuperan los signos hacia atrás. El
  precio sale de recorrer todas las palabras hasta 25. Si \(C\) es el
  sumando de la fórmula \(2^l T^l z=3^a z+C\), la consulta usa
  \(C/2^l\bmod3^a\). Se calcula \(C\) desde las posiciones impares
  antes de ninguna división.

Por coprimalidad y [Equilibrio](../zorro20261213/cruce20261218/lean/Equilibrio.lean)
cada estado de partida admite exactamente 65536 continuaciones con signo
de igual densidad. Las [11664 celdas](evidencia/33_final.csv) coinciden
[una por una](evidencia/34.txt). También coinciden los tres primeros
techos con la [inversión en Python](evidencia/32.txt).

| Techo \(D\) | Unidades pendientes a 46 |
| ---: | ---: |
| 6 | 5560654980936565674 |
| 7 | 5554905591326254895 |
| 8 | 5549367588841894103 |
| 10 | 5542387439807236020 |
| 13 | 5537272680035471422 |
| 16 | 5536726499363539545 |
| 19 | 5536717551217645657 |
| 22 | 5536717434495277599 |

[Todos los cortes](evidencia/33.csv). La disminución es de
23937546441288075 unidades. El techo 22 agota lo deducible de la
precisión inicial 6 y los 16 pasos nuevos por esta regla.

## Descontar las citas sobre los mismos orígenes

La [regla de las cinco casas](DESCUENTO.md) a \(k=3,\ldots,8\) conserva
2243, 433, 90, 18, 4 y 1 terminaciones con signo por casa. Su aporte
queda en 58847847009 unidades, con 253199772 ya absorbidas por los
precios adicionales. La [unión en la ciudad](APORTE.md) aporta lo mismo
en las mismas 6130 casas. Las dos construcciones son disjuntas en 16.
Se reutilizan las masas ternarias de F4-16 y F4-28 en ambas vías.
[Visita inversa](control/cruceCitas.py) y [enteros físicos](control/citasFisicas.cpp)
coinciden en [las dos precisiones](evidencia/37.txt).

La densidad de una unidad a 46 entre todos los positivos es
\(1/N\), con \(N=589824\cdot2^{31}3^{14}\). El piso conjunto es
\[
1-\frac{5536717434495277599-58847847009}{N}
  +\frac{5942576603}{14136003922769290985472}
=\frac{4707694971855129852455}{4712001307589763661824}.
\]
