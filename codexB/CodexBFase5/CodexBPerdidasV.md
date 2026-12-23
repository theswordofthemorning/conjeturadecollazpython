# Qué ocurre si seguimos siempre al mismo viajero

[Inicio](README.md) · [Árboles ordenados](CodexBOrdenV.md) · [Qué vuelve](CodexBCapasV.md) · [El factor de clase](CodexBConstanteClase.md)

**Demostrado en Lean.** Para cada \(x>0\) existe \(A_x>0\) tal que,
si P es cualquier récord físico de x y \(P\ge A_x128^h\), el árbol
de primeras llegadas a P contiene por lo menos

* \(4^h\) cimas distintas \(z\equiv2\bmod 6\), con la misma fecha y
  el mismo peso al llegar a P, cuyo precio total es menor que uno,
* sus \(4^h\) pies admisibles distintos, uno bajo cada cima.

Las \(2\cdot4^h\) entradas desaparecen en las [copias profundas](CodexBPoda.md).
Todas las cimas construidas pasan por un mismo sitio del recorrido
de x, elegido antes de fijar P. [Cimas](lean/CodexBPerdidasV.lean)
y [pies](lean/CodexBPiesPerdidos.lean).

Para x fijo es una cota inferior de orden \(P^{2/7}\) al elegir
\(h=\lfloor\log_{128}(P/A_x)\rfloor\). La constante depende de x.
La proposición es finita. Si x deja de batir récords antes de llegar
al umbral, no afirma que existan tales alturas.

## Cómo aparecen tantas cimas con el mismo reloj

Conviene situarse en un sitio \(y\) del recorrido primo con 3.
Sirve la primera llegada de resto 2 tras dar un paso impar.
A partir de un techo fijo los récords de x pasan por y. Si la fecha
desde y es j y el peso w, el término aditivo de los impares da
\[
 1+\frac1{3y}\ \le\ \frac{2^jP}{3^wy}\ \le\ 2^{620}
 \qquad(P>y).
\]
El primer +1 produce el margen inferior. Para el superior se usa
la suma de recíprocos de fase 4 sobre un tramo sin repeticiones.
La constante está elegida por comodidad.
[Logaritmo](lean/CodexBLogPrecio.lean) y [cota](lean/CodexBAlturaPrecio.lean).

Buscamos un camino previo hasta y de fecha d y peso k que satisfaga
\[
 1<\frac{2^{d+j}}{3^{k+w}}<1+\frac1{3y}.
\]
La primera desigualdad hace que la llegada a P pierda frente a la
fecha cero. La segunda garantiza \(2^dy<3^kP\). Hace falta controlar
también las alturas intermedias.

En el cálculo inverso se puede retroceder de un sitio q primo con tres
a un impar u primo con tres mediante \(3u+1=2^a q\). Hay dos alternativas
con a a lo sumo 4 y 6, respectivamente, que dejan tritos distintos.
Se obtienen mirando q módulo nueve. El último bloque de la construcción
inversa usa al menos ocho pasos y fija el resto inicial 2 módulo seis
mediante divisiones adicionales por dos en el recorrido directo.
[Alternativas](lean/CodexBDosEntradas.lean) y [construcción](lean/CodexBTroncoPar.lean).

Con \(k=2h+2+t\) bastan \(d\ge10h+12+6t\). De las primeras \(2h+1\)
elecciones se permiten como máximo h de coste alto. Por simetría quedan
\(2^{2h}=4^h\) palabras. Se permiten t elecciones más y queda espacio
para el último bloque. Los sitios construidos son distintos porque
dos elecciones diferentes dan distintas fechas del mismo paso impar
contado desde el final. En todas las ramas, cada altura intermedia es
a lo sumo \(2^dy/3^k<P\) y el precio de todo prefijo hasta y es a lo
sumo uno. [Recuento y extensión](lean/CodexBRamasPares.lean).

Para ajustar la fracción se encuentran primero dos potencias próximas
por casillas. Al multiplicar repetidamente por su cociente se cruza
el extremo deseado con un error relativo controlado. El número t de
impares adicionales queda acotado en función de y. Para que d tenga
el tamaño requerido se combina \(3^{2h}\ge 2^{3h}\) con el factor
\(128^h=2^{7h}\) de la altura. [Potencias](lean/CodexBDosPotencias.lean),
[ventana](lean/CodexBVentanaPotencias.lean) y [ajuste](lean/CodexBAjustaRamas.lean).

Por último, si falla un sufijo, falla también cualquier camino más largo
que lo contenga como sufijo. El pie de una cima par solo le antepone
una subida de impares, de modo que llega sin rebasar P. Su nombre
también falta. Como los pies son impares y las cimas son pares, los
dos conjuntos son disjuntos.

## Dos escalas de la misma carretera

Entre todas las alturas, las que presentan siquiera una inversión
tienen [densidad cero](CodexBOrdenV.md). Al seguir un solo x que escape,
**cada récord físico suficientemente alto** tendría muchas entradas
perdidas y por tanto una inversión. Esa concentración es compatible
con la densidad cero, porque los récords de un origen fijo no tienen
por qué ser frecuentes entre todas las alturas.

