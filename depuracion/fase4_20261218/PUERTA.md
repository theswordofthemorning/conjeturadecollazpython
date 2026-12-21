# Vicuñas · La primera diferencia posible es 645

[Reserva](RESERVA.md) · [Coste de la reserva](COSTE_RESERVA.md) · [Salto](SALTO.md)

## F4-136. Mínimo sobre los 6800 representantes

Se conserva toda la notación de [Coste](COSTE_RESERVA.md).
En particular \(x=a+2^{16}3^{373}v\) y \(2^n\mid T^{16}x+1\).
Para todo \(j\le16+n\), \(0<y<x\), \(T^D y=T^j x\),
\[
                         D-j\ \ge\ 645.
\]
Para **cada** \(j\) en ese rango hay igualdad si y sólo si
\[
 \begin{split}
   r=a&=489583,\quad v\equiv6818501580835830\pmod {3^{34}},\\
   y+1&=2^{34}\frac{449702613671+2^{627}v+1}{3^{34}}.
 \end{split}
\]
En particular \(T^{645}y=x\). Hay infinitos ejemplos para todo
\(n\), por coprimalidad de \(3^{34}\) con \(2^n\). Es un extremo
sobre todos los padres. Para cualquiera de las otras 6799 filas
la desigualdad es estricta.

**Necesidad.** Se prolonga la igualdad hasta \(16+n\), lo que
conserva la diferencia. Escribir \(X=T^{16}x\). La extracción
de [Reserva](RESERVA.md) da un centro y un plazo \(t>0\) con
\[
 T^t y=z+2^L v,\quad D-j=t+L-16,\quad
 M=3^h(Y+1)-T^L z\ \in[1,2^h].
\]
Si \(h>0\) y \(M=1\), entonces \(T^{t+L}y+1=3^h(X+1)\).
Ambos lados, tras restar 1, empiezan con los \(n\) impares.
La razón de los valores aumentados en uno sigue siendo \(3^h\)
al terminar. La igualdad final es imposible.

Hasta \(L=627\) inclusive, la [tabla](evidencia/centros.csv)
sólo contiene ocho entradas excluidas así en 126055 y una
en \(489583\) con \(L=627,\,z=449702613671\).
Se tiene \(L\ge627\). Además \(v>0\) por F4-126 aplicada con
reserva arbitraria en \(v=0\). Para \(K=3000000+2^{16}3^{373}\),
\[
  y+1\le Kv,\qquad
 2^t\,2^{627}v\le2^t(T^t y+1)
       \le 3^{w_t(y)}y+3^t\le 3^tKv .
\]
La comparación \(3^{33}K<2^{33+627}\) exige \(t\ge34\).
Para la igualdad se necesitan \(L=627,t=34\). De
\(3^{33}K+3^{34}<2^{34+627}\) se deduce \(w_{34}(y)=34\).
La fórmula de la racha da el cociente y la congruencia del enunciado.

**Suficiencia.** La congruencia hace integral el cociente y da 34
entradas impares en \(y\). El término constante y la pendiente de
\(y\) son menores que los de \(x\). Con la semilla \(z\) anterior,
\(T^{611}z=489583,\ w_{611}(z)=373\). Al levantar por \(2^{627}v\)
resulta \(T^{611}(z+2^{627}v)=x\). Para esta dirección no hace
falta la restricción binaria sobre \(v\).

[PuertaPar](lean/PuertaPar.lean) comprueba la identidad y la
selección de \(v\) sin tablas externas. [CortePar](lean/CortePar.lean),
[AvancePar](lean/AvancePar.lean) y [MinimoPar](lean/MinimoPar.lean)
comprueban la necesidad y el bicondicional con las hipótesis de
`reserva`, `etiqueta` y `control`. Se descargan por los cálculos
externos de F4-118, F4-125 y F4-134.

## F4-137. Las demás identidades del tramo contado

De las 75 coincidencias, las 27 con \(h>0\) tienen \(M=1\).
Las otras 48 pertenecen a 20 padres. Para cada una se toma el
primer \(t\) tal que \(2^{L+t}<2^{16}3^{373+t}\). Se escoge
\[
 v\equiv-(z+1)2^{-L}\pmod {3^t},\qquad
 y+1=2^t(z+2^Lv+1)/3^t.
\]
[Las comprobaciones enteras](control/identidadesPar.py) incluyen
\(2^t(z+1)<3^ta\), de modo que \(0<y<x\), y dan
\(T^{t+L}y=T^{16}x\) por peso y traslación.

| Diferencia de fechas | 645 | 648 | 651 | 653 | 656 |
|---|---:|---:|---:|---:|---:|
| Filas | 1 | 9 | 31 | 4 | 3 |

Para esa pareja **con esa diferencia**, se anota el primer
\(0\le j\le16\) con \(T^j a=T^{L-16+j}z\). La primera igualdad
es la misma para todos los levantamientos. En efecto, si se
igualan dos sitios, los pesos que faltan hasta la reunión conocida
son iguales. Se pueden restar de los pesos totales, tanto para
los valores iniciales como para los levantados porque el peso de
cada prefijo se conserva. Así coinciden las pendientes en la fecha
que se compara y la igualdad depende sólo de los términos constantes.
En [25 de las 48 filas](evidencia/visitas.csv) ya vale en \(j=0\).
Las otras fechas están entre 1 y 11. Otro socio u otra diferencia
pueden mejorar esas fechas.
