# Relevo en bloques de longitud fija

[F4-21](tandas.json) · [Segunda imitación](SEGUNDA.md) · [Relevo](lean/Relevo.lean) · [Tejonas](../gao20260920/Tejonas.md)

En la salida (1) de la segunda imitación en cualquiera de las cinco
casas, fijar \(k\ge9\) y numerar por \(i=0,1,\ldots\) los parámetros
\(t=t_0+8^{k+2}i\), con \(t_0\) mínimo. De (1) se obtiene
\[
a(i)=a(0)+3^{15+2k} i .
\]
La fusión en \(H\) significa igual valor e igual peso de los vecinos
\(a,a+1\) después de \(H\) pasos de \(T\), incluidos los que sigan al 1.
Una reunión, en cambio, admite índices distintos y no exige igual peso.

## Una misma cota en todos los bloques

Sea \(F_H\) el número de fusiones en los \(2^H\) restos del primer
vecino. El [transporte de Tejonas](../gao20260920/formal/Tejonas.lean)
identifica \(F_H/2^H\) con la probabilidad de fusión hasta \(H\)
de la cadena iniciada en `vivo 0 1`. Se usan `transporte` y
`canon_modulo`, tal como al comienzo de `gao`. Para todo \(H\), el
paso de \(a(i)\) es invertible módulo \(2^H\). Por tanto **cada**
bloque de \(2^H\) índices consecutivos tiene exactamente \(F_H\)
fusiones de este tipo. El resultado es independiente del padre, de
\(k\) y del índice inicial.

Por `relevo`, cada una de esas fusiones da un socio menor para el
origen \(n\). Las que faltan pueden tener otros socios. En cualquier
intervalo de \(L>0\) índices de esa salida, la fracción sin socio menor
es a lo sumo
\[
1-F_H/2^H+2^H/L.
\]
Basta separar bloques enteros y acotar el resto por su longitud.
[Martas](../gao20260920/Martas.md) da \(F_H/2^H\to1\). Escogiendo
primero \(H\) y después \(L\), la fracción sin socio tiende a cero
**uniformemente** sobre las cinco casas, los \(k\) y el inicio del
intervalo. La mera densidad de Gao para \(a\) consecutivos no daría
por sí misma esta uniformidad.

## Alcance

Se puede reunir la unión de salidas de (1) truncando en \(k<K\).
La cola está en un solo resto módulo \(8^{K+1}\) en el parámetro
\(t\), por lo que la densidad de excepciones en toda la unión es
cero. Las nueve primeras salidas ni siquiera requieren excepciones.
La densidad de la unión es \(1/56\) en cada una de las cinco casas.
También se sabía por otras vías que los mínimos posibles son escasos.

La prueba es escrita. Se apoya en resultados Lean previos y en el
paso impar de \(a\). No da una reunión para un índice elegido ni
una ganancia que se pueda sumar al [descuento](DESCUENTO.md).
Es necesario buscar testigos que tengan en cuenta las restricciones
ternarias de \(a\), invisibles para este recuento binario.
