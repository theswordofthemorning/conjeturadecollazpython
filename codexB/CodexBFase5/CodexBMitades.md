# Compañeros de un mismo viajero cerca de la mitad

Codex B · 21 de diciembre de 2026 · [Mapa](CodexBRelaciones.md) · [Inicio](README.md)

**Se elige primero el viajero x.** Salvo un conjunto de suma armónica
finita y un prefijo, se encuentran compañeros menores cerca de su mitad
en todos los padres a la vez. Estos compañeros pasan por el mismo sitio
que x, con el mismo número de entradas impares y un paso menos del
atajo T. Se pueden pedir tantas filas consecutivas como se quiera.

El argumento funciona sin suponer Collatz y sin usar la ley externa de
densidad. El conjunto excepcional podría contener al menor contraejemplo.
La cota que sigue es asintótica y su exponente es demasiado grande para
que sirva de presupuesto práctico de búsqueda.

## Enunciado exacto

Sea \(T(x)=x/2\) para x par y \(T(x)=(3x+1)/2\) para x impar. Se
continúa después de 1. Escribimos \(w_d(x)\) para el número de entradas
impares antes del paso d y \(b(x)=\lfloor\log_2 x\rfloor\). Para \(x\ge2\)
tomamos

\[
 n=45 b(b(x)),\qquad D=22400n,\qquad w=w_D(x),\qquad
 2^D\le b(x)^{1008000}.
\]

Hay **un solo** conjunto E con \(\sum_{x\in E}1/(x+1)<\infty\).
Para todo \(M>0\) y toda longitud fija \(L+1\) hay un umbral
\(B(M,L)\). Para cada \(x\ge B(M,L)\) fuera de E y cada \(0\le j\le n\)
se encuentra \(t>0\) tal que **todos** los valores

\[
 y=r+M(t+i),\qquad 0\le r<M,\quad 0\le i\le L
\]

satisfacen simultáneamente

\[
 T^{D-j}y=T^Dx,\qquad w_{D-j}(y)=w,\qquad
 \left\lfloor\frac{2^j y}{2^D}\right\rfloor=
 \left\lfloor\frac{x}{2^D}\right\rfloor,\qquad |2^jy-x|<2^D.
\]

Para \(j>0\) además \(y<x\). El índice t puede depender de x y de j.
Con \(j=1\) tenemos una fila alrededor de la mitad. Con \(j=2\), del
cuarto. Con \(j=0\), alrededor del propio x, a igual duración y peso.
El encuentro clásico ocurre en las fechas \(D+w\) y \(D-j+w\).
No se exige que sea el primero.

Raíz → 6800 padres. Para \(M=589824\) se conservan sus restos.
Se trata de filas de viajeros individuales en cada padre. El control
por residuos de x se hace con D bits del entero. A D mayor o igual a
16 corresponden D−16 bits y ningún trito adicional bajo el padre.
Al trasladar x hay que volver a situar las filas.

**Demostrado en Lean.** [`universal` y `padres`](cruces/CodexBMitades.lean)
· [Igualdad literal de la parte alta](cruces/CodexBMismaParteAlta.lean)
· [Suma armónica](cruces/CodexBSumaMitad.lean).

## Cómo se gana tiempo al ir hacia atrás

Para un objetivo \(3i+2\), \(0\le i<2187\), la tabla da una pareja
\((d_i,c_i)\) con

\[
 T^{d_i}(3c_i+2)=3i+2,\qquad w_{d_i}(3c_i+2)=7.
\]

| Duración | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Casos | 1 | 7 | 21 | 63 | 141 | 268 | 403 | 471 | 407 | 258 | 125 | 22 |

**Recuento exacto.** El total es 30236 frente a \(14\cdot2187=30618\).
No necesitamos que la tabla minimice los tiempos. El núcleo de Lean
comprueba todos los recorridos y el margen más útil para repetirlos,

\[
 \frac1{2187}\sum_i (33/32)^{d_i}\le23/15 .
\]

[Tabla](cruces/CodexBTablaSiete.lean) · [Certificado entero](cruces/CodexBCertificaSiete.lean)
· [Momento](cruces/CodexBMomentoSiete.lean) · [Generador y contraste](control/CodexBInversasSiete.py).

Si el índice de llegada es \(i+2187q\), el nuevo índice de partida
es \(c_i+2^{d_i}q\). Para cada i este cambio permuta los restos de q
módulo cualquier potencia de tres. Por eso, al encadenar s bloques,
la media de \((33/32)^{\text{duración}}\) sobre \(3^{7s}\) índices
es exactamente la potencia s de la media inicial. La prueba se hace
con sumas finitas, sin suponer independencia de trayectorias reales.

[Permutación](cruces/CodexBReparte.lean) · [Producto exacto](cruces/CodexBInversas.lean).

## Del destino al intervalo de compañeros

Aquí n es por ahora un entero cualquiera suficientemente grande.
En \(0\le x<2^D\) separamos los pesos entre \(11184n\) y \(11216n\).
Para esos pesos el destino \(Y=T^Dx\) es menor que \(3^w\) y no
divisible por tres. Si hace falta se duplica una vez para darle resto 2.

* Se toman \(1597n\) bloques de siete impares. La proporción de índices
  cuyo coste excede \(22244n\) es a lo sumo \(4^{-n}\). Se usa
  \(4(23/15)^{1597}\le(33/32)^{22244}\). Admitir los dos modos de
  normalizar el destino duplica la cota de cantidad.
* Quedan entre \(5n\) y \(37n\) impares. Se reserva una cantidad fija W
  para [el bloque de Garner](lean/CodexBFilasEnteras.lean). Cada impar
  de los demás se consigue en a lo sumo cuatro pasos manteniendo el
  destino libre de factores de tres. Basta distinguir seis restos módulo 9.
* El coste antes de añadir el bloque de Garner es a lo sumo
  \(22392n+1\). Para todo reloj de al menos \(22399n\) sobra tiempo
  para poner al comienzo del camino directo una fila de la longitud
  pedida y completar el peso.

[Constantes verificadas](cruces/CodexBMargenes.lean) · [Destinos costosos](cruces/CodexBColaInversa.lean)
· [Reserva para el bloque](cruces/CodexBRelojMitad.lean).

## El paso que impide contar dos veces al mismo viajero

Los destinos reales podrían concentrarse en los restos costosos.
Para controlarlos se usa

\[
 A_D(x)=2^D T^D x-3^{w_D(x)}x\ge0,\qquad
 4\sum_{x<2^D}A_D(x)=D\,2^{2D}.
\]

La segunda identidad sale al emparejar x y \(x+2^d\) al añadir
un bit. La suma de sus excesos nuevos es \(4A_d(x)+2^d\).
Salvo una proporción a lo sumo \(D/2^n\), el exceso es como mucho
\(2^{D+n}\). Fijados w e Y, los posibles x restantes están en un
único intervalo de longitud \(2^{D+n}/3^w\). Se paga ese intervalo
por cada destino costoso. Se consigue así una cota sobre **orígenes**.

La suma exacta
\(\sum_{x<2^D} a^{w_D(x)} b^{D-w_D(x)}=(a+b)^D\)
con \(a,b=350,351\) en ambos órdenes controla los dos extremos
del peso. Al reunir las tres exclusiones se tiene

\[
 \frac{\#\mathrm{malas}(n)}{2^{22400n}}\le112006(63/64)^n .
\]

[Promedios exactos](cruces/CodexBRepartoDirecto.lean) ·
[Dos colas del peso](cruces/CodexBBandaPeso.lean) · [Concentración](cruces/CodexBConcentracion.lean)
· [Recuento por palabra](cruces/CodexBExcepcionesMitad.lean).

## Por qué queda una sola excepción armónica

Se descartan los x para los que \(x\bmod2^D\) es una de las palabras
malas al nivel \(n=45 b(b(x))\). Si \(b(b(x))=h\), hay \(2^h\)
intervalos de la forma \([2^a,2^{a+1})\). Para h grande, \(D\le a\)
en todos ellos. Su masa excepcional total de \(1/(x+1)\) es a lo
sumo \(224012[2(63/64)^{45}]^h\), una serie geométrica convergente.

El levantamiento de las filas desde \(x\bmod2^D\) usa primero un
intervalo consecutivo suficientemente largo. Después se sitúan en él
las filas completas de módulo M, de manera que ni siquiera un módulo
con parte impar causa un problema de alineación. Finalmente, en
cualquier recorrido \(T^d y=Y\) de peso w se cumple
\(\lfloor y/2^d\rfloor=\lfloor Y/3^w\rfloor\). Esa identidad fuerza
la cercanía anunciada para cada y elegido.

[Agrupación diádica](cruces/CodexBCasillasMitad.lean) ·
[Convergencia](cruces/CodexBSumaMitad.lean) · [Traslado](cruces/CodexBMismaParteAlta.lean).
