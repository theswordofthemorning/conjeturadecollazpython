# Vicuñas · Dos salidas tras una racha impar

[Reserva](RESERVA.md) · [Coste](COSTE_RESERVA.md) · [Puerta](PUERTA.md) ·
[Huellas](HUELLAS.md) · [Dos salidas por padre](DOS.md)

El atajo \(T\) divide el par por 2 y envía el impar a \((3x+1)/2\).
Se sigue después del 1. \(H(x)\) es la primera fecha \(j\ge0\)
tal que \(T^j x=T^D y\) para algún \(0<y<x, D\ge0\), o infinito.
En toda esta nota,
\[
 a=524287,\quad x=a+2^{16}3^{373}v,\quad v\ge0,\quad
 s=\nu_2(x+1)\ge16,\quad n=s-16 .
\]
Se parte de \(t_0=0\). En [F4-118](evidencia/118.csv) la fila del
mismo padre parte de \(t_0=1\).

## F4-138. Los vecinos y la fecha que falta

Si \(x+1=2^s u\) con \(s\ge1,\ u\) impar, escribir
\(U=T^s x=3^s u-1\). Los vecinos \(x-1\) y \(3x+2\)
llegan tras \(s\) pasos a \((U-2)/3\) y \(3U+2\).
El primero empieza con una división por dos. Los otros pasos
hasta \(s\) son impares. El segundo tiene los \(s\) impares.
Por cálculo de dos pasos, si \(U\equiv0\bmod4\), entonces
\(T^2 U=T^2((U-2)/3)\). Si \(U\equiv2\bmod4\), se tiene
\(T^2 U=T^2(3U+2)\).

Además \(U\) es par de resto 2 módulo 3. \(T U\) tiene por única
preimagen positiva a \(U\), pues \(T U\equiv1\bmod3\).
Para \(s\ge2\), \(T U>x\). Un encuentro en \(s+1\) se puede
retroceder un paso y por tanto **\(H(x)\ne s+1\)**.

## F4-139. Una reunión para cada parámetro

El socio derecho es
\[
 y_R=459759+2^{38}3^{359}v<x,\qquad T^{22}y_R=3x+2 .
\]
Se comprueban \(T^{22}459759=1572863\), peso 15 y
\(2^{22}<3^{14}\). La traslación por bloques y F4-138 dan
\[
 H(x)\le s+2\quad\text{para todo }v .
\]
Sirve \(y=x-1\) con \(D=s+2\) si \(4\mid U\), y \(y=y_R\)
con \(D=22+s+2\) en el otro caso. [SaltoPar](lean/SaltoPar.lean)
comprueba estas identidades sin hipótesis de censo.

## F4-140. La excepción que permite aplicar la reserva

Aquí \(Y=T^{16}a=344373767,\ W=16\). Hay orígenes menores que
\(a\) que llegan a \(3Y+2\). Es el extremo \(M=1\) de la
banda con \(h=1\). [La incompatibilidad de F4-136](PUERTA.md)
vale para cualquier \(h>0\) y también al restar la pendiente del
tramo inicial. Basta exigir las dos condiciones de [Reserva](RESERVA.md)
en los impactos restantes. Por ello se mantienen (2) a (6) en esta
fila con los centros utilizables. [UtilPar](lean/UtilPar.lean) y
[VentanaUtil](lean/VentanaUtil.lean) formalizan la extracción y la ventana.

[El núcleo](lean/BordeUtil.lean) examina los tramos hasta la primera
caída para \(2\le z<524287\). [Por inducción](lean/FueraUtil.lean)
se excluyen **todas** las visitas desde \(0<z<a\) a las bandas
utilizables. Las bandas de \(h\ge4\) empiezan al menos en
27894275192. En \(a\le z<2^{16}(Y+1)/3^{16}\) sólo cabe \(a\).
El único impacto útil se da en 16 antes de su caída en 56.
[Un control por clausura](control/porSalto.py) reúne 833114 sitios
distintos de las órbitas menores. También verifica la mayor fecha
de primera caída, 173 en 381727, y los 1828055 pasos de todos los
tramos. [Resultados](evidencia/porSalto.csv).

En \(v=0\), la reserva arbitraria excluye cualquier reunión hasta
\(s=19\). F4-138 y F4-139 dan **\(H(524287)=21\)**, en 871696100.
[La prueba de la fecha](lean/BarreraDoble.lean) tampoco requiere
los censos numéricos externos.

## F4-141. Cuántos se reúnen justo en el salto

Para cada \(s\ge16\) se toma densidad natural en los \(v\) que
dan **exactamente** ese valor de \(s\). Es una clase módulo
\(2^{s-15}\). Se aplica [F4-133](COSTE_RESERVA.md) con la
[etiqueta](evidencia/etiquetaD.csv) de esta fila, coste 2588808786
en unidades de \(2^{-47}\) y corte 636. Los dos recorridos de los
853341357 pares \((L,z)\) con \(z\) impar dejan 3809 con destino
mayor que 2 y 3042 de éstos con peso al menos 384. Se incluyen en
el coste las seis coincidencias, incluso las cuatro incompatibles.
La [cota](evidencia/cotasD.csv) para \(H\le s\) es
\(7720545/10^{15}\). Por F4-138 y F4-139,
\[
           \Pr(H(x)=s+2\mid\nu_2(x+1)=s)>99{,}9999992\,\%.
\]
[Detalle](evidencia/resumenD.csv) · [Centros](evidencia/centrosD.csv) ·
[Control de la ventana](control/costeSalto.py).
Se reproduce con `bash control/comprobarEspera.sh salto` desde fase 4.
El paso a densidad y los censos de esta sección son externos a Lean.

## F4-142. El mínimo anterior al salto

Si \(0<y<x,\ T^D y=T^j x,\ j\le s+1\), entonces \(D-j\ge667\).
Para la igualdad hay exactamente estas dos posibilidades.

| \(z\) | \(v\bmod 3^{48}\) |
|---:|---:|
| 123284301315487 | 36433257146539181743835 |
| 123284424529481 | 43508711719519843125678 |

En cada fila \(y+1=2^{48}(z+2^{635}v+1)/3^{48}\).
Se cumple \(T^{667}y=x\) gracias a \(T^{619}z=a,\ w_{619}(z)=373\).
Las dos clases son disjuntas y se cruzan con cada condición de
\(s\) exacto. Por ello **\(H=0\)** tiene densidad relativa al
menos \(2/3^{48}\) en cada una de las condiciones de \(s\).

Para la necesidad se lleva la reunión a \(s\), usando F4-138 si
\(j=s+1\). Los dos centros utilizables con \(L\le635\) están en
\(L=635\). En la [comparación de F4-136](PUERTA.md) se sustituye
627 por 635 y 34 por 48. Para el mismo \(K\),
\(3^{47}K<2^{47+635}\) y \(3^{47}K+3^{48}<2^{48+635}\).
Se requieren al menos 48 pasos iniciales y, en la igualdad, todos
son impares. Así se obtienen las [dos congruencias](evidencia/visitasD.csv).

[IngresosPar](lean/IngresosPar.lean) acredita la suficiencia de
ambos accesos por sí sola. [AvancePar](lean/AvancePar.lean),
[BarreraDoble](lean/BarreraDoble.lean) y [MinimoDoble](lean/MinimoDoble.lean)
prueban la necesidad y la equivalencia bajo las hipótesis
`etiqueta` y `censado` verificadas por los recorridos de F4-141.
