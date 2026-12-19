# Se puede elegir un miembro diferente en cada bloque

[Progresiones largas](PROGRESIONES.md) · [Ley del mínimo](LEY.md) · [Lector](VELOCIDAD.md)

Distinguir dos libertades. En esta nota se permite cambiar el resto
**para cada observación**. En [progresiones largas](PROGRESIONES.md)
el paso y el resto son comunes a las N observaciones y se pueden
volver a elegir para otra N. Esto último permite pasos mayores.

Para \(N>0,\ A=A(N)>0\) tomar

\[
 z_i=A i+R(N,i),\qquad 0\le i<N,\quad 0\le R(N,i)<A.
\]

Sea F una propiedad conservada de y a \(T(y)\) para todo \(y\ge M\)
con M fijo. T es el mapa con atajo. Si F tiene densidad común p en
toda progresión fija y

\[
 (\lfloor\log_2 A\rfloor+2)/\sqrt{\lfloor\log_2 N\rfloor}\longrightarrow 0,
\]

la frecuencia de F en los \(z_i\) tiende a p para **cualquier** elección
de los restos, incluso mirando antes los datos. Las hipótesis sobre los
tamaños son asintóticas.

En particular se puede tomar

\[
 z_i=P(N,i)+589824\big(B(N,i)+2^{D(N)}i\big)
\]

con \(P(N,i)\) cualquier padre de Ratón, \(B(N,i)<2^{D(N)}\)
natural y \(D(N)=o(\sqrt{\log N})\). Se elige una sola muestra por
bloque. Así se conservan los límites de visitas bajo \(2^{547}\) y
\(2^{640}\), los de las [listas de mínimos](LEY.md), la carga de cada
padre y la densidad de llegada a 1, cuyo valor sigue abierto.
[PadresMoviles](lean/PadresMoviles.lean), en particular `subfamilia`.

## La comparación con el bloque de al lado

Supongamos que \(U(x)\) implica \(V(y)\) siempre que
\(2^{Ck}\le x\le y\le3x\) y el lector común de \(x,y\) haya dado
un solo estado a los k pasos. Con \(C\ge1,\ 2^{2Ck}\le N\)
la proporción de U en \([0,AN)\) no supera la frecuencia elegida de V
más

\[
 \frac2N+2^{-Ck}+2\mu_1(A_{\lfloor\log_2 A\rfloor+2},k),
\]

donde \(A_n\) es el conjunto de formas de [Listas](LISTAS.md).
Se compara cada x de un bloque con el elegido del siguiente. La
diferencia está entre 1 y \(2A-1\). Se cubren el arranque, el cambio
del último bloque y un período incompleto. Para la aplicación a F
se usa \(C=M+1\), tanto para F como para su complemento. Con
\(k=\lfloor\lfloor\log_2 N\rfloor/(2C)\rfloor\), la cota de un
estado de la lista hace tender a cero el último término.

[BloqueMovil](lean/BloqueMovil.lean), [PrecioMovil](lean/PrecioMovil.lean),
[PasoVariable](lean/PasoVariable.lean) y [Elegidas](lean/Elegidas.lean).

La misma comparación transporta perfiles de llegada por los dos
relojes. Antes de la uve se paga un error proporcional a k. Desde la
uve se comparte el recorrido con igual reloj clásico al corte, por la
igualdad de exponentes y el nivel inicial cero. Las dos conclusiones
de [velocidad](VELOCIDAD.md) sobreviven, incluida la convergencia
en variación total del lector largo. Véanse [RelojMovil](lean/RelojMovil.lean),
[AterrizajeMovil](lean/AterrizajeMovil.lean) y
[LectorMovil](lean/LectorMovil.lean).

## Qué pasa en una muestra pequeña

Con \(N=4096,\ A=16\) se observó si se visita el 10 en T, incluida la
fecha cero. El 0 queda fuera y el ciclo del 1 ya no pasa por 10.
Cada origen positivo dio una respuesta antes de agotar 1024 pasos.
Elegir un resto común produjo entre 3.815 y 3.850 aciertos.
Elegir en cada bloque el peor o mejor resto produjo entre 2.875 y
4.095 aciertos. El total en las 65.536 entradas fue 61.416.
La convergencia asintótica permite estas diferencias finitas.

[Datos](evidencia/progresiones.txt) · [Control y reproducción](PROGRESIONES.md).
