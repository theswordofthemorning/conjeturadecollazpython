# Dos subfamilias a distancia constante

[Inicio](README.md) · [La V de Omar](CodexBVDeOmar.md) · [El reloj de 18](CodexBOptimo18.md)

Elegimos primero una V con \(v>4,\ v\bmod18\in\{4,16\}\), dos
restos \(r,s\bmod589824\) y dos fechas clásicas \(m,n\ge239022\).
Los restos y las fechas pueden coincidir o ser diferentes.

**Demostrado en Lean.** Existen x e y tales que **para cada**
entero \(t\ge0\), si
\[
 X=x+9\cdot2^{m-18}t,\quad Y=y+9\cdot2^{n-18}t,\quad
 V=v+2\cdot3^{21}t ,
\]
se cumple todo lo siguiente.

* X e Y conservan los restos r y s. Para dos padres se han fijado
  \(m-34\) y \(n-34\) bits adicionales respectivamente, sin tritos
  adicionales. En efecto, \(9\cdot2^{m-18}=589824\cdot2^{m-34}\).
* Los dos caminos clásicos se encuentran por primera vez en V a
  las fechas m y n, llegando por \(2V\) y \((V-1)/3\). Es la única
  pareja de fechas con sitios iguales en el rectángulo cerrado.
* En el mapa T se cumple \(T^{m-18}X=T^{n-18}Y=V/2\). Los dos
  tramos usan exactamente 19 entradas impares.
* Si \(m=n\), el desplazamiento es idéntico en ambos orígenes.
  La diferencia con signo \(X-Y=x-y\) es constante y distinta de cero.

[Enunciados `paralelas` e `igual`](lean/CodexBVParalela.lean).

## Por qué la traslación funciona

El viajero de la entrada impar gasta un paso impar al entrar en V.
Para compensarlo se reserva antes un paso impar más en el otro
brazo. Con \(a=(v-1)/3\) se piden
\[
 T^{m-41}x=2^{21}(2v)\quad\text{con peso 19},\qquad
 T^{n-40}y=2^{21}a\quad\text{con peso 18}.
\]
Los cuatro pasos extra en el primer tramo bastan para agregar un
impar. Al terminar las divisiones y entrar en v tenemos el mismo
peso total. En el atajo, la mitad de la V se alcanza un paso
clásico después de v.

Sumar \(2^d b\) al origen de un tramo de T de longitud d y peso w
aumenta su destino en \(3^w b\), conservando las decisiones del
tramo. Al aplicarlo **antes** de las divisiones finales en cada
brazo se recuperan las dos ecuaciones altas, con V en vez de v.
Por eso se conserva también la primera reunión, que no se deduce
de la sola igualdad de los destinos.

[Equilibrar los relojes](lean/CodexBParEquilibrado.lean) ·
[Trasladar los dos brazos](lean/CodexBTrasladaPar.lean).

## Ejemplo con los padres 65535 y 524287

V inicial 16, fechas iguales a 239 022, profundidad adicional de
238 988 bits en cada padre. Con \(t=0\), los dos viajeros tienen
238 977 bits y la distancia tiene 238 973 bits. Bastan las fechas
de las entradas impares para describirlos exactamente.

| Brazo | Primeras 16 fechas | Últimas tres |
|---|---|---|
| Par | \(0,2,\ldots,30\) | 4457, 8223, 238997 |
| Impar | \(0,2,\ldots,30\) | 49927, 72305, 239021 |

En la fecha anterior a la cita están en 32 y 5 respectivamente.
El primer encuentro es el 16. Con \(t=1\) se mantienen las fechas
de la tabla y el primer encuentro pasa a 20 920 706 422.

**Recuento exacto.** El [programa](control/CodexBVParalela.py)
representa un tramo de divisiones sucesivas por su parte impar u
y un intervalo de exponentes e. La intersección de dos tramos
cuenta los exponentes comunes cuando coinciden los u. Así se examina
el rectángulo completo sin recorrer por separado cada par de fechas.
Se reconstruyen ambos enteros desde la lista de impares para
comprobar el cálculo en sentido inverso.

```sh
python3 -I -B control/CodexBVParalela.py --caso 16 65535 524287 239022 239022
```

[Cuatro casos y cuatro valores de t para cada uno](evidencia/CodexBVParalela.csv).
La construcción elige los orígenes, incluidos los bits por encima
del corte de los padres. La existencia de un par no decide el
descenso de un origen previamente fijado.

