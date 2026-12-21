# Leonas y Ratón · Familias enteras dentro del resto

F4-68 a F4-71 · 19 de diciembre de 2026 · [Estado](ESTADO.md) · [Criba de ceros](CEROS.md)

Escribimos \(P_r(t)=r+589824t\), con \(r\) en los [6800 padres](../zorro20261213/padres_tres_20261215.txt)
y \(t\in\mathbb N\) desde cero. Usamos el atajo \(T(x)=x/2\) en los pares
y \((3x+1)/2\) en los impares, también después de 1. La fecha cero es el
origen. El peso \(w_j\) cuenta entradas impares en los sitios de 0 a \(j-1\).
Los encuentros admiten relojes independientes. Todas las cotas de tiempo
de esta página están en pasos de \(T\).

## Qué contiene el resto en la fecha 389

Llamamos plena hasta \(H\) a una clase \(t=t_0+2^d q\), \(0\le t_0<2^d\),
en la que todos los \(q\ge0\) pasan la criba con signo hasta \(H\).
Se deja libre el signo terminal como en [F4-57](CEROS.md).
Esta propiedad sólo describe el filtro. Los números de la clase pueden
tener socio menor, bajar más tarde y llegar a 1.

| Peso al paso 16 | Resto de \(T^{16}r\) módulo 3 | Padres | Menor \(d\) | Clases plenas a ese ancho por padre |
|---:|---:|---:|---:|---:|
| 11 | 1 | 1055 | 235 | 1 |
| 11 | 2 | 1570 | 236 | 234 |
| 12 | 1 o 2 | 2465 | 234 | 1 |
| 13 | 1 o 2 | 1250 | 233 | 1 |
| 14 | 1 o 2 | 385 | 232 | 1 |
| 15 | 1 o 2 | 70 | 231 | 1 |
| 16 | 2 | 5 | 230 | 1 |

En particular, para \(r=212383\) hay \(234\cdot2^{137}\) clases
al ancho 373 que provienen sólo de los [234 prefijos
óptimos](evidencia/68_piloto.csv). Hay otras formas de pasar la criba.
La tabla [F4-68](evidencia/68.csv) cuenta primero los estados desde los
que ambos hijos pasan por inducción hacia atrás, luego las formas de llegar
a ellos. El [control](control/casillasAbiertas.py) reconstruye además
los parámetros del piloto por congruencias afines y coteja el signo
en los dos sentidos.

## Demostración del ancho mínimo

Fijar \(H=16+n\), \(c_j=\lfloor4961j/7863\rfloor+1\) y \(W=w_{16}(r)\).
Supongamos \(c_H>c_{H-1}\), \(K=c_H-W\ge2\) y \(K+2\le n\).
En cada nodo, añadir un bit al parámetro permite elegir exactamente una vez
cada paridad siguiente. Esto se debe al factor impar \(9\cdot3^{w_j}\)
de la traslación tras \(j=16+d\) pasos. Véanse
[las letras](../zorro20261213/cruce20261218/lean/Rastros.lean) y
[la formalización F4-69](lean/CasillasAbiertas.lean).

* De una clase plena a nivel \(d<n\) se puede seguir sólo por pares
  hasta \(H\). Su peso actual ya es al menos \(c_H\). En particular
  \(d\ge K\). Si faltan al menos dos pasos, tampoco puede quedar
  pendiente un signo. Dos pares seguidos lo harían fallar.
* A nivel \(K\) hace falta que las \(K\) letras nuevas sean impares.
  Después del primer impar hay resto 2 y el peso queda estrictamente
  por encima del umbral en todas esas entradas. Si \(W=11\) y se partió
  de resto 2, el signo pedido en 16 sigue pendiente. En los demás casos
  está libre. Con el signo libre y \(w=c_H>c_j\) para todo \(j<H\)
  se admiten todas las continuaciones.
* Para esa excepción basta poner \(K-1\) impares y después un par y un
  impar. El par conduce al resto 1, el impar resuelve el signo y se
  dispone de peso \(c_H\). Esto demuestra ambos mínimos. En 389,
  \(c_{388}=245\) y \(c_{389}=246\).

Para contar las clases óptimas de la excepción en 389, a los 236 pasos
añadidos como máximo uno puede ser par. Ningún par o un par al final
deja la petición abierta. Un par al principio la resuelve al siguiente
impar, pero \(w_{18}=12=c_{18}\) con resto 2 y se vuelve a pedir al pasar
a 19. Si se sitúa en \(i=1,\ldots,234\), numerando desde cero, al paso
\(17+i\) se tiene \(11+i\ge c_{17+i}\) y resto 1. Al paso siguiente
\(12+i>c_{18+i}\) y el signo ya está resuelto. En lo sucesivo la ventaja
se conserva hasta agotar los impares prefijados. Esto da exactamente 234.
La multiplicidad se justifica por escrito y por el doble recuento.
Lean prueba el ancho y la existencia en todos los saltos indicados.

## Por qué hace falta cambiar el plazo

Para **todo padre y toda fecha finita** existe al menos un parámetro
que pasa, eligiendo sólo impares a partir de la base. Incluso si se
limita a \(0\le t<2^d\), con \(d\ge3\), en cualquier fecha \(H\ge16+d\) con
\[
4961H<7863(d+9)
\]
hay un \(t\) de ese intervalo cuyas prolongaciones por múltiplos de
\(2^d\) pasan todas. Usar \(d-2\) impares, un par y un impar. El peso
es al menos \(11+d-1=d+10>c_H\) y no queda petición pendiente.
Se comprueba en `cota_plazo` y `algun_superviviente`. El parámetro puede
depender de \(H\). En particular \(H\) debe crecer al menos como
\(7863d/4961+O(1)\) para vaciar la banda. Permitir ese crecimiento es
compatible con el [criterio de F4-59](lean/ColaCeros.lean).

## Un plazo común para los primeros 21 bits en los 6800 padres

Entre los \(6800\cdot 2^{21}=14260633600\) orígenes \(P_r(t_0)\) con
\(0\le t_0<2^{21}\) se obtuvieron las siguientes cifras.

| Propiedad a fecha 389 | Orígenes | Padres representados | Última fecha de salida |
|---|---:|---:|---:|
| Todavía sin descenso estricto | 941 | 824 | 550 |
| Pasan además la criba con signo | 700 | 625 | 548 |

Los máximos se alcanzan en \(r=415515,\ t_0=1523668\). El origen
\(898696369947\) aún pasa al paso 547, sale al 548 y baja por primera
vez en 550, hasta \(887545773058\). El menor superviviente con signo
en 389 es \(1200991791\) y baja en 398. Se conservan los
[941 casos](evidencia/70.csv) y el [resumen por ancho](evidencia/70.txt).

En consecuencia para **todo** \(q\in\mathbb N\) y cada \(r,t_0\) del panel,

* \(P_r(t_0+2^{532}q)\) tiene un socio positivo menor,
* \(P_r(t_0+2^{534}q)\) llega a un valor menor en a lo sumo 550 pasos.

Para el primer punto, la ficha hasta 548 usa únicamente 532 bits después
del padre. El rechazo impide ser el mínimo de la clase de encuentro.
El segundo se obtiene elevando cada descenso en su propia fecha \(j\).
En efecto, al sumar \(2^j b\) a la entrada se suma \(3^{w_j}b\) al
destino. El descenso original implica \(3^{w_j}<2^j\).
Estos dos anchos de prolongación son suficientes. La optimalidad en el
panel se refiere a los plazos de la criba y del primer descenso.

## Alcance y reproducción

F4-70 usa dos enumeraciones externas. [La primera](control/ceros.cpp)
bifurca con los bits y comprueba la barrera en cada paso. [La
segunda](control/bloquesCeros.cpp) avanza por bloques de 13 pasos y
entrega también candidatos adicionales. [El cruce](control/familiasPadres.py)
recalcula con enteros ilimitados los casos entregados, incluidos los que
podrían desbordar, coteja \(3^{w_j}>2^j\) y la recta racional, y contrasta
el reloj clásico y los dos sentidos de lectura del signo. Como control
adicional \(t_0<128\) se evaluó directamente para todos los padres. El
máximo fue 376 en el padre 27135 con \(t_0=108\).

La única hipótesis de cobertura externa en [F4-71](lean/PlazoPadres.lean)
es `cubre`. Para cada par del panel o el peso cae bajo \(c_j\) en
\(16\le j\le389\), o ese par está en la tabla. Lean comprueba directamente
[los 941 primeros descensos](lean/DescensosPadres.lean), las dos fechas
del [ejemplo extremo](lean/EscalonPadres.lean) y su pertenencia al
conjunto de padres. Para pasar de la barrera a la caída se usa
[descenso_base](lean/PlazoPiloto.lean) cuando \(t_0>0\). Con \(t_0=0\)
sirve [la cota 167](../zorro20261213/BasesPadres.lean). Para la criba se
usa que todo estado aún vivo satisface \(w_j\ge c_j\) y
\(2^j\le3^{c_j}\) en \(0\le j\le550\). De ahí que una caída en
\(16\le j\le548\) fuerce descarte a más tardar en 548. Sólo el ejemplo
extremo requiere decidir el signo aparte para esa implicación.

Desde esta carpeta, `bash control/comprobarFechas.sh fechas` reproduce
el recuento corto y comprueba que el [generador](control/tablaPadres.py)
de la tabla reproduce el código Lean. El modo `padres` repite el panel
grande con [dos lanzamientos](control/lanzarPadres.py).
Para el modo `formal` véanse las [dependencias](FECHA_COMUN.md#reproducción)
y los [axiomas](evidencia/fechaAxiomas.txt).
