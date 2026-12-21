# Ratón y Leonas · Dónde empezar a contar dentro de cada padre

[Fase 4](ESTADO.md) · [Ventajas](VENTAJAS.md) · [Reserva](RESERVA.md)

Sea \(T\) el atajo, \(T x=x/2\) para el par y \(T x=(3x+1)/2\)
para el impar positivo. Se continúa después de 1. Llamamos \(w_i(x)\)
al número de impares entre las entradas de fechas \(0,\ldots,i-1\).
Para un destino \(Y>0\) se emplean las bandas de enteros
\[
 I_h(Y)=[3^h(Y+1)-2^h,\;3^h(Y+1)),\qquad h\ge0.
\]
Las bandas son disjuntas. \(I_0(Y)\) contiene sólo a \(Y\).
El extremo izquierdo crece con \(h\).

## F4-115 y F4-116. Dos fechas en los padres de peso 16

El [primer control](control/bordesPar.py) forma el conjunto de todas
las imágenes, incluidas las iniciales, de \(1\le z<r\). Lo hace a
la vez por órbitas y por alturas, y compara la búsqueda por bandas
con el filtro de cada destino. Para \(Y=r\), de los cinco padres de
peso 16 sólo el último tiene un impacto. [Tabla](evidencia/115.csv).

| \(r\) | Sitios distintos | Impactos en la unión |
|---:|---:|---:|
| 65535 | 104127 | 0 |
| 262143 | 416524 | 0 |
| 327679 | 520472 | 0 |
| 458751 | 729031 | 0 |
| 524287 | 833114 | 1 |

Ese impacto es \(T^{22}(459759)=1572863=3\cdot524287+2\), con
15 impares. Por levantamiento de palabras, para todo \(v\ge0\),
\[
 x=524287+589824\cdot3^{12}v,\quad y=459759+2^{38}v,\qquad
 0<y<x,\qquad T^{22}y=3x+2.
\]
Por la [ley de dos destinos](../zorro20261213/DOS_DESTINOS.md),
\(x\) admite algún socio positivo menor. La fecha de la visita al
vecino es 22. La fecha de reunión con el origen puede variar.

Para \(r=65535\), [BordesPar](lean/BordesPar.lean) y
[FueraBordes](lean/FueraBordes.lean) certifican en el núcleo la
exclusión de todas las bandas para **ambos** \(Y=r\) e
\(Y=T^{16}r=43046720\), todo \(0<z<r\) y toda fecha.
Se desciende por inducción fuerte en \(z\). Para \(2\le z<65535\)
se comprueban las entradas antes de la primera caída y que ésta
ocurre en como máximo 135 pasos. Son 227750 entradas en total en
el control externo y el máximo se alcanza en 35655. El ciclo de 1
se trata aparte. En los bloques enteros se impone además un techo
que permite descartar de una vez \(h\ge8\) y \(h\ge2\),
respectivamente. La [prueba para 65535](lean/PadrePar.lean) añade el
propio origen. En su paso 48 ya está en 47939 y antes sólo en la
fecha 16 llega siquiera al segundo destino o por encima de él.

## F4-117 y F4-118. Desplazar el representante

En cada uno de los [6800 padres](../zorro20261213/padres_tres_20261215.txt)
se toma \(a=r+589824t_0\), \(Y=T^{16}a\), \(W=w_{16}(a)\).
Se pide que **ningún** \(0<z<a\) toque una banda de \(Y\) en fecha
alguna. Se conservan todos los padres con su parámetro original.
No basta con comprobar el primer destino ni con cambiar de residuo.
La [tabla](evidencia/118.csv) da el primer \(t_0\) que sirve.

| \(t_0\) | Padres |
|---:|---:|
| 0 | 5889 |
| 1 | 778 |
| 2 | 124 |
| 3 | 7 |
| 4 | 2 |

En los dos últimos casos el paso 3 todavía falla. Se trata de
\(r=111007,533575\) con \(a=2470303,2892871\). Todos los
representantes tienen \(3\le a\le2892871\) y \(11\le W\le16\).

* [Python](control/representantesPar.py) incorpora los \(z\) en orden
  creciente hasta cada origen solicitado. Para en el primer valor
  ya conocido. La unión construida es cerrada por \(T\) y cubre
  también las fechas posteriores. Basta probar bandas hasta que su
  inicio supere el máximo de esa unión.
* [C++](control/representantesPar.cpp) conserva los pares de sitio y
  origen hasta la primera caída. Ordena por sitio. Para cada banda se
  comprueba si aparece algún par con origen menor que \(a\). Las
  entradas posteriores a la caída ya aparecen con origen más pequeño
  por inducción. Se incluyen 1 y 2 desde el comienzo.

## F4-125. Hasta el extremo superior exacto

Para
\[
 \kappa=2^{16}/3^W,\qquad A=\kappa(Y+1)
\]
se examinan también \(a\le z<A\), con extremo entero
\(\lfloor(2^{16}(Y+1)-1)/3^W\rfloor\).
Hay respectivamente 5, 5335, 1455 y 5 representantes para los
que este intervalo tiene 1, 2, 3 y 4 enteros. Entre los 15060
inicios se cuentan 1418284 pasos hasta 1 y una cima máxima de
45119577824. En cada fila hay **un solo** impacto, \(z=a\),
fecha 16 y \(h=0\). [Datos](evidencia/125.csv) ·
[Recorrido directo](control/ampliarPar.py) ·
[Segundo control](control/ampliarPar.cpp).

En particular, si \(z>0,\ T^\nu z\in I_h(Y)\), entonces
\[
 z\ge a,\qquad
 z<A\ \Longrightarrow\
             2^{16}3^{w_\nu(z)}\le2^\nu3^{W+h}.
\]
En el único caso relevante de la segunda proposición hay igualdad.
Ésta es la propiedad `reserva` de [ReservaPar](lean/ReservaPar.lean).
La primera parte basta para `separa` de [RelojesPar](lean/RelojesPar.lean).
En 65535 ambas se comprueban sin premisas externas en Lean. Para los
6800 se usa el cotejo entero de las dos rutas anteriores.

Para reproducir estos controles desde esta carpeta se ejecuta
`bash control/comprobarReserva.sh representantes`. La comprobación
formal y las rutas de objetos se detallan en [Reserva](RESERVA.md).
