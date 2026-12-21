# Leonas y Vicuñas · Todas las reuniones a igual fecha e igual peso hasta 34

[Patrón](PATRON.md) · [Vecino](VECINO.md) · [Continuaciones](CONTINUACIONES.md) · [Dos salidas ternarias](DERECHA.md)

Se mantiene el atajo \(T\) y la noción de mínimo de [F4-213](CONTINUACIONES.md).
Para cada uno de los [6800 padres](../zorro20261213/padres_tres_20261215.txt)
se escribe \(x=r+589824t\), con \(t\) natural. Una casilla binaria
fija \(t\bmod2^{373}\). Un socio es un \(0<y<x\) que llega a un
sitio de la órbita de \(x\), con ambos índices libres. En la búsqueda
nueva se imponen dos igualdades adicionales al socio.

## F4-216. Reducción exacta a representantes

Escribir \(x=a+2^j u,\ y=b+2^j v\) con \(0\le a,b<2^j\).
Decir que \(x,y\) coinciden en \(j\) significa aquí que
\(w_j(x)=w_j(y)\) y \(T^j x=T^j y\). Entonces
\[
 x,y\text{ coinciden en }j
 \quad\Longleftrightarrow\quad
 a,b\text{ coinciden en }j\ \ \text{y}\ \ u=v.
\]
En efecto, elevar el representante por \(2^j u\) conserva el peso
\(w=w_j(a)\) y aumenta el destino en \(3^w u\). Como \(T^j a<3^w\)
por [Precision.porDebajo](lean/Precision.lean), si coinciden se
leen los mismos cociente y resto. Un socio positivo menor existe
exactamente cuando existe uno para el representante. El representante
0 sólo se reúne con 0 a igualdad de pesos. Una coincidencia anterior
se mantiene en todas las fechas posteriores.

Además, si \(y<x\) y coinciden en \(j\),
\[
     x-y < 2^{j-w}.
\]
Para verlo, \(3^w x\le2^j T^j x\) y
\(2^j 2^w(T^j y+1)\le3^w(2^w y+2^j)\). Esta última desigualdad
se prueba por inducción en \(j\). Si el primer bit es 0 basta
multiplicar la cota de la cola por dos. Si es 1 se usa
\(2Ty=3y+1\) y que el peso de la cola no excede su longitud.
[EncuentroDeIguales](lean/EncuentroDeIguales.lean) prueba la
equivalencia, la existencia del socio menor y la distancia.

## F4-217. Doble búsqueda a fecha 34

Se leen las 1360 cabeceras \(a\bmod2^{16}\) diferentes. En todas,
\(11\le w_{16}\le16\). Al entrar en el sitio 16 se conoce
\(T^{16}a\bmod3^{10}\), porque cambiar la parte alta de \(a\)
sólo añade un múltiplo de \(3^{w_{16}}\). Se aplican signo, peso
y los cuatro controles de [F4-213](CONTINUACIONES.md) hasta leer
el bit de índice 33. En esta búsqueda se aplaza el descuento del
vecino. Antes del control directo del sitio 34 quedan **85 906 436**
representantes \(a<2^{34}\) con \(w=w_{34}(a)\ge22\).
Para cada uno se busca el menor \(b\) que tiene el mismo par
\((w,Z)\), \(Z=T^{34}a\). El competidor puede venir de cualquier
cabecera y no necesita pasar filtro alguno.

1. [Separación 24 y 10](control/iguales34.cpp). Para cada peso
   \(i\ge12\) de la primera parte, tabular el menor representante
   \(d<2^{24}\) por destino. Para cada \(c<2^{10}\), de peso \(p\)
   y destino \(t_c\) a fecha 10, exigir \(Z\equiv t_c\bmod 3^p\).
   El sitio en 24 tiene que ser \(m=c+2^{10}(Z-t_c)/3^p\).
   Buscar \(d\) de peso \(i=w-p\) con destino \(m\bmod3^i\).
   El candidato es \(d+2^{24}\lfloor m/3^i\rfloor\). Se minimiza
   entre todas las colas compatibles.
2. [Dos mitades de 17](control/dosMitades34.cpp). Para todas las
   parejas de representantes \(d,c<2^{17}\) con pesos \(i,p\)
   y destinos \(s,t_c\), \(i+p\ge22\), resolver
   \(q=(c-s)3^{-i}\bmod2^{17}\). El origen
   \(d+2^{17}q\) lleva a
   \(t_c+3^p\lfloor(s+3^i q)/2^{17}\rfloor\). Se recorren
   \(\sum_{w=22}^{34}\binom{34}w=1043243132\) palabras. Se conserva
   el menor origen de cada par solicitado.

En ambos métodos se comparan las claves enteras completas. Los
intermedios de la inversión más grande caben en 64 bits sin signo,
pues \(2^{10}3^{34}<2^{64}\). Los dos archivos ordenados de
**433 896** pares con \(b<a\) coinciden byte a byte
([huella](evidencia/pares34.sha256)). Incluyen
\(16906889895\to16906889892\) de [F4-111](PATRON.md).

## F4-218. Descuento sin solapes y cruce con las cifras ternarias

Desde la tabla de continuaciones de 389 se suman los dos hijos de
cada estado hacia atrás. El resto ternario se actualiza como en
[F4-157](ALTURA.md). Para la única cabecera de peso 16 se aplica
además el autómata de \(x-1\) hasta 68 inclusive. Se conservan
por separado las [1360 cuentas sin los pares](evidencia/extremosAltura.csv)
y los [descuentos](evidencia/saldo34.csv). Los 433 896 prefijos
son disjuntos. Hay 128 424 ya retirados por el vecino al llegar a
34. Para los que aún compiten con el vecino se propaga el estado
conjunto de 34 a 68, descontando sólo las continuaciones que
habrían sobrevivido. De las 523 cabeceras con pares, 331 ganan
alguna casilla. El descuento anterior de F4-111 ya está incluido.

Peso de entrada | Cabeceras | Máximo abierto por millón, redondeado arriba
---:|---:|---:
11 | 525 | 0,007955
12 | 493 | 0,032107
13 | 250 | 0,082607
14 | 77 | 0,185367
15 | 14 | 0,383379
16 | 1 | 0,476265

Sea \(B_r\) el número abierto después de estas restas. Al fijar
además \(t\bmod3^b\), \(0\le b\le14\), el teorema chino del resto
da exactamente \(B_r L_r(b)\) casillas que los filtros dejan sin
resolver, de \(2^{373}3^b\). Para los cinco padres de peso 16,
\(L_r(b)\) es \(3^b\) menos la [unión de las dos salidas](evidencia/derecha.csv).
Para los demás, se usan hasta 12 cifras de [F4-76](evidencia/76.csv),
repitiendo cada clase libre \(3^{b-12}\) veces cuando \(b>12\).
Se cotejan además por padre el descuento de F4-111 y, por totales,
el cálculo de [F4-159](evidencia/unionAltura.csv).

En la [cuenta exacta](evidencia/unionCierre.csv) quedan clases
abiertas en los 6800 padres. Las coberturas de abajo se redondean
hacia abajo como desigualdades estrictas. La media pesa igual cada padre.

Cifras ternarias | Padre de máximo resto, menor en caso de empate | Cobertura por padre | Cobertura media
---:|---:|---:|---:
0 | 65535 | >99,99995237 % | >99,99999563 %
14 | 327679 | >99,99995518 % | >99,99999614 %

Son **certificados suficientes** de reunión con un menor. Para
universalizar la inducción habría que tratar también lo que queda.
La [cantidad de continuaciones](CONTINUACIONES.md) se conserva
dentro de cada casilla mixta abierta, ya que fijar el resto ternario
de \(t\) deja disponibles todas las extensiones binarias finitas.

### Reproducción

Desde esta carpeta, con Python 3 y g++ con OpenMP,
`bash control/comprobarCierre.sh 4` compara los dos métodos de
búsqueda, los dos retrocesos y la unión entera. Para verificar las
entradas históricas de altura y de la derecha se dispone de
`bash control/comprobarAltura.sh 4 derecha alturas union`.
[unirCierre.py](control/unirCierre.py) usa sólo enteros.
La columna `ganadas_antes_de_pares` es la diferencia neta con
F4-159 antes de aplicar el fichero nuevo de pares, es decir, tras
reponer provisionalmente la resta antigua de F4-111.

Con las tres rutas compiladas de [fase 3](../zorro20261213/cruce20261218/CIERRE.md)
y una carpeta de salida nueva, ejecutar
`python3 -B -I control/pruebasDiciembre.py --grupo salidas --biblioteca "$LIB" --externo "$EXTERNO" --local "$LOCAL" --destino "$SALIDA"`.
[Axiomas](evidencia/salidasAxiomas.txt) y
[enunciados](evidencia/salidasEnunciados.txt) identifican la parte
formal. La clasificación de estados, el recuento, las pruebas
asintóticas y el cruce no están formalizados. La garantía binaria
anterior de [F4-162](PENDIENTE.md) tiene su propia prueba en Lean.
