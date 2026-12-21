# Cuatro visitas alrededor de a

[Relevo](SEGUNDA.md) · [Bloques](BLOQUES.md) · [Planilla](tandas.json)

Se usa \(T\) con mitad inmediata en cada impar, sin detener el reloj
al pasar por 1. En las cinco casas se conserva la salida (1) de
[la segunda imitación](SEGUNDA.md#segunda-imitación). Sean \(k\ge9\),
\(J=22+3k\), \(u=4b+1\) y
\[
 P=8^{k-1}u,\qquad Q=9^{k-1}u,\qquad V=9Q=4a+5 .
\]
Sabemos que \(4P<n\), que \(T^Jn=3a+2\) y que
\(T^J(n-1)=9a+8\). Para cada \(k\), el paso de \(a\) es impar.

## Cómo se encontraron las visitas

En una palabra de \(j\) pasos de \(a\), sea \(w\) el número de
entradas impares. Escribimos
\[
 2^{j+2}T^j(a)=3^w V+R.
\]
Al empezar, \(R=-5\). En el paso de índice \(j\), un par conserva
\(R\) y un impar lo cambia a \(3R+2^{j+2}\). Se puede llegar a la
misma expresión desde \(3^e V-g\) en \(j+2\) pasos si su constante
final es \(R\) y su peso es \(w-e\). La constante inicial de esa
otra lectura es \(-g\), con \(g=1,5,7,10\).

El [ensayo](control/coeficientes.py) conserva el peso máximo de cada
constante y prueba \(-15\le e\le8\) si \(g=1\), o bien
\(-15\le e\le-1\) en los demás casos. Son límites de exploración.
En los 10240 valores de \(a<2^{15}\) que escapan a las tres reglas
anteriores, aparecen 7808 coincidencias formales antes de agotar los
15 pasos o en el último. Al clasificar un valor se usa ese entero
concreto para el signo. El signo puede cambiar al prolongar sus bits.
La [lista](evidencia/22.txt) sugiere testigos. Para acreditarlos se
comprueban aparte el precio, las paridades y el reloj.

## Testigos

| Origen menor | Después de \(3(k-1)\) pasos | Pasos adicionales | Destino |
| --- | ---: | ---: | ---: |
| \(4P-7\) | \(4Q-7\) | 4 | \(a-2\) |
| \(2P-7\) | \(2Q-7\) | 3 | \(a-6\) |
| \(P-10\) | \(Q-10\) | 2 | \(a-20\) |

Cada llegada intermedia repite la fase de −7 o de −10. Escribir
\(Q=4d+1\), de donde \(a=9d+1\). Las tres lecturas finales son

* \(16d-3\to24d-4\to12d-2\to6d-1\to9d-1\).
* \(8d-5\to12d-7\to18d-10\to9d-5\).
* \(4d-9\to6d-13\to9d-19\).

La cuarta visita es la de [F4-20](lean/Relevo.lean). Llega a
\(a+1\) desde \(4^k u-1\) en \(2k+2\) pasos.

## Todos los a de resto dos módulo cuatro

Si \(a=4v+2\), se obtienen tres sitios con sólo dos pasos adicionales.

| Sitio de partida | Sitio después de dos pasos | Acceso |
| --- | --- | --- |
| \(a-2\) | \(v\) | \(4P-7\) |
| \(3a+2\) | \(3v+2\) | \(n\) en \(J\) |
| \(a+1\) | \(9v+8\) | \(4^ku-1\) |

[Tres Cimas](../zorro20261213/TresCimas.lean) garantiza que el centro
se reúne con uno de los otros dos. Queda cubierta la clase completa.
La prueba [Cuatro](lean/Cuatro.lean) permite incluso \(k\ge3\).
La primera versión del control físico contaba dos pasos de más en el
reloj del centro. \(T^2(3a+2)=T^2(a)\) explica la corrección. En el
[ensayo corregido](evidencia/23.txt) las dos visitas intervienen
10240 veces cada una.

En cada salida con \(k\ge9\), se amplía la segunda regla de F4-20.
Las tres reglas disjuntas son ahora \(D_+(a)\), \(a\equiv2\bmod4\)
y \(a\equiv1\bmod16\). Suman \(1/2+1/4+1/16=13/16\) de esa salida.
Las tres visitas de la tabla anterior se acreditan en Lean, al igual
que la de \(a+1\) y la reunión en el nuevo caso.
El cálculo de densidad es escrito. Se mantienen separados el recuento
bruto y el [aporte neto](DESCUENTO.md) de las primeras nueve salidas.
