# Leonas · El menor superviviente de cada padre hasta 373 bits

[La criba](CEROS.md) · [Casillas](CASILLAS.md) · [Socios de estos mínimos](AVISO_PREVIO.md)

El atajo \(T\) divide los pares por dos y lleva el impar a \((3x+1)/2\),
aun después de 1. Se usa **sólo** [F4-57](CEROS.md) para definir
\[
 m_r(K)=\min\{t\ge0:\operatorname{ciclo}(r,t,K)\ne\mathrm{none}\},
 \qquad x=P_r(t)=r+589824t .
\]
Los [6800 valores de \(r\)](../zorro20261213/padres_tres_20261215.txt)
son la primera columna. Una fecha \(j\) es un número de pasos del atajo.
En la entrada 16 se han consumido los sitios 0 a 15. Se observa hasta
\(j=16+K\). El peso \(w_j\) cuenta los impares ya consumidos.

Se necesita \(w_j\ge c_j=\lfloor4961j/7863\rfloor+1\). En igualdad
se exige que el primer sitio de resto 1 módulo 3 desde \(j\) sea impar.
Un signo no resuelto queda pendiente en el corte. El rechazo al leer
el bit de índice \(j\) tiene fecha \(j+1\). Los sitios considerados
tienen resto 1 o 2. Con un uno pasan a 2 y con un cero se intercambian
los dos restos. Son las transiciones de
[la ficha original](../zorro20261213/cruce20261218/lean/Rastros.lean).

## F4-223. Compartir las listas sin perder el orden

Poner \(A=T^{16}r,\ W=w_{16}(r),\ P=3^{W+2}\). Se tiene
\[
 T^{16} P_r(t)=A+Pt.
\]
Hay once combinaciones iniciales de \(W\) y \(A\bmod3\).
Para un mismo tipo, construir la criba de \(K\) pasos partiendo
de \(Pv\) como fuente de **paridades**, conservando por separado
el resto inicial \(A\bmod3\). Sustituir éste por el resto de
\(Pv\) daría una prueba equivocada. Como \(P\) es impar, existe
un giro único \(u\bmod 2^K\) con \(Pu\equiv A\bmod 2^K\).
Así, la entrada \(t\) se consulta en \(v=(u+t)\bmod 2^K\).
La lista ordenada se rota y al cruzar el cero se ajusta el cociente.
En el piloto 212383 se recupera \(m_r(373)=98293300\).

## F4-224. Todos los cambios

Sea \(R(t)\) la primera fecha de rechazo, usando 390 como centinela
si se supera la fecha 389. Al recorrer los \(t\) en orden basta
guardar los **récords estrictos** de \(R(t)\), incluido \(t=0\).
Una fila que sigue a un récord \(a\) da el mínimo desde \(a\) hasta
\(R(t)-1\). La primera comienza en 16. Si el récord llega a 390,
el mínimo continúa hasta el rechazo real menos uno, pues ningún
parámetro menor puede volver a pasar la criba.

1. [Primer cálculo](control/minimosGiro.cpp). Se aplica el giro en
   20 bits, se divide en bloques de once pasos y se omite un candidato
   si falla el peso antes o al llegar al récord actual. Los casos
   restantes pasan por la criba directa. El tope \(2^{35}\) es
   preventivo. Ningún padre lo alcanza.
2. [Contraste de cada intervalo](control/contrastarGiro.cpp).
   Se separan doce bits bajos de \(t\) y se evalúan 64 cocientes
   por máscara. Se prueban trece pasos desde la fecha 28 y luego
   bloques de trece. Los límites de peso se obtienen de las potencias
   enteras. Se comprueba cada marca y se excluyen todos los parámetros
   intermedios que habrían mejorado el récord anterior.
3. [Lectura inversa de las peticiones](control/leerMinimos.py).
   Se reconstruye cada trayectoria hasta su primera caída. Las 625
   filas cuyo mínimo a 389 está bajo \(2^{21}\) concuerdan por padre
   con el [censo anterior](evidencia/70.csv).

En [cambios373.csv](evidencia/cambios373.csv) hay 121638 filas
incluidas las 6800 iniciales. Los intervalos examinados reúnen
397673920508 valores de \(t\) contando el último de cada padre.
Las [6800 últimas filas](evidencia/minimos373.csv) incluyen el origen,
el comienzo del tramo, el rechazo real, el primer descenso, el peso
en el descenso y el entero menor. [Resumen](evidencia/minimos373.txt).

Padre | \(m_r(373)\) | Desde | Rechazo | Primer descenso
---:|---:|---:|---:|---:
110127 | 2036 | 178 | 398 | 398
101055 | 888065197 | 382 | 395 | 395
212383 | 98293300 | 378 | 411 | 411
132123 | 170117604 | 387 | 399 | 512
287983 | 22345527 | 372 | 688 | 688

Las dos primeras filas dan los extremos del parámetro. En 2762
padres el rechazo antecede estrictamente a la caída, por hasta 113
pasos. En la última fila el mismo entero \(13179928405231\)
permanece como mínimo de la criba en 316 fechas de 372 a 687
y en 688 baja a \(12075373777289\) con peso 434.

## F4-225. Qué avanzó y qué queda por probar

**672 es el menor número de bits adicionales** para que
\(m_r(672)>m_r(373)\) en todos los padres. En efecto,
\(16+672=688\) y hasta un paso antes el último ejemplo sigue vivo.
En cada padre se han descartado así todos los \(t\le m_r(373)\)
en ese corte. Por [ColaCeros.familia](lean/ColaCeros.lean) el
descarte da un socio menor en toda clase \(t+2^{672}q,\ q\ge0\).

Además, cada titular del mínimo en los cortes de 16 a 389 baja
de su propio origen a más tardar en 688. Esta última afirmación
se refiere a los titulares, sin asignar el mismo plazo de caída
a todos los enteros intermedios. Para una fila final, con rechazo
\(i\) y primer descenso \(j\), se conservan dos garantías.

* Todos los \(P_r(t+2^{i-16}q)\) pasan la criba hasta \(i-1\)
  y la pierden en \(i\).
* Todos los \(P_r(t+2^{j-16}q)\) están bajo su respectivo origen
  en \(j\). La primera fecha se comprueba para \(q=0\).

[GiroMinimo](lean/GiroMinimo.lean) formaliza la existencia del giro
y las dos garantías. Su función local de la criba lleva las mismas
transiciones por inducción en las letras. La identificación con
Letras.ciclo se ha hecho por escrito. [El generador](control/formalGiro.py)
revisa la correspondencia de la primera columna y compila 136 grupos
de 50 filas con el núcleo y otra pasada de leanchecker.
[Versión y axiomas](evidencia/giroAxiomas.txt).
La minimalidad sobre los intervalos y el cruce con el censo son externos.

Para Collatz habría que lograr el avance para **cada corte inicial**.
En efecto, si desde cualquier \(K\) una fecha posterior aumenta los
6800 mínimos a la vez, al repetirlo se supera cualquier cota dada.
A la inversa, bajo [el criterio de F4-59](lean/ColaCeros.lean) basta
elegir una cota mayor que el máximo actual de los 6800. Se ha comprobado
un avance conjunto desde el corte de 373 bits.

Desde esta carpeta, los recuentos se reproducen con
**bash control/comprobarGiro.sh minimos 5**. El modo **formal 4**
del mismo script usa Lean 4.35.0-rc2, con la variable ELAN_TOOLCHAIN
ajustada a leanprover/lean4:v4.35.0-rc2.
