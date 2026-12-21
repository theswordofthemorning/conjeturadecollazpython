# Vicuñas y Ratón · Preparar una fecha exacta desde el 2

[Huellas](HUELLAS.md) · [Espera libre](ESPERA_LIBRE.md) ·
[Primera reunión en una fecha exacta](ATOMOS.md)

En los pares \(T,F\) dividen por dos y en los impares aplican
\((3x+1)/2,(3x-1)/2\), respectivamente. Se continúa después de 1.
Una palabra de longitud \(d\) y \(k\) impares de \(T\) da una
aplicación afín
\[
             v=G u+b=G(u+c),\qquad G=3^k/2^d,\quad b,c\ge0 .
\]
Se admiten enteros con signo al analizar palabras. En particular
\(T(-m)=-F(m)\). La legalidad de una palabra inversa, desde \(v\)
hasta \(u\), depende sólo de \(v\bmod3^k\). Un paso inverso par
duplica, y el impar se permite en resto 2 módulo 3 y lleva a
\((2v-1)/3\). Con destino positivo todos los sitios son positivos.

La finalidad es producir un sitio **par** \(V\) sin cita con
menores hasta él, de manera que en \(V/2\) aparezca un visitante
con muchos impares consecutivos. Se construye un final que fija
\(V\equiv-2\bmod 3^k\) sin que la ganancia en \(V\) crezca con \(k\).
Aquí se prueba la parte local. En [Átomos](ATOMOS.md) se controla
la posible llegada anticipada de **cualquier** menor.

## F4-163. Los caminos que llegan a 2 por el otro mapa

Para cada \(k\ge1\) existe un impar \(m>0\) que llega a 2 por \(F\)
con exactamente \(k\) impares. Desde \(v=2\) se puede retroceder
repetidamente con \((2^g v+1)/3\), eligiendo \(1\le g\le6\)
con \(2^g v\equiv2\bmod9\). Esto es posible porque 2 genera las
seis unidades del módulo 9 y cada nuevo sitio tiene resto 1 módulo
3. Cada grupo deshace un impar y \(g-1\) pares.

Elegir una ruta con el menor número de pasos \(d=d_k\), llamar \(m\)
al origen y poner \(\eta=3^k/2^d\). También es mínima entre rutas
con origen par permitido, pues se podrían quitar sus primeras
divisiones. Para cualquier camino \(F^l h=2\) desde \(h>0\), con
\(i\) impares, se tiene una constante absoluta \(C\ge2\) con
\[
                       2\le (3^i/2^l)h\le C .                    \tag{1}
\]
En efecto se multiplica por
\(\prod(1-1/(3u))\) sobre sus sitios impares para obtener 2.
Ese producto está separado de cero uniformemente por
[el argumento de octavas de F4-145](HUELLAS.md).
La llegada a 2 es única y basta otra división para llegar por
primera vez a 1. También se admite \(h=2,l=0\).

Sólo finitos \(k\) pueden usar un \(m\) acotado porque el camino
directo de cada \(m\) es único. Por tanto \(\eta\to0\).
En adelante basta considerar los \(k\) suficientemente grandes
con \(\eta\le1\). Tomar el menor \(a\ge0\) con
\(\eta(3/2)^a\ge1\). Sea \(\sigma\) una racha de \(a\) impares
seguida por la palabra de \(T\) desde \(-m\) hasta \(-2\). Escribir
\[
 L=a+d,\qquad u=a+k,\qquad g=3^u/2^L,\qquad 1\le g<3/2.
\]
Para el destino \(V\) de \(\sigma\) se tiene
\[
       V+2=\eta\big((3/2)^a(Z+1)-1+m\big),\qquad
                           V\equiv -2\pmod {3^k},                 \tag{2}
\]
donde \(Z\) es su entrada. En particular su sumando \(b\) queda
acotado por \(C+3/2\). La congruencia se obtiene multiplicando
por \(2^d\), que es invertible en ese módulo.

## F4-164. Otras formas de llegar al mismo destino

Todos los prefijos inversos legales desde ese destino con **a lo
sumo \(u\) impares** tienen ganancia y sumando \(b\) acotados por
una constante absoluta, independiente de \(k\).

* Hasta \(k\) impares también son legales desde \(-2\). Si llegan
  inversamente a \(-h\), son palabras de \(F\) de \(h\) a 2. Por
  (1) su ganancia es a lo sumo \(C\) y su sumando es \(Gh-2\le C\).
* Si se usan más impares, separar el momento en que se deshace
  el impar \(k\). Por minimalidad de \(d\) ya se han usado al menos
  \(d\) pasos y la ganancia hasta allí es como máximo \(\eta\).
  El tramo restante tiene a lo sumo \(a\) impares y puede tener
  divisiones adicionales. Su ganancia no supera \((3/2)^a\)
  y su sumando no supera \((3/2)^a-1\), por quitar las divisiones.
  En la composición, ese sumando se multiplica por la primera
  ganancia, a lo sumo \(\eta\). El producto es menor que \(3/2\).

Al detenerse en el impar inverso número \(u\), la longitud es
\(L+q,\ q\ge0\) y la ganancia \(g2^{-q}\). Para cada \(q\) hay
a lo sumo
\[
                             C_1\,2^q                             \tag{3}
\]
palabras posibles con \(C_1\) absoluto. Se fija un levantamiento
positivo del destino. Los orígenes son enteros en un intervalo
de longitud a lo sumo \((C+3/2)2^q/g\). Un entero determina su
palabra y todas las legalidades a ese peso son las mismas en
el resto módulo \(3^u\). El argumento incluye \(a=0\).

Si se comparan una de esas palabras de sumando \(b'\) y la
palabra elegida de sumando \(b\), entonces su origen alternativo
partiendo del mismo \(V\) es
\[
            Z'=2^q Z+(b-b')\,2^q/g .                            \tag{4}
\]
El término constante es entero porque se puede elegir algún \(Z\)
entero que realice \(\sigma\). Para cada palabra alternativa,
(4) permuta los restos de \(Z\) módulo cualquier potencia de tres.
Esto permite contar las rutas que sigan más atrás después de
haber consumido \(u\) impares.

## F4-165. El paso siguiente

El bit de \(V\) puede fijarse en par sin cambiar lo anterior.
Por (2), \(V/2+1\) es divisible por \(3^k\). Luego hay un positivo
\(y\) con
\[
                 y+1=2^k(V/2+1)/3^k,\qquad T^k y=V/2.           \tag{5}
\]
Sus primeras \(k\) entradas son impares. Para cada \(1\le l\le k\)
la misma fórmula, con \(l\) en vez de \(k\), da un visitante.
Si \(V=G_x x+b_x\) en una palabra fija del origen \(x\), la razón
\(y/x\) tiende a \(G_x/(2(3/2)^k)\). Con \(G_x\) acotado
independientemente de \(k\), se puede hacer tan pequeña como se
desee. A la vez, con \(G_x>2\), el sitio \(V/2\) supera a \(x\).

Para usar (5) como **primera** cita hace falta controlar todas las
rutas a \(V\) que gastan más de \(u\) impares. La cuenta en
[Átomos](ATOMOS.md) utiliza tanto la no negatividad de \(q\)
como el exponente de \(2^q\) en (3).

## Evidencia y alcance

[GrupoDos](lean/GrupoDos.lean) prueba la existencia y la cota
\(d_k\le6k\). [ImponeDos](lean/ImponeDos.lean) prueba el traslado
del competidor a 2 y la restricción de longitud después de añadir
impares. [EmpateDos](lean/EmpateDos.lean) usa esta última para
obligar al empate antes del final y acotar el conjunto perdido por
el de palabras de mayor peso. [EntregaDos](lean/EntregaDos.lean)
construye entradas arbitrariamente grandes para el final par.
[SiguienteDos](lean/SiguienteDos.lean) formaliza la primera
cita bajo la hipótesis de ausencia en el sitio anterior.
[Ambas](AMBAS.md) quita la elección de la paridad y da los otros
dos módulos de visitantes.

Se cotejó la [tabla hasta 20 impares](evidencia/finalDos.csv)
mediante [inversión](control/finalDos.py) y [avance](control/avanceDos.py).
Se probaron hasta 20 pares y se encontró un testigo en cada fila.
Todo camino más corto o de la misma longitud queda incluido
porque el número de impares está fijado. En el avance basta partir
de \(m\le2^{21}\), pues cada paso impar de \(F\) es no decreciente.
En \(k=20\) se obtienen \(m=647,\ d=40,\ a=15\).
El [control de paridades](control/probarDoble.py) incluye el
borde \(h=u=1\), ambos signos de salida y elevaciones grandes.

En esta carpeta, `bash control/comprobarFinal.sh corto` repite
los controles breves y `bash control/comprobarFinal.sh formal`
reproduce [la versión y los axiomas](evidencia/finalAxiomas.txt)
con los objetos de fase 3 en `LEAN_PATH`. Los límites asintóticos
y el recuento probabilístico son escritos.
