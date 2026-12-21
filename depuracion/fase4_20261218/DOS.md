# Leonas y Vicuñas · Dos salidas en cada padre

[Estado](ESTADO.md) · [Salto](SALTO.md) · [Reserva](RESERVA.md) ·
[Espera libre](ESPERA_LIBRE.md)

En cada uno de los [6800 padres](../zorro20261213/padres_tres_20261215.txt)
\(P_r(t)=r+589824t,\ t\ge0\), hay una clase completa
\(t=u+2^bq\), con \(b\le56\), que tiene socio menor para todo \(q\ge0\).
Dentro de ella, **cada fecha \(j\ge76\)** es la primera reunión
para un conjunto de densidad positiva en el padre. La primera
afirmación está comprobada por el núcleo de Lean. La segunda usa
además dos recorridos externos y un argumento escrito de densidad.

Como antes \(T\) es el atajo, \(T(z)=z/2\) en el par y
\(T(z)=(3z+1)/2\) en el impar, incluso después de 1. El peso
\(w_d\) cuenta las entradas impares en fechas menores que \(d\).
El mínimo \(H(x)\) se toma sobre \(j\ge0\) que admiten
\(T^j x=T^D y,\ 0<y<x,\ D\ge0\), con valor infinito si no lo hay.

## F4-146. Un criterio suficiente

Sean \(X=T^d x,\ x<X<2x\) y \(0<y<x\) con \(T^l y=3X+2\).

* Si \(X\) es par se baja en \(d+1\).
* Si \(X\) es impar, poner \(s=\nu_2(X+1)\ge1\) y \(U=T^s X\).
  Para \(U\equiv0\bmod4\), \((X-1)/2\) es positivo, menor que
  \(x\), y llega en \(s+1\) a \(T^{d+s+2}x\).
* Si \(U\equiv2\bmod4\), sirve \(y\) en \(l+s+2\).

Es la [identidad de los vecinos](SALTO.md) en el sitio \(X\).
Las fechas pueden variar al cambiar \(x\).

Para certificar la condición en una progresión tomar
\[
 a=P_r(t_0),\quad Y=T^d a,\quad W=w_d(a),\quad p=w_l(z),
\]
y comprobar
\[
 \begin{gathered}
 0<z<a<Y<2a,\quad 2^d<3^W<2^{d+1},\\
 T^l z=3Y+2,\qquad p\le W+3,\qquad
             C=2^l3^{W+3-p}\le2^d9 .                         \tag{1}
 \end{gathered}
\]
Sirve \(x=a+2^d9q,\ y=z+Cq\), pues
\(T^d x=Y+3^{W+2}q\) y \(T^l y=3T^d x+2\).
En particular \(l-d\le3\). [DosPar](lean/DosPar.lean) prueba la
regla, la progresión y la transferencia de la reunión al mapa clásico.

## F4-147. La tabla y el inicio de cada clase

Las [filas](evidencia/doble.csv) dan \(r,t_0,a,d,W,Y,z,l,p\),
seguidos de \(u,\ a_0,\ z_0\). Para incluir también los términos
anteriores a \(t_0\) dentro de esa clase se escribe
\[
 b=d-16,\quad t_0=u+2^b k,\quad 0\le u<2^b,\qquad
           a_0=P_r(u),\quad z_0=z-Ck.
\]
Se comprueba de nuevo (1) en \(a_0,z_0\). Hay 196 retrocesos no
nulos. La tabla tiene \(19\le d\le72\), \(l\le67\).
En 212383 se obtiene \(t=7+8q,\ d=19,\ W=12\). El sitio es
\(4400380+3^{14}q\) y el visitante derecho
\(4120703+2^{11}3^7q\) llega a su triple más dos en 11 pasos.

[TablaDos](lean/TablaDos.lean) toma candidatos de la tabla, verifica
(1) desde los inicios \(a_0,z_0\) y comprueba la igualdad de la lista
de restos con `QuinceMenos.pendientes`. [TodosDos](lean/TodosDos.lean)
deduce la clase completa y la versión de 56 bits comunes. El
empaquetado y el lector suministran los testigos. El núcleo vuelve
a evaluar sus campos y las igualdades. La cifra 56 es una cota
suficiente. No se exige que sea óptima.

## F4-148. Cómo se descartan citas anteriores

Se trabaja ahora en el representante \(a\) de cada fila, antes del
posible retroceso. Sean \(A=2^d(Y+1)/3^W\) y
\[
              I_h=[3^h(Y+1)-2^h,3^h(Y+1)),\qquad h\ge0.
\]
Para \(0<z'<a\), toda visita de \(z'\) a esas bandas tiene destino
\(3Y+2\). El mismo enunciado para \(a\le z'<A\) admite además
\(z'=a,\ \nu=d,\ T^\nu z'=Y\).

**Controles.** [Un recorrido](control/filtrarDos.cpp) parte de todos
los impares por debajo del mayor \(a=8500045083\). Comprueba los
tramos hasta la primera caída con aritmética de 64 y 128 bits,
25437689906 pasos. El origen queda por debajo de su banda y la
primera caída reduce el resto a la inducción fuerte. Los pares
caen al primer paso y 1 alterna con 2.
[Otro recorrido](control/progresionesDos.cpp) agrupa por resto módulo
4096. En cada una de las primeras doce fechas la imagen es afín en
el cociente. Basta buscar el primer término del intervalo y verificar
el límite del origen. Se completan las 1166265955 colas aún a la
altura del origen. Ambos cálculos descartan todo impacto prohibido
y dan el [mismo mínimo](evidencia/minimosDos.sha256) que visita
\(3Y+2\). En 1488 filas el socio elegido no es ese mínimo.
[El último tramo](control/dosPorPadre.py) incluye 13722 enteros
adicionales sobre los 6800 representantes y 2931777 pasos hasta
llegar a 1. Se cotejan además las identidades, la lista y la
[criba con signo](CEROS.md) hasta \(d\).
[Recuento](evidencia/recuentoDos.csv) · `bash control/comprobarDoble.sh 4`.

Para \(B\ge2,\ v\ge0\), tomar
\[
 x=a+2^d3^Bv,\quad X=T^dx=Y+3^{W+B}v,\quad s=\nu_2(X+1)\ge2 .
\]
La clase está contenida en la certificada en F4-147.
El extremo \(3Y+2\) es el valor \(M=1,h=1\) incompatible con una
cita en la racha por [F4-136](PUERTA.md). El argumento de
[Reserva](RESERVA.md) se aplica reemplazando 16 por \(d\).

En efecto, ante una cita se prolonga hasta \(d+s\), se quitan
los últimos \(s\) pasos del visitante y se llama \(h\) a los pares
del tramo quitado. Si el peso anterior fuera \(\le W+B+h\), la
resta de la pendiente daría \(z'\) en una de las bandas en fecha
\(\nu\), con \(z'\ge a\). El extremo excepcional sigue siendo
imposible al volver a sumar la pendiente. La desigualdad de orígenes
impone \(2^\nu3^{W+h}<2^d3^{w_\nu(z')}\) y \(z'<A\).
El único caso admitido tiene \(\nu=d,\ z'=a,\ h=0\), contradicción.
Así sobra al menos un impar. Cortar por el peso \(W+B+s\) produce
un centro como en F4-128 con
\[
 w_L(z')=W+B+h,\quad T^Lz'\in I_h,\quad
 \lambda_L=2^{L-d}/3^B,\quad a\le z'<A\lambda_L .
\]
Una escala menor que 1 contradice de nuevo la condición del margen
\(z'<A\). Por tanto toda cita en \(j\le d+s\) requiere
\[
                   D-j\ge 1+\lceil B\log_2 3\rceil.            \tag{2}
\]
En \(d+s+1\) la única preimagen es \(U\), y \(T U\ge X>x\) por
\(s\ge2\). Retroceder un paso conserva (2). En \(d+s+2\) hay
siempre una cita con \(D-j\le3\). Por tanto **el primer encuentro
con diferencia de relojes a lo sumo 3 es exactamente \(d+s+2\)**.
Para \(s=1\) puede haber una bajada en \(d+2\). De ahí la
restricción \(s\ge2\) en esta sección.

## F4-149. Cada fecha suficientemente grande ocurre en cada padre

Incluso con reloj ilimitado, para todo \(\varepsilon>0\) se puede
elegir **un mismo** \(B\ge2\) para los 6800 padres tal que, para
cada \(s\ge2\),
\[
    \Pr_v(H(x)=d+s+2\mid \nu_2(X+1)=s)\ \ge 1-\varepsilon .    \tag{3}
\]
La probabilidad es densidad natural relativa. Basta excluir la cita
en \(d+s\), por el argumento del paso siguiente y las dos salidas.

Como en [F4-130](RESERVA.md), el coste de un centro es a lo sumo
\(\lambda_L^{-2}\) y no cambia al fijar la salida binaria exacta.
Se usa la [selección por rotaciones](ESPERA_LIBRE.md#3-elegir-la-reserva-ternaria)
con \(d\) en lugar de 16. Para recordar por qué sirve, fijar \(M>1\).
Para escalas hasta \(M\) sólo hay finitos \(z'<AM\). Si un mismo
\(z'\) sirve en infinitas reservas, \(2^iT^i z'/3^{w_i(z')}\)
es no decreciente y acotada en una subsucesión infinita. Converge
y la órbita no se puede repetir, pues en un ciclo positivo esa
cantidad se multiplica por un factor mayor que 1. La banda \(h\)
debe por tanto tender a infinito. En el centro el cociente normalizado
es \(A\lambda_L(1-M'/[3^h(Y+1)])\), con \(1\le M'\le2^h\).
Así \(\lambda_L\) converge y las partes fraccionarias de
\(B\log_2 3\) se aproximan a un único punto del círculo. Por
irracionalidad, fijado cualquier \(k\), tras finitos casos hay
a lo sumo una excepción por bloque de \(k\) enteros. La unión
para los \(z'\) y padres es finita. Se puede evitar el conjunto de
reservas excepcionales, de densidad superior de Banach cero.
Para las escalas mayores que \(M\) se suma a lo sumo \(2A/M\).
Elegir primero \(M\) suficientemente grande para los 6800 padres.
Ninguna elección depende de \(s\).

En el parámetro original \(t=t_0+2^{d-16}3^{B-2}v\).
Fijar \(s\) exacto cuesta una clase módulo \(2^{s+1}\) en \(v\).
Para \(0<\varepsilon<1\) y \(j=d+s+2\), (3) implica
\[
 \operatorname{dens}_t\{H(P_r(t))=j\}
 \ge (1-\varepsilon)\,3^{2-B}\,2^{17-j}>0 .
\]
La densidad existe por diferencia de las dos densidades de espera
de [F4-131](ESPERA_LIBRE.md). Como \(d\le72\), basta \(j\ge76\)
en todas las filas. La cota sólo da un tamaño mínimo para cada fecha.
No demuestra que un entero fijo tenga espera infinita ni que todos
los enteros tengan espera finita.

[Reproducción de la parte formal](RESERVA.md#verificación) ·
[Versión y axiomas](evidencia/reservaAxiomas.txt).
