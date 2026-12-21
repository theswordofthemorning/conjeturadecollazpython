# Vicuñas y Leonas · Acotar al visitante sin fijarle reloj

[Mínimos](GIRO_MINIMO.md) · [Primer recuadro](AVISO_PREVIO.md) · [Controles por signo](TRES_ESTADOS.md)

Usamos \(T(a)=a/2\) para pares y \(T(a)=(3a+1)/2\) para impares
positivos, sin detenerse en 1. Sea \(w_l(y)\) la cantidad de entradas
impares de índice \(0\le i<l\) desde \(y\). La pregunta es si
\[
          0<y<x,\qquad T^l y=Z,\qquad p=w_l(y)\le P.              \tag{1}
\]
Sólo \(x,Z\ge1\) y \(P\ge0\) son datos. La fecha \(l\) está libre.

## F4-249. Ordenar los sitios impares por magnitud

Si \(Z<x\), tomar \(y=Z,\ l=0\). Si \(x=1\) no hay visita.
En otro caso elegir, entre los testigos, uno con el menor \(p\)
y a igualdad de \(p\) el menor \(l\). La cota \(T(u)\le 2u\)
en los impares y la división exacta en los pares dan
\(2^l Z\le4^p y\), luego \(p\le l<2p\).
Desde el primer paso todos los sitios del visitante son al menos
\(x\) porque se podría empezar en cualquier sitio menor. Tampoco
repite un sitio, pues podríamos suprimir la vuelta sin aumentar
el peso. En particular \(y\) es impar y \(2x\le3y+1\).

Sean \(v_0<\cdots<v_{p-1}\) los sitios impares del visitante
antes de la llegada, ordenados por su valor. Se tiene \(v_0=y\)
y \(v_i\ge y+2i\). Poner \(R=2^l Z/3^p\). La identidad y las
dos cotas son
\[
   y+\tfrac13 \ \le\ R
     = y\prod_{i=0}^{p-1}\left(1+\frac1{3v_i}\right)
     \ \le\ y+\tfrac p3 .                                      \tag{2}
\]
Para el extremo izquierdo basta el primer factor. Para el derecho,
si el producto parcial con \(i\) factores, incluido el multiplicador
\(y\), es a lo sumo \(y+i/3\), el incremento siguiente es a lo sumo
\((y+i/3)/(3v_i)\le 1/3\). Basta incluso \(v_i\ge y+i\).

## F4-250. Decisión con enteros

Para cada \(1\le p\le P\) bastan las fechas y los impares en
\[
   \frac{2x}3\le R\le x-1+\frac p3,\qquad
   \max\left(\frac{2x-1}3,R-\frac p3\right)
   \le y\le \min\left(x-1,R-\frac13\right).
\]
Todo resultado se acepta sólo al repetir la visita y el peso.
Si \(p<x+3\), el extremo derecho de la primera banda es menor que
\(4x/3\). Duplicar \(R\) sale de la banda y hay a lo sumo una
fecha por peso. En general hay \(O(1+\log(1+p/x))\) fechas y en
cada una se examinan \(O(p)\) enteros. Se decide (1) en tiempo
polinómico en \(P\) y las longitudes binarias de \(x,Z\).
La cota en \(P\) se refiere a su valor.

[IntervaloVisita](lean/IntervaloVisita.lean) comprueba la
identidad de producto, la ventana y el reloj. En el núcleo se toma
un testigo de reloj mínimo entre los de peso a lo sumo \(P\).
Para la versión con peso mínimo aplicar el lema al menor presupuesto
posible. Se usa que una lista sin repeticiones de \(p+1\) sitios
\(\ge y\) tiene un miembro con \(3v\ge3y+p\) y se quita ese
miembro. Se evita formalizar un algoritmo de ordenación.

El [primer programa](control/intervaloVisita.py) prueba los pesos
y fechas en orden creciente y los impares en orden decreciente.
En una clase \(y=u+2^k t,\ t\ge1,\ 0\le u<2^k\), si algún prefijo
hasta \(k\) tiene pendiente menor que 1 y baja ya en \(t=1\),
baja para todo \(t\ge1\). Se puede saltar esa clase para el
testigo elegido. Una [comprobación literal](control/contrastarIntervalo.py)
para \(1\le x\le128,\ 1\le Z\le256,\ 0\le P\le9\) repite los
327680 casos para bloques de 1, 3 y 7 bits, incluidos el reloj cero,
la igualdad \(x=Z\) y los regresos a 1 y 2.

## F4-251. Aplicación a los 6800 mínimos a fecha 389

Para cada [representante](evidencia/minimos373.csv)
\(x=r+589824t\) poner \(J=389,\ W=w_J(x),\ Z=T^Jx\).
Se pide (1) con \(P=W+2+b,\ 0\le b\le14\). Suponer primero que
hubo reunión en \(j\le J\). Al continuar ambos hasta el sitio
\(J\) las diferencias de peso y reloj permanecen iguales. El
presupuesto en \(j\) se traslada a \(J\) sin pérdida. El resultado
mínimo en \(J\) decide todos los niveles. Por la misma razón se
puede retirar la cola común del encuentro hallado hasta las fechas
\(j_0,d_0\) registradas. Son las primeras para ese desfase y esa
pareja.

Un [segundo cálculo](control/potenciasVisita.py) separa las
potencias sin emplear (2) ni la tabla de bloques anterior. En
estos datos \(x\ge10^9,\ \min_{0\le i\le J}T^ix=x,\ W+16<512\).
En el visitante, \(y\ge (2x-1)/3\) y los sitios siguientes son
\(\ge x\). Para todo prefijo de peso \(q\) de una de las rutas,
de origen \(a=x\) o \(y\) y resultado \(U\), se tiene
\[
 a\le 2^i U/3^q\le a(1+1/(3a))^q
     \le a/(1-q/(3a))\le a+q/2 .
\]
Se usa \(a\ge q\) y la serie geométrica. Por tanto la razón
\[
  \eta=2^{J-l}3^{p-W}
   =\frac{2^J Z/3^W}{2^l Z/3^p}
\]
está entre \(x/(x+512)\) y \(3(x+512)/(2x)\).
En todos los desfases de enteros permitidos por \(l<2p\), el
programa verifica que el margen con \(x=10^9\) sólo deja
\(1\le\eta\le3/2\) y a lo sumo un reloj por peso.
En un prefijo no vacío de hasta 16 pasos desde el visitante,
\(3^q<2^i\) implicaría \(3^q(x+16)<2^ix\) y por tanto una
bajada. Se comprueba la separación, se filtran los 16 bits bajos
y se camina de a un paso. Coinciden los dos archivos completos,
incluida la elección del mayor visitante en caso de empate.

Cifras mínimas de \(t\) en base tres | 0 | 2 | 4 | 5 | 7 | 9 | 10 | 12 | 14 | Ninguna hasta 14
---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:
Representantes | 644 | 262 | 97 | 153 | 59 | 39 | 61 | 29 | 17 | 5439

Para \(\delta=p-W\) tomar
\[
 A=2^{\max(j_0,16)}3^{\max(\delta,0)},\qquad
 B=2^{d_0+\max(16-j_0,0)}3^{\max(-\delta,0)} .
\]
Se cumple \(B/A=1/\eta\le1\). Restar
\(\lfloor x/A\rfloor(A,B)\) a \((x,y)\) y llamar al resultado
\((a,c)\). Se verifica en **cada fila** \(0<c<a\) y la reunión
de los representantes reducidos. [AvisoPrevio.familia](lean/AvisoPrevio.lean)
da entonces la reunión para \(a+Aq,\ c+Bq\), para todo \(q\ge0\).
El paso \(A\) divide \(2^{389}3^{2+b}\) si
\(b\ge\max(0,\delta-2)\). En las 644 filas binarias vale incluso
\(\delta\le0\). Se verifican las 1361 familias en el núcleo en 28
grupos. La exhaustividad de los programas y el recuento son externos.

De las 1361 filas, 1349 ya tenían una reunión elevable en F4-226.
Las [doce incorporaciones](evidencia/sociosCompletos.csv) tienen
\(55\le d_0\le82\). Nueve son binarias y tres piden 9, 12 o 14
cifras. Son incorporaciones respecto de la tabla de visitas de
F4-226. Para medir el efecto en la cobertura hay que descontar
además las pruebas posteriores. La ausencia en (1) deja abiertos
otros pesos, destinos y fechas de origen.

[6800 filas](evidencia/visitasCompletas.csv) ·
[Generador](control/formalIntervalo.py) ·
[Axiomas](evidencia/intervaloAxiomas.txt).
Desde esta carpeta ejecutar `bash control/comprobarIntervalo.sh datos` y
`ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2 bash control/comprobarIntervalo.sh formal`.
