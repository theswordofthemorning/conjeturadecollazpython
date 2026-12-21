# Vicuñas · La ley de salida de cinco padres

[Huellas](HUELLAS.md) · [Salto](SALTO.md) ·
[Clases completas](DERECHA.md) · [Tabla con redondeos](evidencia/huellas.csv)

Para \(x>1\) se usa el atajo \(T\), división por dos del par y
\((3x+1)/2\) del impar, incluso después de 1. Se escribe
\(C_b(X,i)\) si \(T^i X=T^D y\) para algún \(0<y<b\) y
algún \(D\ge0\). El primer \(i\ge0\) con \(C_x(x,i)\) se llama
\(H(x)\), con valor infinito si no existe.

## F4-150. Qué queda decidido al salir de la racha

Escribir \(x+1=2^s u,\ u\) impar, \(s\ge2\), \(U=3^su-1\).
Considerar los dos sucesos
\[
     A=\{C_x(x,s)\},\qquad R=\{C_x(3x+2,s)\},\qquad B=A\cup R .
\]
El umbral del visitante sigue siendo **\(x\)** en los dos.
Por [F4-138](SALTO.md) es imposible \(H=s+1\). Si \(U\equiv0\bmod4\),
siempre se tiene cita a más tardar en \(s+2\), usando \(x-1\).
Si \(U\equiv2\bmod4\), vale
\[
                  \{H\le s+2\}=B .
\]
En efecto, \(U\equiv2\bmod3\) y \(T U>x\). Como \(T U\) es impar,
también \(T^2 U>x\). Una visita a \(T^2 U\) desde debajo de \(x\)
ha dado al menos dos pasos. Sus únicas preimágenes a dos pasos
son \(U,3U+2\). La segunda es \(T^s(3x+2)\).
[RamaPar](lean/RamaPar.lean) comprueba la equivalencia para
cualquier umbral \(0<b\le x\) y la expresa mediante las dos
familias de marcas de [F4-143](HUELLAS.md).

En densidad natural, condicionar a \(s\) exacto y a una clase fija
\(x\bmod 3^a\). Ambas salidas de \(U\bmod4\) pesan un medio.
Dentro de cada una, las cifras ternarias libres tienen la misma ley.
Para cada \(s\) se aplica [F4-144](HUELLAS.md) conjuntamente a
las dos uniones. Para la segunda, el origen \(3x+2\) es una
progresión de paso fijo y se permite sólo \(y<x\).
La cola al quitar el tope de \(D\) sigue acotada por la de
visitantes menores que \(3x+2\). Se obtiene
\[
 \Pr(H=s+2)=\frac{1-\Pr(A)+\Pr(R\setminus A)}2,\qquad
 \Pr(H>s+2)=\frac{1-\Pr(B)}2 .                              \tag{1}
\]
En una misma variable ternaria, cada uno de \(A,R,B\) aumenta con
\(s\) en sentido amplio. Por tanto existen los límites de (1), sin
necesitar monotonía de \(\Pr(H=s+2)\).

## F4-151. Acotar la probabilidad sin fijar el reloj del visitante

La marca \(m\) de [F4-143](HUELLAS.md), con \(e\) pasos pares y
\(j\le s\) impares, da el destino
\[
                  Z=2^e3^g(x+1)-m
\]
donde \(g=0\) corresponde a \(A\) y \(g=1\) a \(R\).
En el límite de densidad, una ruta inversa legal de longitud \(l\)
con \(v\) pasos impares sirve si
\[
       G=3^p/2^d>1,\qquad p=v-g,\qquad d=l+e.
\]
La igualdad exigiría \(l=e=0,\ v=g=0,\ m=1\) y devolvería \(x\).
Toda palabra fija decide su legalidad por congruencias ternarias.
La prueba de paso a densidad se da en [Huellas](HUELLAS.md).

Fijar \(K\ge1,\ M=3^K\). Sea \(P(d,p,z)\) la probabilidad de
alcanzar \(G>1\), incluida la ruta vacía, partiendo de \(Z\equiv z\bmod M\)
con las demás cifras ternarias uniformes. Sea \(f=P/G^2\).
Se tiene
\[
              0\le f\le \min(M,G^{-2}).
\]
En efecto, sin fijar \(z\), las rutas de primer cruce forman una
familia sin prefijos propios. Una palabra de \(i\) pasos y \(h\)
impares tiene probabilidad de legalidad \(3^{-h}\). En el cruce
\(3^{-h}<G^2 3^h/4^i\), y \(3^h/4^i\) es el peso de una palabra
con probabilidades de rama \(1/4,3/4\). Sus pesos suman a lo sumo
uno. Condicionar cuesta como máximo \(M\).

Si \(G>1\) se pone \(f=G^{-2}\). Si sigue pendiente y \(3\mid z\),
sólo se podrá duplicar, sin llegar al cruce, y se pone cero.
Para los otros casos se usan las dos contribuciones
\[
  L=\tfrac14 f(d+1,p,2z\bmod M),\qquad
  J=\tfrac34\sum_{w\equiv(2z-1)/3\bmod M/3} f(d+1,p+1,w)
\]
tomando \(0\le w<M\) y \(J=0\) salvo en \(z\equiv2\bmod3\).
La segunda rama consume una cifra y sus tres prolongaciones pesan
un tercio cada una. Al normalizar, el cuadrado de la ganancia se
multiplica por \(9/4\). Por las cotas de unión basta usar
\[
           \max(L,J)\le f\le\min(M,G^{-2},L+J).
\]
Las ramas pueden solaparse. Este intervalo sigue siendo válido.

En \(d=768\) se conservan las reglas de éxito e imposibilidad y
se usa todo el intervalo en los casos aún indecisos. Se vuelve a
\(d=0\) con enteros en unidades de \(10^{-12}\), piso por abajo
y techo por arriba. Esta operación incluye posibles éxitos
posteriores a 768. Con \(K=10\) el mayor sumando almacenado
está acotado por \(M10^{12}\), y aun diez veces ese valor cabe
en 64 bits sin signo.

## F4-152. Integración y coste de lo que se deja fuera

En cada padre \(x=r+2^{16}9t,\ t\ge0,\ r\equiv-1\bmod2^{16}\)
fijar \(s\ge16\) exacto. Enumerar \(x\bmod 3^9\) con
\(x\equiv r\bmod9\). Para cada una de las 2187 posibilidades y
cada marca con \(e<16\), usar en \(A\) el promedio de las tres
prolongaciones de \(Z\bmod 3^9\). En \(R\) ya se conoce
\(Z\bmod 3^{10}\). Para convertir de \(f\) a probabilidad,
multiplicar por \(4^{-e}\) y \(4^{-e}/9\), respectivamente.
Para \(H=0\) sólo se usa \(m=1,\ g=0\).

Se obtienen 226 marcas con \(e<16\), todas con \(j\le13\), y
5613 con \(e<24\), contada la unidad. El límite \(j\le3e\)
basta por la ganancia mínima \(4/3\) de los impares mayores
que 1 en el mapa auxiliar \(F\). Por [F4-144](HUELLAS.md), el
presupuesto incondicional que se deja fuera para \(A\) es
\[
  \delta=\sum_{16\le e(m)<24}4^{-e(m)}+2^{-24}
        =\frac{1742757}{17592186044416}<10^{-7}.
\]
Al fijar el padre se multiplica por 9. Para \(R\) se fijan
tres cifras ternarias del objetivo y la ganancia de partida
es un tercio. El presupuesto se multiplica por \(27/9=3\).
Estos importes se cargan **después** del promedio.

En cada una de las 2187 posibilidades, usar el máximo de las
cotas inferiores y la suma de las superiores truncada en uno
para cada unión finita. Con límites \([a,b],[c,d]\) de las
uniones truncadas \(A_0,R_0\), se tiene
\[
 \max(0,c-b)\le\Pr(R_0\setminus A_0)\le\min(1-a,d).
\]
En (1), añadir un suceso a \(A_0\) puede bajar el numerador a
lo sumo en dos veces la probabilidad añadida. Añadirlo a \(R_0\)
puede subirlo a lo sumo en esa probabilidad. Esto explica los
ajustes \(-9\delta,+3\delta/2\) de los extremos de la primera
fórmula en (1). Para \(B\) se suma \(12\delta\) al techo.

## F4-153. Porcentajes condicionados

Cada entrada de la tabla es un intervalo en **porcentaje**,
redondeado hacia fuera. Vale por separado para todo \(s\ge16\),
también para el límite y para la mezcla natural sobre \(s\).
En esta última, \(\Pr(\nu_2(x+1)=s)=2^{15-s}\) dentro del padre.

Padre | \(H=0\) | \(A\) | \(R\) | \(H=s+2\) | \(H>s+2\)
---:|---:|---:|---:|---:|---:
65535 | 0 | 0,468 a 0,551 | 20,034 a 20,385 | 59,532 a 59,845 | 39,659 a 39,926
262143 | 0 | 1,727 a 1,895 | 5,273 a 5,510 | 51,497 a 51,817 | 46,379 a 46,661
327679 | 1,419 a 1,490 | 6,493 a 6,859 | 0,113 a 0,141 | 46,591 a 46,823 | 46,501 a 46,730
458751 | 0 | 5,214 a 5,432 | 1,713 a 1,847 | 48,020 a 48,307 | 46,371 a 46,639
524287 | 20,049 a 20,361 | 20,284 a 20,796 | 1,417 a 1,501 | 40,135 a 40,565 | 38,897 a 39,304

El cero en los tres padres múltiplos de tres es exacto.
Es imposible invertir desde \(x\) con un paso impar aunque se
duplique primero. En particular, observar el padre 524287 sólo
en su primer representante o el 65535 sólo en el suyo no describe
su respectiva distribución.

### Reproducción

Desde la carpeta de fase 4 ejecutar `bash control/comprobarHuella.sh 3`.
El argumento fija el número de hilos. Las parejas de controles son

* [árbol inverso](control/hijosHuella.py) y [recorrido directo](control/primeraHuella.cpp)
  para las marcas,
* [divisiones](control/redondeosHuella.py) y [cuadrados](control/cuadradosHuella.py)
  para los techos de cada nivel,
* [recorrido por peso](control/gananciaHuella.cpp) y [segundo recorrido](control/repasoHuella.cpp)
  para las 1889568 filas de intervalos iniciales,
* [integración por clases](control/medirHuella.py) y
  [contraste por parámetros](control/integrarHuella.py) para la
  [salida](evidencia/huellas.csv) en unidades de \(10^{-9}\).

Lean prueba la identidad de salida de F4-150. Las cotas de
probabilidad usan prueba escrita y cálculo externo con enteros.
Tener \(H>s+2\) no decide la existencia de una reunión posterior.
