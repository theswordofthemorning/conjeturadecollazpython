# Leonas y Ratón · Recuperar al vecino tras perder su pista

[Igualdad de peso y fecha](IGUALES.md) · [Mínimos](GIRO_MINIMO.md) · [Avisos anteriores](AVISO_PREVIO.md)

Se usa el atajo \(T\) en enteros positivos, sin detenerlo al llegar a 1.
Divide el par por dos y lleva el impar a \((3x+1)/2\).
El peso \(w_j(x)\) cuenta los impares en los sitios 0 a \(j-1\).
Cada padre es \(x=P_r(t)=r+589824t,\ t\ge0\). Tiene cabecera
\(r\bmod 65536\). Una reunión con \(0<y<x\) descarta que \(x\)
sea mínimo de su clase de órbitas, aun con dos relojes distintos.

## F4-219 y F4-220. Una primera cita en 35

El [autómata de 90 estados](VECINO.md) puede perder al vecino sin que
éste se haya alejado para siempre. Tomar
\[
 x=21001404415+2^{35}q,\qquad y=x-1,\qquad q\ge0 .
\]
Su primera coincidencia al mismo reloj ocurre en 35, con peso 23
y destino \(57542317418+3^{23}q\). En las cinco filas de la tabla,
\(t\) se toma módulo \(2^{19}\).

\(r\) | 65535 | 262143 | 327679 | 458751 | 524287
---|---:|---:|---:|---:|---:
\(t\) | 268623 | 93860 | 385131 | 443385 | 210368

En general, si \(x+1=2^{k+1}u\) y \(3^ku=10113+65536a\),
las imágenes en \(k+1\) son \(30338+2^{16}3a\) y \(10112+2^{16}a\).
En otros 16 pasos ambas dan \(38+243a\), con pesos adicionales
4 y 5. Las imágenes un paso antes difieren. La persistencia de una
igualdad excluye cualquier fecha anterior de esa misma pareja.
El ejemplo usa \(k=18,\ u=40057+65536q\).
La palabra del primero desde 19 es 0101010000000001. A los seis bits
la relación del [vecino](lean/TablaVecino.lean) llega al estado
\((-4,-2)\) que la tabla había dejado fuera.

En una racha de \(s=\nu_2(x+1)\) unos, con \(x+1=2^s u\), tomar
\(y_e=x+1-2^e,\ 1\le e\le s\). Escribir \(U=T^s x\). Se tiene
\[
       T^s y_e+1=3^{s-e}u,\qquad U+1=3^s u.
\]
Si \(4\mid U\), el vecino \(x-1\) coincide con \(x\) en \(s+2\).
En la otra salida, para cada \(e\) impar con \(e+1\le s\),
los sitios \(T^s y_e\) y \(T^s y_{e+1}\) son de la forma
\(A=3B+2,\ A\equiv0\bmod4\). Dos pasos los igualan, con un
impar adicional para el segundo. Se empatan por tanto los pesos.
Ningún \(y_e\) puede coincidir con \(x\) a tiempo \(s\) o antes
y en \(s+1\) todos acaban de dividir por dos. Esto permite probar
sólo los exponentes impares de 1 a 15 para la cabecera 65535, donde
\(s\ge16\). Si \(y_s=0\) se omite, pues nunca llega a un positivo.
[Lean](lean/VueltaVecina.lean) prueba las igualdades, la primera
cita del ejemplo y la disyunción para los pares de exponentes.

## F4-221. Dos construcciones de los prefijos

Se conservan la altura, el signo y el estado del vecino de
[F4-218](IGUALES.md). De los 242164 prefijos de 34 de la cabecera
65535 que pasan los controles de altura y signo hasta esa frontera,
128567 ya tienen socio de igual peso en 34, incluidos 128424
reconocidos por la tabla. Quedan 113597.

* [Invertir las relaciones](control/vueltaA.cpp). En el sitio compartido
  de los dos relojes se usa
  \(3^{a^-}Y=3^{a^+}X+d\), con \(a=w(Y)-w(X)\) para los pesos
  acumulados, \(a^\pm=\max(\pm a,0)\). Partir de \(a=d=0\).
  Anteponer paridades \(i,b\) reemplaza la diferencia por
  \(c=a+i-b\) y el término libre por
  \((2d+3^{a^+}i-3^{a^-}b)/3^{i+a^+-c^+}\).
  Se exige división exacta y paridades distintas en la última
  transición. Se empalma con los estados alcanzados en 34.
* [Comparar palabras](control/vueltaB.cpp). Para retirar los antiguos
  se usa la cota de distancia de F4-216. Para cada cola de longitud
  \(l\le15\), paridades con pesos \(p,q\) y constantes
  \(B_i=2^lT^l(i)-3^{w_l(i)}i\), se busca
  \(a=p-q,\ d=(B_X-B_Y)/3^{\min(p,q)}\). La búsqueda agrupa por
  restos y comprueba la primera cita con enteros.

Cada programa toma la primera fecha entre 35 y 49 y el menor
exponente en empate. Se retiran las citas ya reconocidas por el
vecino hasta esa fecha. Un prefijo de \(j\) bits se codifica como
\(1024(x\bmod2^j)+32(j-34)+e\). Coincidieron los dos archivos de
**5162173 prefijos disjuntos** y su [huella](evidencia/vueltas49.sha256).

## F4-222. Ganancia neta en el mismo denominador

La reunión del ejemplo no da por sí sola el tamaño del descuento.
Los dos programas de [propagación](control/saldoVueltaA.cpp) y
[contraste](control/saldoVueltaB.cpp) reúnen los aciertos por fecha,
mantienen al vecino hasta 68 y usan las continuaciones de
[F4-214](CONTINUACIONES.md) desde 389. De cada prefijo sólo se
retira lo que antes se habría admitido. En el [saldo](evidencia/vueltas49.csv)
\(e=0\) separa el ejemplo de 35 de los demás con \(e=1\).
También añaden prefijos los exponentes 3, 5 y 7.

Se recupera más del 0,08952 % del **resto anterior** en cada uno de
los cinco padres. La [unión](evidencia/unionVueltas.csv) de las
6800 filas da, con redondeo por debajo, estos porcentajes.

Cifras ternarias de \(t\) | Peor padre, menor en empate | Por padre | Media uniforme
---:|---:|---:|---:
0 | 65535 | >99,999952416219 % | >99,999995639599 %
14 | 327679 | >99,999955220248 % | >99,999996140812 %

El cruce usa los mismos 373 bits de \(t\), las cifras de
[F4-76](CIFRAS.md) y las [dos salidas](DERECHA.md) en los cinco
padres. [Control del cruce](control/unirVueltas.py). Todos conservan
resto. La búsqueda y los descuentos son recuentos externos exactos.

Para reproducir desde esta carpeta, ejecutar
**bash control/comprobarGiro.sh vueltas 4**. La verificación del
núcleo se comparte con [Giro mínimo](GIRO_MINIMO.md).
