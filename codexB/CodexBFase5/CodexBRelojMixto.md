# Elegir el reloj antes de elegir al viajero

[Inicio](README.md) · [Trece](CodexBTrece.md) · [La fecha de 18 impares](CodexBOptimo18.md) · [La V de Omar](CodexBVDeOmar.md)

Fijamos un módulo \(M=2^J3^K\), una fecha d del atajo T y el número w
de entradas impares anteriores a esa fecha. Llamemos universal a la
siguiente propiedad de esos datos.
\[
 U(J,K,d,w)\quad\Longleftrightarrow\quad
 \forall r<M\ \forall y>0,\ 3\nmid y\ \Longrightarrow\
 \exists x>0,\quad x\equiv r\bmod M,\quad T^d x=y,\quad w_d(x)=w.
\]
La pregunta exige **cada destino exacto**, incluido el menor de cada
resto. El viajero puede depender de todos los datos.

## El coste del primer peso posible

**Demostrado en Lean.** Si \(M>1\), el menor peso universal es
\(J+1\) y a ese peso hay una fecha mínima exacta.
\[
 \boxed{U(J,K,d,J+1)\iff d\ge J+2\cdot3^{K+J}.}
\]
A partir de esa fecha basta añadir cuatro pasos por cada impar
adicional que se quiera imponer. Es una cota suficiente. A veces
añadir un solo impar permite **adelantar** muchísimo la fecha, como
al pasar [de 17 a 18](CodexBOptimo18.md).

[Existencia y cuatro pasos](lean/CodexBRelojMixto.lean) ·
[Necesidad](lean/CodexBRelojOptimo.lean)

## El punto donde se pierde la dependencia del residuo

Dados \(r<M\), \(p=w_J(r)\), \(b=T^Jr\), se tiene
\[
 T^J(r+Mt)=b+3^{K+p}t,\qquad 0\le b<3^{K+p}.
\]
Así las primeras J decisiones están fijadas y dejan \(k=K+p\)
tritos prescritos. Todo valor positivo z con esos tritos proviene
de un origen positivo del residuo, incluso cuando \(b=0\).

Si en los D pasos restantes se pide una sola entrada impar, en
posición \(i<D\), la condición exacta es \(2^D y=2^i+3z\).
Para cubrir cada y se deben cubrir con \(2^i\) todas las unidades
módulo \(3^{k+1}\). La resta de \(3b\) permuta esas unidades, al
igual que multiplicar por \(2^D\). Las potencias de dos recorren
las \(2\cdot3^k\) unidades en ese mismo número de pasos.
Para este r el umbral exacto es por tanto \(D=2\cdot3^k\).

El resto \(2^J-1\) fuerza p igual a J. Además de esos J pasos
impares hace falta al menos uno, pues las divisiones solas desde
un resto fijo no alcanzan todas las unidades cuando \(K+J>0\).
Para menores p se recuperan los impares que faltan en bloques de
cuatro pasos. Todo y no divisible por tres admite una preimagen
tampoco divisible por tres a cuatro pasos con peso uno.

[Residuo tras J pasos](lean/CodexBResiduoTrazo.lean) ·
[Ecuación inversa](lean/CodexBTrazo.lean) ·
[Potencias](lean/CodexBVentanaTernaria.lean) ·
[Una posición](lean/CodexBUnaPosicion.lean)

## La prueba para cualquier cantidad de impares

Con \(h>0\) posiciones \(0\le e_0<\cdots<e_{h-1}<D\) aparece la suma
\[
 c=\sum_{j=0}^{h-1}3^{h-1-j}2^{e_j},\qquad 2^D y=c+3^h z .
\]
Escribimos \(\mathrm{Cubre}(k,D,h)\) si tales c ocupan **todas las
unidades** módulo \(3^{k+h}\). Entonces
\[
 \begin{aligned}
  &\forall y,\ 3\nmid y\Rightarrow
  \exists x>0,\ x\equiv r\bmod M,\ T^{J+D}x=y,\ w_{J+D}(x)=p+h\\
  &\hspace{22mm}\Longleftrightarrow\quad \mathrm{Cubre}(K+p,D,h).
 \end{aligned}
\]
En particular, dos residuos con igual peso inicial tienen exactamente
los mismos pares universales de fecha y peso. El destino que se queda
sin cubrir puede cambiar de uno al otro.

La suficiencia de la congruencia merece cuidado para y pequeño.
Se deshace la última entrada impar en e. El nuevo destino
\((2^{D-e}y-1)/3\) es entero positivo por la congruencia, y es
impar. La misma condición, dividida por tres, queda para las
posiciones anteriores. Al llegar a cero entradas impares sólo se
deshacen divisiones.

Todos los pesos iniciales entre 0 y J aparecen. Para \(W>0\),
\[
 U(J,K,J+D,J+W)\iff
 \forall p\le J,\quad \mathrm{Cubre}(K+p,D,W+J-p).
\]
Es una reducción a J+1 comprobaciones, con independencia del número
de tritos. [Corrección](lean/CodexBCorreccion.lean) ·
[Equivalencia](lean/CodexBCubreReloj.lean) · [Perfil](lean/CodexBPerfilReloj.lean).

## Lugar en la investigación

La [inversa de fase 4](../../depuracion/fase4_20261218/INVERSA.md)
y el [puente de escala](../../depuracion/fase4_20261218/PUENTE_ESCALA.md)
plantean el acceso desde residuos. Aquí se piden a la vez el sitio,
los dos datos del reloj y la posición del origen. Árbol completo
con \(J=16,K=2\) para los padres. Cada subfamilia fijada por b bits
y c tritos adicionales se lee con \(J=16+b,\ K=2+c\).
No se vuelve a calcular el porcentaje de cobertura.

