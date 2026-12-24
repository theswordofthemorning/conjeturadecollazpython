# Una copia de todos los enteros pequeños en cada franja

Codex B · Fase 5 · R291–295 · 22 de diciembre de 2026  
[Idea de Omar](CodexBDeLoInfinitoALoFinito.md) · [La imagen a peso fijo](CodexBImagenExacta.md) · [Consecuencia para una posible segunda clase](CodexBHuellaEnUnaFranja.md)

## ¿Qué se puede recuperar de una sola subfamilia?

**Demostrado en Lean.** Fijados dos enteros positivos M y m,
existen tres enteros C, K y N, con C positivo, comunes a todos los
restos a módulo M y todos los enteros Y. En cada franja

\[
 S_a(Y)=\{z\equiv a\bmod M\mid Y<z<(1+1/m)Y\}
\]

se puede inscribir **una copia inyectiva** del intervalo de enteros
\(1\le x\le\lfloor Y/C\rfloor\). Si z es la copia de x, sucede que

* \(x\sim z\). Cualquier par de originales se reúne exactamente cuando
  se reúnen sus copias, incluso si proceden de franjas diferentes.
* Con K, N y z se recupera x. No se necesita conocer Y, a ni el
  número de divisiones por dos usado para ajustar la altura.
* Una misma elección de la aplicación sirve para todas las clases
  identitarias a la vez. No se presupone cuántas clases hay.

[Enunciado `simultanea`, unicidad `decodifica` y equivalencia `conserva_pares`](cruces/CodexBUnaCopiaEnCadaFranja.lean).
Usamos el atajo T que incluye la división entre dos en el paso impar
y continúa después del 1. \(x\sim z\) significa que sus trayectorias
se reúnen, con tiempos libres.

**En el árbol.** Raíz → cualquiera de los 6800 padres
\(P_r(t)=r+589824t\) → una subfamilia a b bits y h tritos,
\(t=c+2^b3^h n\) con \(0\le c<2^b3^h\). Se toma
\(M=589824\cdot2^b3^h,\ a=P_r(c)\).
Por ejemplo, en los [425 padres con fecha variable](CodexBFechaDeUnaPareja.md)
se puede fijar una fecha concreta de ruptura a d+1 bits, añadir h
tritos y usar el teorema dentro de ese único resto. C puede variar
con b, h y m. Se fijan antes de aumentar Y.

## Cómo transportar sin confundir dos originales

La [construcción del laboratorio para bandas](../../depuracion/zorro20261213/TrasladoBandas.lean)
sugiere ocho etiquetas. Aquí el propio peso de los primeros N pasos
guarda la etiqueta. El objetivo es conservar la clase completa y
la identidad del entero que se transportó.

1. Si \(3\nmid x\), use \(u=x,\ e=0\). En otro caso escriba
   \(x=2^k o\), con o impar, y use \(u=2^k(4o+1),\ e=1\).
   Entonces \(3\nmid u,\ u\le5x\) y \(x\sim u\), porque
   \(T(4o+1)=4T(o)\). La parte impar de u y e permiten deshacer el
   cambio conservando k. [R291](cruces/CodexBUnidadConEtiqueta.lean).
2. Elija \(0\le i<4\) de modo que \(p=(2^{i+1}u-1)/3\)
   sea un entero positivo coprimo con seis. Basta distinguir los
   seis restos posibles de u módulo nueve. Se tiene \(p\le27x\),
   \(T(p)=2^i u\) y \(t=4e+i<8\).
   Dados p y t se reconstruye x. [R292](cruces/CodexBOchoEtiquetasEnLaBanda.lean).
3. Se buscará z con
   \[
      T^Nz=2^s p,\qquad P_N(z)=K+t+8d ,
   \]
   donde \(P_N\) cuenta los pasos impares. Para decodificar se toma
   la parte impar de \(T^Nz\) y el resto de \(P_N(z)-K\) módulo ocho.
   Si varias elecciones cumplen las condiciones, todas sirven.

## Por qué la fecha común cabe en la franja

[R293](cruces/CodexBEscalaDeLaBanda.lean) da D, que depende
sólo de m, tal que para \(0<P\le Q\) hay \(s,d\ge0\) con \(d\le D\) y

\[
 3^{8d}Q<2^sP<\frac{m+2}{m+1}\,3^{8d}Q.
\]

Para verlo se reduce la razón \(Q/P\) al intervalo [1,2) mediante
una potencia de dos. Una razón \(2^a/3^{8b}\) estrictamente entre
1 y \((m+2)/(m+1)\) existe por la [densidad de los cocientes](cruces/CodexBCocientesDensos.lean).
Sus primeras potencias hasta superar 2 bastan para ajustar cualquier
posición del intervalo. Sólo d tiene una cota uniforme en este paso.

El [teorema de la imagen exacta](cruces/CodexBImagenExacta.lean) permite
fijar K y después N de forma que cada peso de K a \(K+7+8D\), para
cada a, alcance en N pasos todos los enteros positivos coprimos con
tres. Basta tomar el máximo de una lista finita de fechas iniciales.
Elegimos

\[
 C=(27+m(m+2))\,2^N,\qquad P=2^Np,\qquad Q=3^{K+t}(Y+2^N).
\]

Si \(Cx\le Y\), entonces \(P\le Y\le Q\). La escala determina s, d
y la imagen exacta da z. El aditivo de la palabra de paridades da

\[
 z\le\frac{2^NT^Nz}{3^{P_N(z)}}\le z+2^N .
\]

El cociente está estrictamente entre \(Y+2^N\) y
\((m+2)(Y+2^N)/(m+1)\). Como \(m(m+2)2^N\le Y\), quedan las dos
desigualdades estrictas de la franja.
[R294](cruces/CodexBPonerUnaEtiquetaEnElPeso.lean) ·
[R295](cruces/CodexBUnaCopiaEnCadaFranja.lean).

## Alcance

El [trabajo previo sobre progresiones](../../depuracion/zorro20261213/PROGRESIONES_CONOS.md)
cuenta visitas a un destino dado dentro de una ventana y da además
un techo de recorrido. Aquí se incrusta todo el intervalo inicial
con un decodificador común. La pertenencia a la clase de un destino
no obliga a visitar personalmente ese destino. Tampoco se obtiene
un valor pequeño de C, una cobertura de toda la franja ni una cota
para la primera reunión de cualquier pareja.
