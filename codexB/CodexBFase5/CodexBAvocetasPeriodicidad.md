# Avocetas · A cada distancia fija la respuesta termina siendo periódica

Codex B · R1102–1117 · [El criterio de las dos parejas](CodexBAvocetas.md) ·
[Las rachas de ocho y nueve](CodexBAvocetasRachasDeOchoYNueve.md).

**Teorema en Lean, sin estimaciones externas.** Sean \(k\ge1\) y
\(t\ge3\) fijos. En las alturas \(d\) con \(k<2^d\) se observa la
columna \(i=2^d-k\) del tablero binario de [R653](cruces/CodexBAvocetasCobertura.lean). La pregunta es si hay
un reparto en dos parejas y cuatro relojes entre 0 y \(d+t\) que
reúnan ambas parejas. Esta respuesta **termina siendo periódica en
\(d\)**. Si hay infinitos aciertos, contienen una progresión aritmética
completa. Si no, su número total es menor que

\[
        3^t+B(t,k)(4k-1),\qquad
        B(t,k)=8\cdot2^t(9\cdot2^t+3^t)k .
\]

Un certificado de infinitud consta de dos fechas y un cálculo en
una tabla finita. El teorema no proporciona una cota para la última
fecha donde haya que buscar ese certificado.

## El mapa que gobierna las distancias

Usamos el atajo \(T\) con \(3x+1\) dividido por dos en impares, y
\(S\) con \(3x-1\) dividido por dos en impares. En pares ambos dividen
por dos. Las órbitas continúan al llegar a uno. Ponemos
\(K_a=S^a(k)\), \(w_a=\#\{j<a:K_j\text{ impar}\}\),
\(M_a=3^{w_a}\). Por [R678](cruces/CodexBAvocetasReflejo.lean)–[R679](cruces/CodexBAvocetasPesoReflejado.lean), [R1104](cruces/CodexBAvocetasLasDosEscalasDelReflejo.lean) y [R1105](cruces/CodexBAvocetasElFinalVistoDesdeElOtroExtremo.lean), las ramas
\(X_p=2^d(p+1)-k\), \(0\le p\le3\), cumplen
\[
   T^a X_p=2^{d-a}M_a(p+1)-K_a\quad(0\le a\le d),\qquad
   1\le K_a\le M_a k/2^a .
\]

Hay una suma telescópica para **toda** órbita positiva de \(S\),
entre o no en un ciclo. Las dos paridades dan
\(2(4S(x)-1)=3^{x\bmod2}(4x-2)\). Por tanto

\[
 \sum_{j=0}^{n-1}\frac{2^j}{M_j}
       +\frac{2^n(4K_n-1)}{M_n}=4k-1 .
\]

Por [R1102](cruces/CodexBAvocetasLaSumaDelReflejo.lean)–[R1103](cruces/CodexBAvocetasLasAlturasDePocoCrecimiento.lean), para cada entero \(B>0\) hay menos de
\(B(4k-1)\) fechas con \(M_d\le B2^d\), pues cada una consume
al menos \(1/B\) de esa suma. En adelante llamamos altas a las fechas
con \(M_d>B(t,k)2^d\). Son todas salvo un conjunto finito.
Como \(M_d\le4^d\), en una fecha alta se tiene \(2^d>B(t,k)\)
y la columna está dentro del tablero.

## La parte del trayecto que se puede ignorar

Se prolongan dos relojes con igual salida hasta que el mayor marque
\(d+t\) ([R643](cruces/CodexBAvocetasCopias.lean)). Supongamos que el otro quedó en \(a\le d\).
Llamemos \(x=T^d X_p\), \(X=T^a X_q\), \(H=2^t\),
\(N=2^{d-a}\), \(F=M_d\), \(G=M_a\). Con \(A\) igual a tres
al peso de los \(t\) pasos finales de \(x\), por [R1105](cruces/CodexBAvocetasElFinalVistoDesdeElOtroExtremo.lean)

\[
    HX=Ax+R,\quad 0\le R<3^t,\quad
    x+K_d=F(p+1),\quad X+K_a=GN(q+1).
\]

Como \(2k\le2^d\), vale \(2K_d\le F\). Luego \(AF\le8HGN\).
En la igualdad
\[
  HGN(q+1)+AK_d=AF(p+1)+R+HK_a
\]
los términos principales son múltiplos de \(G\). Son distintos
porque \(H\) es coprimo con \(AF\) y \(0<p+1<H\). De aquí
\(G\le AK_d+R+HK_a\). Al multiplicar por \(2^a\) se obtiene
\[
  2^aG\le 8HGk+3^tGk+HGk.
\]
Se usaron \(2^dK_d\le Fk\), \(2^aK_a\le Gk\) y
\(2^a\le Gk\). Finalmente
\(F\le8HG N\le8H2^a2^d\le B(t,k)2^d\), en contradicción con la
altura elegida. Así [R1106](cruces/CodexBAvocetasElPrecioDeUnRelojAnterior.lean)–[R1109](cruces/CodexBAvocetasTodoElRelojEnLaLlegada.lean) dejan sólo los relojes posteriores al
corte. Se preserva incluso la respuesta de cada pareja.

## Una tabla para todas las entradas

Para \(M=M_d,\ K=K_d\) se tiene \(3^t(K+1)\le M\) en las fechas
altas. Sobre la rama \(Y_p=M(p+1)-K\), para un reloj \(a\le t\),
escribimos
\[
  2^t T^a Y_p=M D_p(p+1)+E_p-D_pK,\quad
  D_p=2^{t-a}3^{w_a(Y_p)},\quad 0\le E_p<3^t .
\]
Aquí \(w_a(Y_p)\) cuenta los impares de **\(T\)** desde \(Y_p\) y
\(E_p\) es el término aditivo de esos pasos a la escala común.
Cada \(D_p\) está entre 1 y \(3^t\). Para una igualdad entre
dos ramas se pasa cada término negativo al lado contrario. Como
\(E_p+D_q K<M\), las dos condiciones exactas son
\[
 D_p(p+1)=D_q(q+1),\qquad E_p+D_qK=E_q+D_pK.
\]

Si \(p\ne q\), entonces \(D_p\ne D_q\), luego \(K<3^t\).
Los datos se conservan al cambiar \(M\) por cualquier entero
suficientemente grande con el mismo resto módulo \(2^t\) ([R1110](cruces/CodexBAvocetasLasDosCifrasDelReloj.lean)–[R1112](cruces/CodexBAvocetasLaSegundaCoordenadaDeLaTabla.lean)).

La tabla de [R1113](cruces/CodexBAvocetasLaTablaDelBordeDerecho.lean) usa \(K\) y \(r=M\bmod 2^t\). Da falso si
\(K\ge3^t\). En otro caso toma
\(M'=2^t3^t(K+1)+r\) y decide las reuniones entre
\(M'(p+1)-K\) con plazo \(t\). Es la **misma tabla para todo \(k\)**.
La respuesta es exacta en todas las fechas altas y el número total
de discrepancias está acotado por la suma telescópica.

## Dos fechas certifican infinitos aciertos

[R1114](cruces/CodexBAvocetasLaVueltaDeUnaDistancia.lean)–[R1116](cruces/CodexBAvocetasCuantosAciertosObliganARepetir.lean) dan el criterio necesario y suficiente
\[
 \exists a\ge0,\ r>0:\quad
 K_{a+r}=K_a\quad\text{y la tabla da acierto en la fecha }a .
\]
En efecto, cada vuelta de \(r\) pasos multiplica \(M\) por la
misma potencia de tres. Después de \(2^{t-2}\) vueltas, [R1090](cruces/CodexBAvocetasLaVueltaDelTresEntrePotenciasDeDos.lean)
garantiza el regreso de su resto binario. Toda la secuencia posterior
de la tabla se repite con período válido \(r2^{t-2}\).

Si hay infinitos aciertos reales, hay infinitos de la tabla, que sólo
admite finitas distancias de acierto. Alguna se repite. Sin certificado,
cada distancia pequeña se usa a lo sumo una vez al acertar. Sumando
las discrepancias resulta la cota anunciada. En particular, si
la órbita reflejada no repite valores, la respuesta acaba siendo
siempre falsa. [R1117](cruces/CodexBAvocetasLaPeriodicidadDeLaRespuesta.lean) junta los dos casos.

**Límite.** La altura desde la que vale la periodicidad puede depender
de la columna. La variable \(k\) recorre hasta \(2^d-1\) en el tablero,
y el plazo de [R653](cruces/CodexBAvocetasCobertura.lean) se puede elegir sin tope de antemano. No se ha
obtenido la cobertura global.
