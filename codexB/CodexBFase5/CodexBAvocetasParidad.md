# Avocetas · Repetir las excepciones de dos parejas

[Volver al resultado principal](CodexBAvocetas.md) · R629–653.
Usamos el atajo \(T\) en los positivos y contamos los impares antes
de cada paso. Una cita de plazo \(q\) significa \(T^u y=T^v z\)
para dos fechas independientes \(0\le u,v\le q\). En `Identicos` no
se fija plazo. Las trayectorias continúan después de llegar a 1.

## Qué bastaría demostrar

Fijemos \(x>0,\ a\ge0,\ m>0\), un conjunto finito no vacío \(S\)
de prefijos naturales distintos y \(L\ge0\). En profundidad \(d\)
y sufijo \(1\le i<2^d\) escribimos

\[
 y_p=a+m(2^d p+i),\qquad
 b_p=[y_p\text{ se reúne con }x],\qquad
 b=\bigoplus_{p\in S} b_p .
\]

[R640](cruces/CodexBAvocetasParidad.lean) demuestra la equivalencia de Collatz con la condición siguiente.
En profundidades arbitrariamente grandes, **cada** bloque de \(L+1\)
sufijos consecutivos contiene alguno con \(b=|S|\bmod 2\).
El resultado en el otro sentido es fuerte. Si existen dos clases
distintas de trayectorias, en **cada** nivel suficientemente alto hay
un bloque entero de cada una de las dos paridades.

Para \(p<q<r<s\) la excepción de la primera pareja es \(b_p\oplus b_q\).
La de la otra es \(b_r\oplus b_s\). [R642](cruces/CodexBAvocetasExcepciones.lean) admite tanto que fallen ambas
parejas como que acierten ambas, con tal de que en un sufijo del bloque
los dos indicadores sean iguales. La marca se refiere a la clase de \(x\).
Que dos marcas sean cero no certifica una reunión de sus dos números.

Un certificado suficiente más concreto consiste en repartir todos los
prefijos por parejas que de verdad se reúnan. Se puede cambiar el reparto
con el sufijo ([R641](cruces/CodexBAvocetasParejas.lean)). Para \(0,1,2,3\) y fechas acotadas, `tablero` de [R652](cruces/CodexBAvocetasDecision.lean)
es una prueba ejecutable sobre todos los bloques. Por [R653](cruces/CodexBAvocetasCobertura.lean)

\[
 \mathrm{Collatz}\quad\Longleftrightarrow\quad
 \forall H\ \exists d\ge H\ \exists q,\quad
 \operatorname{tablero}(a,m,L,d,q)=\mathrm{true}.
\]

Quedan cuantificadores sin cota. Una profundidad y un reloj concretos
sólo certifican un tablero.

## Idea de la prueba de paridad

1. Sobre bits, \(\Delta_h f(t)=f(t+h)\oplus f(t)\). Todos estos operadores
   conmutan. Una ecuación \(\prod\Delta_{h_i}f=0\) con saltos positivos
   determina el próximo bit por los anteriores. Se puede prolongar una
   solución finita y conservar dos ecuaciones si sobra el espacio exigido
   por ambas. Para saltos \(Xh_i\) sirve el período \(X\prod_i(2h_i)\).
   Dos escalas coprimas permiten quitar el factor de escala ([R629](cruces/CodexBAvocetasDiferencias.lean)–[R631](cruces/CodexBAvocetasRitmo.lean)).
2. Una suma nula de filas desplazadas a distintas velocidades da una
   ecuación de diferencias para la última. Al restar la relación trasladada
   con la menor velocidad desaparece una fila. Las demás aportan factores
   con saltos dados por las diferencias de velocidades. La inducción
   elimina todas las demás filas ([R632](cruces/CodexBAvocetasEliminacion.lean) y [R633](cruces/CodexBAvocetasTriangulo.lean)).
3. Las escalas de potencias de 2 y 3 se pueden elegir tan cercanas
   como requiera un bloque finito. Con los solapes de [R634](cruces/CodexBAvocetasEscalas.lean) y [R635](cruces/CodexBAvocetasVentana.lean)
   se recupera un período fijo en intervalos diádicos tan altos como
   haga falta. El transporte usa
   \(T^d(2^d p+i)=3^{w_d(i)}p+T^d i\). La invariancia de la marca al
   avanzar \(T\) y el levantamiento de las unidades módulo 3 impiden
   que una última fila no constante tenga esa rigidez ([R636](cruces/CodexBAvocetasColumnas.lean)–[R638](cruces/CodexBAvocetasFranjas.lean)).
4. [R639](cruces/CodexBAvocetasPreguntas.lean) y [R640](cruces/CodexBAvocetasParidad.lean) aplican esa contradicción a las marcas de los prefijos
   elegidos. Cambiar un bit de fila por su complementario intercambia
   las dos paridades. Los bloques comunes se instalan en todos los
   niveles suficientemente altos.

## Por qué un margen fijo no cubre los bloques

Supongamos \(T^h x=1\) y pongamos \(d=h+t,\ e=t\bmod2\). Por [R648](cruces/CodexBAvocetasDosFases.lean)

\[
 T^d(x+2^d b)=1+e+3^{w_h(x)+\lfloor t/2\rfloor+e}b .
\]

Si \(b>0\), una cita con \(x\) de plazo \(q\ge d\) exige
\(3^{w_d(x)}<2^{q-d+h+1}\). Cada paso divide como máximo por 2.
Con \(2^{84}<3^{53}\), [R649](cruces/CodexBAvocetasDemora.lean) y [R650](cruces/CodexBAvocetasPendiente.lean) obtienen

\[
 95d+84 w_h(x)<53q+95h+53.
\]

En cualquier progresión se pueden fijar \(L+1\) sufijos positivos
consecutivos que tienen una llegada común a 1 y un mismo peso ([R651](cruces/CodexBAvocetasTramo.lean)).
Ninguno puede emparejar el prefijo cero con otro positivo cuando
\(53q+C\le95d\), para cierta constante \(C\) y todo \(d\) grande.
Así falla **todo** reloj \(q=d+B\) de margen fijo. La clasificación
de columnas de [cuatro prefijos](CodexBAvocetasCuatro.md) a plazo \(d+5\)
estudia una parte bien delimitada del problema.
