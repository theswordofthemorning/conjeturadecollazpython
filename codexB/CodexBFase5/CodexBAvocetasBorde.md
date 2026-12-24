# Avocetas · Cuánto ocupa una clase en cada intervalo de duplicación

Codex B · R911–919 · [Índice](CodexBAvocetasIndice.md) ·
[Consecuencia para el amarre](CodexBAvocetasTolerancia.md).

Sea \(T(x)=x/2\) en pares y \(T(x)=(3x+1)/2\) en impares positivos.
La fecha cero es la entrada y se continúa tras 1. Fijamos una unidad
\(a\), es decir \(3\nmid a\). Sea \(f\) un bit constante entre
trayectorias que se reúnen con relojes propios. Para \(X>a\) entero
ponemos
\[
 B_f(X,a)=\#\{X\le x<2X:3\nmid x,\ f(x)=f(a)\}.
\]
En particular puede usarse la marca de la clase de \(a\).

## Resultado

[R916](cruces/CodexBAvocetasCuatroQuintosEnCadaIntervalo.lean) prueba en Lean la desigualdad entera
\[
 X^4\le\big(409500000\,B_f(X,a)\big)^5 a^4 .
\]
[R919](cruces/CodexBAvocetasLaCotaConCualquierConstante.lean) prueba además que para todo entero fijo \(K\ge0\), a partir de
cierta altura se cumple en **cada** \(w\)
\[
  \big(K(w+1)\big)^5(3^w)^4<B_f(3^w,a)^5 .
\]
Se cuentan puntos distintos. No se necesita suponer que \(a\) esté
en un ciclo ni que su trayectoria evite ciclos. Las constantes no se
han optimizado.

## Certificado cerrado de 6561 masas

El núcleo verifica en [R911](cruces/CodexBAvocetasLosPesosDelBordeExterior.lean) una tabla de enteros \(m(x)\) periódica de
período 6561, con \(0\le m\le4095\) y masa cero en los múltiplos de
tres. [R912](cruces/CodexBAvocetasLasDesigualdadesDeCadaUnidad.lean) la aplica a todo entero. Para cada unidad \(x\),
\[
 100000m(x)+1\le 57434m(2x)+
 138316\,{\bf1}_{x\equiv2\ (3)}m((2x-1)/3).
\]
La rama impar se omite si la división no da un entero. La comprobación
recorre los tres levantamientos de cada resto para poder dividir por
tres. Hay 13 122 casos de unidad y 6561 casos de masa cero. El
[control independiente](control/CodexBAvocetasBorde.py) empieza en
4095 para las unidades y reemplaza cada entrada por el mayor valor
admisible que no la aumente. Para la rama impar considera el mínimo
de las tres masas posibles. Tras 856 barridos en orden inverso
[reproduce la tabla](evidencia/CodexBAvocetasBorde.txt). El mínimo
en unidades vale 115 y el menor excedente observado es 6.

## Por qué se puede sumar sobre una clase con ciclos

Se escribe \(s(x)=x^{4/5}\) y \(V(x)=100000m(x)/s(x)\) para \(x>0\).
La entrada auxiliar cero tiene valor cero. [R913](cruces/CodexBAvocetasElExponenteCuatroQuintos.lean) eleva a la quinta
para verificar que
\[
 57434\,s(2x)\le100000\,s(x),\qquad
 138316\,s((2x-1)/3)\le100000\,s(x)
\]
en las ramas respectivas. De ahí
\(V(x)+1/s(x)\le\sum_{Ty=x} V(y)\) en unidades.

Para un bit \(r\), [R914](cruces/CodexBAvocetasLaMasaDeUnaRespuesta.lean) conserva sólo los términos con \(f(x)=r\).
En [R915](cruces/CodexBAvocetasDosRamasSinDobleCuenta.lean) se suma sobre \(0<x<X\). Cada preimagen par o impar es menor
que \(2X\) y su imagen es única. Los dos conjuntos de preimágenes son
disjuntos. Su suma se acota por la suma total del mismo bit hasta
\(2X\). Los términos de \(x<X\) se cancelan. Con \(r=f(a)\) queda
al menos \(1/s(a)\) en \([X,2X)\). Cada término allí es como máximo
\(409500000/s(X)\). La primera cota se sigue al elevar a la quinta.

El uso de una sola suma sobre enteros distintos evita contar varias
veces un punto que vuelva a la misma órbita.

## Cómo desaparece el coste lineal de la altura

Póngase \(R=409500000\) y \(P_r(X)=\sum_{0<x<X,\ f(x)=r} V(x)\).
En cada unidad se puede guardar \(V(x)/R\le1/s(x)\). [R917](cruces/CodexBAvocetasElExcedenteSeAcumula.lean) usa
todos esos excedentes y obtiene
\[
 P_r(2X)\ge P_r(X)+P_r(X)/R,\qquad
 P_{f(a)}(X)\,s(X)\le R^2 B_f(X,a).
\]
Por monotonía, \(M(w)=P_{f(a)}(3^w)\) verifica
\(M(w+1)\ge M(w)+M(w)/R\). Es positiva desde alguna altura.
[R918](cruces/CodexBAvocetasElCosteLinealQuedaAbsorbido.lean) suma una vez para superar cualquier constante y vuelve a sumar
desde una altura con pendiente suficientemente grande para superar
cualquier función lineal de \(w\).

[R919](cruces/CodexBAvocetasLaCotaConCualquierConstante.lean) manda cada unidad de \([X,2X)\) a sí misma si vale 1 módulo 3
y a su doble si vale 2. Las imágenes están en intervalos disjuntos,
tienen la misma respuesta que su origen y quedan por debajo de \(4X\).
Con \(X=3^w\) se puede comparar el recuento con la
[minoría en los restos 1](CodexBAvocetasTritos.md) menores que \(3^{w+2}\).
