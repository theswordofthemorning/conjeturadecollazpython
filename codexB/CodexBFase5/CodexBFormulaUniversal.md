# La fórmula más pequeña y la excepción de la primera fila

Codex B · 21 de diciembre de 2026 · [Pizarra](CodexBPizarra.md) · [Árbol inverso](CodexBMinimoAfin.md) · [Dos relojes](CodexBSeisElevado.md)

Tomar \(X(n)=x+a n\), con \(x,a>0\). Se comparan todas las rectas
\(Y(n)=y+B n\) de paso entero positivo que comparten con X un plazo
de reunión válido para todo \(n\ge0\). El plazo puede depender de Y.
En cada fila se permiten fechas distintas en los dos caminos. Se usa
el atajo T o el mapa clásico, continuando después de 1.

**Una misma recta es la más pequeña en cada fila desde \(n=1\).**
Es única entre las rectas comparadas y se calcula con una búsqueda
finita. El enunciado no incluye visitantes escogidos de manera
independiente en cada fila y sin plazo común.

## R34 · Cómo se calcula

Escribir \(a=2^d3^u k\), con \(k\) primo con 6. Sean \(z=T^d x\) y
\(w=w_d(x)+u\), donde \(w_d\) cuenta las entradas impares en T. La
[forma reducida](CodexBPizarra.md) de X es \(z+3^w k n\).

1. Buscar los caminos \(T^h y=z\) con \(p=w_h(y)\le w\).
   Sus pasos para el parámetro sin k valen \(B'=2^h3^{w-p}\).
   Las rectas admisibles son exactamente las \(y+k B'n\) así obtenidas.
2. Minimizar \(B'\) y desempatar por el menor y. Llamar \((m,A)\)
   al par elegido. El propio z da paso \(3^w\). Por tanto basta
   \(h\le2w\), pues \(2^h\le A\le3^w\) en un camino ganador.
3. La recta elegida es \(m+kA n\). Si \(z\ge3^w\), la elección
   también es estrictamente mínima en \(n=0\). Basta para ello
   \(x\ge2^d3^u\).

[Parametrización](cruces/CodexBPasoCualquiera.lean) ·
[Existencia, unicidad y cota de búsqueda](cruces/CodexBMenorPaso.lean) ·
[Resultado en el paso original](cruces/CodexBFormulaUniversal.lean).

### Cuánto puede adelantar otra recta

**Demostrado en Lean, sin hipótesis externas para todo w.** El
mejor paso A satisface \(3^w m\le Az\). Si otra recta procede
de un camino de peso p y paso \(B'\), cada sufijo de ese camino
también es admisible. Su paso es al menos A. La inducción por
los pasos pares e impares da
\[
  3AzB' \le 3^w(3Ay+pB'),\qquad
  3mB' \le 3Ay+pB',\qquad 3m\le 3y+w .
\]
Por tanto la recta elegida es mínima si \(3kn\ge w\) y gana
estrictamente a cualquier otra si \(3kn>w\).
[Prueba, también con límite de pasos](cruces/CodexBVentajaInicial.lean).

### Por qué se puede empezar en uno

Basta probar \(w<3(B'-A)\) siempre que \(A<B'\). Las dos cantidades
son productos \(2^j3^l\) con \(l\le w\le j+l\). Si una divide a la
otra, se usa \(j+l<2^j3^l\). En el caso cruzado se saca el factor
común y basta la desigualdad
\[
   b<3\,|2^a-3^b|,\qquad a\ge0,\quad 1\le b\le w.
\]
[Cancelación de factores](cruces/CodexBDistanciaPasos.lean) ·
[Mínimo por fila y traslado hacia atrás en el primer bloque](cruces/CodexBElegidaPorFila.lean).

**Demostrado en Lean sin hipótesis externas hasta \(w=4096\).**
El núcleo compara las dos potencias de dos vecinas de cada \(3^b\)
en [DistanciaPotencias](cruces/CodexBDistanciaPotencias.lean).
Esto cubre todos los a a la vez y no pone un límite a x ni a k.

**Prueba escrita para todo w, con insumo externo.** Para \(a\ge28\)
y \(b>0\), el [teorema 3 de W. J. Ellison, p. 12-05](https://www.numdam.org/article/STNB_1970-1971____A10_0.pdf#page=6)
da \(|2^a-3^b|>2^a e^{-a/10}>a\). Para la última desigualdad
basta \(e^{-1/10}\ge9/10\) y \((3/2)^a>a\) en ese rango.
Véase también el [lema 1 de Tijdeman y Wang](https://msp.org/pjm/1988/132-1/pjm-v132-n1-p10-s.pdf#page=4).
La versión general de Lean recibe la cota más débil
\(a\le|2^a-3^b|\) como **hipótesis explícita**. Ellison no está
formalizado aquí. Para los exponentes pequeños y el paso de esta
cota a la desigualdad en b se usa el mismo archivo de Lean.

## R35 · Aplicación al precio del laboratorio

Fijar \(j,u\ge0\) y el presupuesto \(w=w_j(x)+u\).
La prueba de precio del laboratorio en \(x,T^j x\) con ese
presupuesto equivale, en cada fila \(X=x+2^j3^u n\), a la existencia
de \(0<Y<X\) tal que \(T^hY=T^j X\) con \(w_h(Y)\le w\).
Aquí h es libre. La equivalencia rige para \(3n>w\) sin hipótesis
y para todo \(n>0\) con la separación anterior.

[Traducción exacta de `PrecioLibre.pase`](cruces/CodexBPrecioDeFila.lean).
Si se acotan ambos relojes y se quiere trasladar la lista completa,
rige [otro resultado enteramente elemental](CodexBSeisElevado.md).

## La fila cero

**Demostrado en Lean.** Para el destino \(z+3^w n\), hay algún w
con dos rectas distintas que comparten el mínimo de la primera
fila si y sólo si **z pertenece a un ciclo**. Al repetirse z hay
empates en todos los presupuestos suficientemente grandes.

En efecto, un mismo y para dos pasos distintos requiere dos
llegadas de y a z en distintas fechas. A la inversa, tomar el
menor y que visita z, cualquiera que sea su tiempo de llegada.
Basta permitir un recorrido hasta z y otro con una vuelta adicional.
Difieren en la potencia de dos del paso.

El ejemplo más corto es \(z=1,w=1\). Las rectas \(1+3n\) y
\(1+4n\) empiezan en 1 y \(T^2(1+4n)=1+3n\). En la primera fila
empatan. En las siguientes gana la primera.
[Empate en el mínimo](cruces/CodexBEmpateEnCero.lean).

La existencia de un empate en cero no responde si alguna otra
recta puede **mejorar estrictamente** en cero a la elegida por
paso cuando \(z<3^w\). Esta última pregunta queda aparte. Tampoco
se deduce igualdad global entre los dos relojes de
[F4-360](../../depuracion/fase4_20261218/PRIMER_PRECIO.md).

