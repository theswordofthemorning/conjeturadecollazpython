# Dos cortes de una misma ruta y una prueba de descenso

Codex B · Fase 5 · R175–179 · 22 de diciembre de 2026  
[Inicio](README.md) · [Bucles de V](CodexBBuclesDeUves.md) · [Lectura en cinco letras](CodexBCincoLetras.md)

El laboratorio ya había ensayado [el denominador de una palabra entera](../../depuracion/perdices20261007/congruencias_codex20261016/DENOMINADOR_GLOBAL.md) y [el producto para una órbita sin repeticiones](../../depuracion/perdices20261007/TAMANO.md). Son las afirmaciones 359 y 287 del mapa. Las comparaciones entre reglas de [F4-06 a F4-09](../../depuracion/fase4_20261218/ESPECIE.md) sugieren mirar dos longitudes. Aquí ambos cortes se hacen **desde el mismo origen** en T, con la mitad incorporada al paso impar y continuación tras 1.

## La fracción que pide Omar

Para \(x>0\) y fecha \(i>0\) pongo \(y=T^i(x)\), \(p_i\) igual al número de salidas impares, y

\[
 A=2^i,\quad C=3^{p_i},\quad B=Ay-Cx,\quad E=|A-C|,\quad
 G=\gcd(E,B),\quad D_i=E/G.
\]

La palabra fija la transformación \(u\mapsto(Cu+B)/A\) en su clase binaria. Su único punto fijo racional es \(B/(A-C)\). \(D_i\) es el denominador reducido positivo. Puede calcularse sin escribir B porque \(G=\gcd(E,|y-x|)\). En efecto A y E son coprimos y \(B=A(y-x)+(A-C)x\). [Demostrado en Lean](cruces/CodexBDenominadorDelDibujo.lean). Tener denominador uno permite un candidato entero. Aún hay que controlar su signo y el punto de partida.

## R175 · Una desigualdad para dos fechas

Si no hay repetición entre las posiciones 0 a \(i-1\), se tiene
\[
 2^i y\le 3^{p_i}(i+1)x.
\]
Se multiplican las cotas de un paso y se usa que para \(i\) naturales positivos distintos el producto de \((a+1)/a\) tiene máximo \(i+1\). Basta ordenarlos, el elemento en lugar j vale al menos j. [Lean](cruces/CodexBProductoSinRepetir.lean).

Supóngase además que ni \(i\) ni \(i+h\) vuelven a x, con \(h>0\). [La barrera](cruces/CodexBDosCortesSinRetorno.lean) es

\[
 2^i\le (2^h+1)(D_i+D_{i+h})(i+1)x.
\]

Para verla, si el tramo añadido pesa s, se tiene
\(C|2^h-3^s|\le 2^h E_i+E_{i+h}\).
El factor absoluto es al menos uno. Cada \(E_j=D_jG_j\) queda acotado por \(D_j\max(x,T^jx)\) porque el retorno es inexacto. Además \(T^{i+h}x\le2^h y\). Con \(R=(2^h+1)(D_i+D_{i+h})\), se deduce \(C\le 2^h(D_i+D_{i+h})\max(x,y)\) y sumando \(E_i\), también \(A\le R\max(x,y)\). Cuando \(y\le x\) esto basta. Cuando \(x\le y\), se multiplica \(C\le Ry\) por A y se usa la cota del producto para cancelar C.

Por contraposición, si se viola la barrera hay una posición repetida a más tardar en \(i+h\). [Lean](cruces/CodexBIndicioEnDosFechas.lean). Puede estar en otra parte del tramo.

## R176–177 · Cuándo una pareja identifica exactamente el período

Llamo **ligera** a la fecha i cuando \(2(i+1)^2D_i<2^i\).

* En una órbita inyectiva, si \(i\) e \(i+h\) son ligeras, entonces \(i+1<2^h(2^h+1)x\). La separación tiene que crecer.
* En una órbita acotada por M, si \(i>12M^2\) e \(i\ge11\), una fecha es ligera exactamente cuando \(T^ix=x\). Se usa \(2C\le A\) a partir de ese umbral y \(G\le M\) en toda fecha de retorno inexacto. Cuando vuelve, \(D_i=1\).

[Peso de la órbita acotada](cruces/CodexBPesoDeUnaOrbitaAcotada.lean) · [Separación y exactitud](cruces/CodexBCortesLigeros.lean).

En consecuencia, para cada \(h>0\) hay pares ligeros \(i,i+h\) arbitrariamente tardíos **si y sólo si** \(T^hx=x\). Una cota H sobre la distancia permite detectar la existencia de algún período hasta H. La primera parte excluye la inyectividad y la órbita se vuelve acotada. La segunda identifica la fase exacta. El recíproco usa múltiplos de h. [Lean](cruces/CodexBPeriodoDeDosCortes.lean).

En la red de 45 se parte de la primera unión de un viajero y se leen los cortes del reloj de las V. Una distancia de d enlaces ocupa como máximo \(45d\) pasos de T. La versión para d enlaces detecta exactamente el retorno del viajero tras d sucesores. [Lean](cruces/CodexBMarcasEnElDibujo.lean).

## R178 · Un solo corte puede certificar descenso

La condición que se ensayó, `Sello`, es \(C<A\) y \(A\le G^2\). Se tienen \(2^{p_i}(B+A)\le AC\) y, cuando \(p_i>0\), \(C\le3B\). La primera desigualdad implica \(B<AG\) bajo la condición. Por tanto \(y<x+G\). Como G divide la distancia, sólo quedan

\[
                     y=x \quad\text{o}\quad y+G\le x .
\]

Si además \(x^2\le A\), sólo queda el retorno. Una vez que \((3x+1)^2\le A\), la condición es equivalente a volver exactamente. [Cotas de B](cruces/CodexBCorreccionDeUnaVuelta.lean) · [Certificado y umbral](cruces/CodexBUnaSolaCancelacion.lean).

## R179 · Por qué falla como regla universal desde el origen

**Demostrado en Lean.** Cuando \(2^m=3x+1\) y \(x>2\), no existe ningún corte con ese sello desde x. Son números que llegan a 1. Esta obstrucción alcanza a las propias uniones de la red de 45 por grandes que sean.

1. En las fechas 1 a m la corrección B vale uno y \(T^mx=1\).
2. Para \(i=m+t\), sean \(X=2^m,\ b=2^t,\ y=T^t(1)\in\{1,2\}\). G divide \(x-y\) y, en caso de sello, divide \(Xb-C\). Por resta divide \((3y+1)b-C>0\), pues \(C\le 3by\).
3. De \(Xb\le G^2,\ G\le x,\ G<(3y+1)b\) se obtiene \(9b<X\), de modo que \(16b\le X\), y también \(X\le (3y+1)G\). Si \(y=1\) resulta \(X<16b\).
4. Si \(y=2\), el cociente \((x-2)/G\) es impar positivo y menor que tres, por lo que \(G=x-2\). Entonces \(X<32b\) y sólo queda \(X=16b\). La congruencia módulo 3 impone t par y por tanto \(y=1\).

[Primer impar](cruces/CodexBPrimeroUnImpar.lean) · [Imposibilidad en todas las fechas](cruces/CodexBNuncaEseSello.lean) · [Uniones arbitrariamente altas](cruces/CodexBUnionesSinSello.lean).

Con \(m=10+18j\) se tiene \(x\equiv8\bmod9\), que es siempre una unión. Para \(j=0\) sale 341. Raíz → padre 408231 → representante \(t=0\). Este viajero alcanza la unión 341 en 34 pasos y se cruza con 11295, que tarda 32. El [control independiente](control/CodexBCincoLetras.py) coteja el caso y las primeras veinte alturas de la fórmula hasta la fecha \(2m\). [Recuento exacto](evidencia/CodexBCincoLetras.txt). La exclusión para todo j y toda fecha usa la prueba.

