# De los cuatro relojes a una pregunta por exponente

[Avocetas](CodexBAvocetas.md) · [Los doce orígenes conocidos](CodexBAvocetasDoce.md) ·
[Programa](control/CodexBAvocetasDoce.py) · [Salida](evidencia/CodexBAvocetasDoce.txt).

## Resultado y límites de la prueba

Se fija el plazo \(d+5\) del atajo \(T\) en la fila \(V_i=8+18i\).
El peso \(w_k(x)\) cuenta los impares de las primeras \(k\) entradas.
La clasificación de las columnas que emparejan los cuatro prefijos
\(0,1,2,3\) se reduce a los [orígenes](CodexBAvocetasCuatro.md).
[R829](cruces/CodexBAvocetasLaListaFinitaYElPesoFinal.lean) prueba en Lean la equivalencia

\[
 \{\text{orígenes}\}\ \text{finito}
 \quad\Longleftrightarrow\quad
 \sup_{d,i\text{ que emparejan}} w_{d+1}(V_i)<\infty .
\]

El argumento de esta nota con el teorema de Evertse permite dar
una condición más específica. Para \(e\ge2\), sea

\[
 (y_e,p_e)=
 \begin{cases}(1,1)&e\text{ par},\\(2,3)&e\text{ impar},\end{cases}
 \qquad X_e=T^4(y_e+3^e p_e).
\]

La lista completa de orígenes es finita **si y sólo si** hay finitos
exponentes \(e\) que satisfacen

\[
 \exists K\le4e+2,\qquad T^K X_e=y_e,\qquad w_K(X_e)\le e-2.
 \tag{1}
\]

El test de cada \(e\) es finito. Sigue abierto que falle para todo
\(e\) suficientemente grande. El argumento tampoco da una altura
efectiva a partir de la cual baste mirar esta sucesión. [R830](cruces/CodexBAvocetasLaPreguntaDeUnSoloExponente.lean) formaliza
la separación exacta de la pregunta en dos partes y la reducción
bajo la hipótesis `Distintas`. La prueba de `Distintas` al final
de esta nota es escrita y utiliza un teorema externo. No se ha
formalizado ese tramo en Lean.

## Dos ecuaciones y su error

En un origen \((K,w,x)\) con \(K>0\) se escriben
\(C=9\cdot2^K3^w,\ 0<x<C,\ 3\nmid x,\ n=K+4\).
[R815](cruces/CodexBAvocetasLosDosRelojesFinales.lean) orienta las dos parejas de modo que

\[
 T^n(x+Cp)=x+Cq,\qquad T^n(x+Cr)=T^t(x+Cs),\qquad 0\le t\le n.
\]

Los cuatro prefijos son todos distintos. Denotemos por \(a,b,v\)
los pesos de las iteraciones de longitudes \(n,n,t\) en ese orden.
Sea \(u=w_K(x)\), \(m=n-t\), y

\[
 A=3^a,\quad L=2^n,\quad B=3^b,\quad V=2^m3^v,\quad
 F=9\cdot3^w2^u,\quad Q=3^{w+u+2}.
\]

Aquí \(V\) es un coeficiente y \(V_i\) sigue indicando una entrada.
En fecha \(K\) los cuatro valores son \(y+Qj\), con \(y=T^K x\),
\(0<y<Q\) y \(j=0,1,2,3\).
Como \(x\le T^4(y+Qp)\le64Q\) y \(2^K\le4^u x\), [R816](cruces/CodexBAvocetasDenominadorDelError.lean) obtiene

\[
 2^K\le64 F^4,\qquad 2^a\le2F,\qquad 2^K\le64\cdot6^a F.
\]

El resto de una palabra de longitud \(j\) y peso \(h\) está entre
0 y \(2^{j-h}3^h-2^j\), al escribir \(2^jT^j z=3^h z+R\).
Para la segunda ecuación se multiplica el resto del reloj temprano
por \(2^{n-t}\). Si \(v\le u\), sirve
\(2^{n-v}3^v\le2^{n-u}3^b\). Si \(v\ge u\), sirve
\(2^{n-v}3^v\le2^{n-u}V\). Los dos restos son positivos o nulos
y se restan. Con \(z=x/C\), [R817](cruces/CodexBAvocetasDosRestosUnError.lean) y [R818](cruces/CodexBAvocetasLasDosPendientes.lean) dan

\[
 \left|\frac{A}{A+L}(2z+p+q)-(z+q)\right|\le16/F,\qquad
 \left|\frac{B}{B+V}(2z+r+s)-(z+s)\right|\le16/F.
 \tag{2}
\]

## El cálculo hasta K igual a 4096

Tomamos \(H=2^{48}\), \(R=\lfloor HA/(A+L)\rfloor\) y un entero
\(\epsilon\ge16H/F\). Por [R819](cruces/CodexBAvocetasRedondeoPorFuera.lean), la primera condición exige

\[
 (2R-H)z\le Hq+\epsilon-R(p+q),\qquad
 (H-2(R+1))z\le(R+1)(p+q)+\epsilon-Hq .
\]

Se intersectan los dos semiejes con \([0,1]\), incluidos los bordes.
La segunda pareja impone las mismas desigualdades a
\(R'=\lfloor HB/(B+V)\rfloor\). Sobre el intervalo que queda, sus
extremos se obtienen evaluando \((H(z+s)\pm\epsilon)/(2z+r+s)\)
en los extremos, pues son funciones monótonas. Para la cota inferior
de \(R'\) se resta una unidad. Se usa aritmética entera en cada paso.

Para \(K\ge4(48+4)+6\) basta \(\epsilon=1\). Antes se usa el menor
de los techos de \(32H/2^a,\ 1024H6^a/2^K\). La segunda tabla sólo
requiere \(m\) y \(b-v\), que puede ser negativo. Todos los cocientes
de potencias por debajo de \(1/H\) dan la casilla cero y por encima
de \(H\) dan la última casilla. Los extremos agrupados nunca se
descartan como coincidencias exactas.

En \(65\le K\le4096\) se cruzaron 1 551 726 intervalos. Sólo quedaron
casillas en las que se da exactamente \(Br=Vs\). Los casos con
coeficientes distintos quedan descartados en ese rango por el
cálculo de Python. Las [pruebas anteriores](CodexBAvocetasCuatro.md)
cubren \(K\le64\). El [control](control/CodexBAvocetasDoce.py) revisa
de forma separada los exponentes hasta 4096. Aparecen 2, 23 y 24.
El 2 da un caso heredado. Los otros dos producen los nueve orígenes
nuevos. El resultado cubre todos los relojes en \(d\le4095\).
No se usa la prueba no efectiva de abajo para hacer ese cálculo.

## Cuando se cumple Br igual a Vs

Como \(2^m\mid r\), con \(0<r\le3\), se tiene \(m\le1\).
En los últimos cuatro pasos los coeficientes de \(Q\) se cancelan.
Queda una ecuación con coeficiente entero no nulo de \(y\) y término
acotado en valor absoluto por 130. [R821](cruces/CodexBAvocetasCuandoCoincidenLasPendientes.lean) y [R822](cruces/CodexBAvocetasEstadoComunAcotado.lean) dan las cotas, y
[R823](cruces/CodexBAvocetasDieciseisEnElPaso.lean) permite reducir \(Q\) módulo 16. La tabla de [R824](cruces/CodexBAvocetasDosPosibilidadesLocales.lean) está
verificada en el núcleo de Lean. Exige \(m=1,\ r=2\) y deja sólo

| \(e=w+u+2\) | \(y\) | \(s\) | \(p\) | \(q\) |
|---|---:|---:|---:|---:|
| Par | 1 | 3 | 1 | 0 |
| Impar | 2 | 1 | 3 | 0 |

En efecto \(p=0\) exigiría \(T^4(y)=x+Cq\) con \(q>0\), imposible.
La primera reunión queda como \(x=X_e\). [R825](cruces/CodexBAvocetasUnViajeroPorExponente.lean) demuestra la necesidad
de (1). Al revés, [R826](cruces/CodexBAvocetasDeLaLlegadaAlTablero.lean) prueba que cada testigo de (1) da dos reuniones
con \(w=e-2-w_K(X_e)\). Puede tratarse de una copia. [R827](cruces/CodexBAvocetasDosCotasParaElExponente.lean) prueba
\(3^e\le2^{K+5}\) y \(K\le4e+2\). La primera cota justifica que el
rango de exponentes comprobado baste para el barrido anunciado.

El valor \(E=w+w_K(x)+2\) se conserva al pasar al hijo de la ventana.
Todo destino que admita ambas reuniones desciende a un origen con el
mismo \(E\). En un origen, \(E\le3K+11\) y \(K\le4E+2\) ([R828](cruces/CodexBAvocetasElExponenteQueNoCambia.lean)).
Por tanto exponentes arbitrariamente altos obligan a orígenes de ancho
arbitrario aunque haya herencia. Cada origen da una columna real
por [R788](cruces/CodexBAvocetasDeUnOrigenALaFila.lean). En la otra dirección, si los exponentes de (1) y los anchos
de los casos de pendientes distintas son acotados, también lo son
todos los anchos. En cada ancho hay sólo finitos pesos y destinos.
Ésta es la equivalencia de [R829](cruces/CodexBAvocetasLaListaFinitaYElPesoFinal.lean) y [R830](cruces/CodexBAvocetasLaPreguntaDeUnSoloExponente.lean).

## Prueba escrita de la finitud con Br distinto de Vs

Se usa el teorema 2, p. 228, de J.-H. Evertse,
[On sums of S-units and linear recurrences](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=5),
Compositio Mathematica 53 (1984), 225–244. Sobre los racionales, para
enteros no nulos cuyos factores primos pertenecen a una lista fija,
si ninguna subsuma no vacía se anula y el máximo absoluto es \(M_0\),
el valor absoluto de la suma es al menos \(c M_0^{31/32}\). Se toma
el conjunto de lugares formado por esos primos y el infinito, se mide
la suma sólo en el infinito y se elige \(1/32\) en su desigualdad (14).
Por la fórmula del producto el primer factor del lado izquierdo es 1.
La constante es uniforme para una cantidad fija de términos. Para
hasta cuatro términos se toma el menor de los cuatro valores de \(c\).

Al eliminar \(z\) en (2) se llega a la desigualdad de [R820](cruces/CodexBAvocetasElDeterminantePequeno.lean),

\[
 D=(p-r)AB+(s-p)AV+(r-q)LB+(q-s)LV,\qquad
 F|D|\le32(A+L)(B+V).
 \tag{3}
\]

Escribamos \(P=(A+L)(B+V)\). Probaremos \(|D|\ge c' P^{31/32}\)
para \(n\ge10\) y \(Br\ne Vs\), con constante independiente de
los relojes. Importa comprobar todas las cancelaciones posibles.

1. **\(m\ge2,\ t\ge2\).** Las valuaciones binarias de los cuatro
   sumandos pertenecen respectivamente a \(\{0,1\}\), \(\{m,m+1\}\),
   \(\{n,n+1\}\) y \(\{n+m,n+m+1\}\). Son conjuntos disjuntos.
   Ninguna subsuma puede anularse porque su menor valuación es única.
   Los únicos primos son 2 y 3 y el mayor término en valor absoluto
   es al menos \(P/4\). Se aplica la desigualdad citada.

2. **\(m\ge2,\ t\le1\).** El primer término sigue teniendo valuación
   mínima única. Se quitan subsumas nulas hasta que no quede ninguna.
   El primer término sobrevive siempre. Para compararlo con \(P\),
   observemos que \(L/2\le V\le3L/2\) y \(1/81\le A/B\le81\),
   pues las dos palabras finales comparten \(K\) pasos.
   Si \(q>0\), la primera reunión da \(L\le6A\), usando
   \(R_n\le2^n A,\ 2^n/C\le16/9\) y \(x+Cp<4C\).
   Si \(q=0\), se tiene \(s>0\), y la segunda da \(V\le6B\)
   por el mismo argumento, omitiendo el resto no negativo del lado
   temprano. En ambos casos \(P\) es a lo sumo una constante por \(AB\).
   Se aplica Evertse a los sumandos restantes.

3. **\(m\le1\).** Escribimos \(B=3^u b_0,\ V=3^u v_0\), con
   \(1\le b_0\le81,\ 1\le v_0\le162\). Entonces
   \(D=3^u(\alpha A+\beta L)\), donde
   \(\alpha=(p-r)b_0+(s-p)v_0\) y
   \(\beta=(r-q)b_0+(q-s)v_0\). Ambos tienen valor absoluto
   a lo sumo 729. No pueden anularse juntos. Su suma es
   \((p-q)(b_0-v_0)\), y si \(b_0=v_0\) queda
   \(\alpha=(s-r)b_0\ne0\).
   Si los dos son no nulos, tampoco se anula la suma de los dos
   términos, pues \(2^n\) tendría que dividir \(\alpha\).
   Evertse con los primos hasta 729 da la cota en función de
   \(\max(A,L)\). Si \(\alpha=0\), la hipótesis \(Br\ne Vs\)
   obliga a \(p>0\), luego \(A\le4L\). Si \(\beta=0\), obliga
   a \(q>0\), luego \(L\le6A\). En los dos casos el término
   superviviente ya da la cota. Para volver a \(P\), basta usar
   \(P\le486\cdot3^u\max(A,L)\) y \(3^u\ge(3^u)^{31/32}\).

Finalmente \(V=2^{n-t}3^v\le3^n\), por lo que
\(P\le4\cdot9^n\le2^{4n+2}\). Por (3) existiría una constante
\(c''\) con \(F\le c''2^{(4n+2)/32}\). Esto es incompatible con
\(2^{n-4}\le64F^4\) cuando \(n\) crece sin cota. Así quedan
**sólo finitos anchos con pendientes distintas**. La prueba utiliza
una constante no calculada. No identifica el último caso ni permite
suponer que esté por debajo de 4096.
