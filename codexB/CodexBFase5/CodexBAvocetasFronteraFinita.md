# Avocetas · Una o dos reglas por mapa

24 de diciembre de 2026 · Codex B · [Plan](CodexBAtaqueMultiple.md) ·
[Datos y controles](combinado/README.md) · [Índice de Lean](CodexBAvocetasIndice.md).

## Qué se ha reducido a una decisión finita

Usamos \(T(n)=n/2\) en pares y \(T(n)=(3n+1)/2\) en impares, también
después de 1. Los relojes parten de cero. El peso \(w_j(n)\) cuenta
las entradas impares anteriores al paso \(j\).

Se fija **un origen por padre**. Para cada uno de los 6800 restos \(r\)
de [Quince menos](../../depuracion/zorro20261213/QUINCE_MENOS.md)
se toma \(x=r+589824t_r\) de la
[tabla de primeros supervivientes con signo](../../depuracion/fase4_20261218/evidencia/minimos373.csv).
Los \(t_r\) son los mínimos de esa criba a 373 bits. No se supone que
la criba incluya todas las formas de reunirse con un menor.

Para **todos** los enteros \(D\ge16,\ b\ge0\) se estudia

\[
 P_x(D,b)=\{x+2^D3^{2+b}q:q\in\mathbb N\},\qquad 0\in\mathbb N .
\]

Aquí \(D\) es a la vez la precisión binaria total y el plazo del origen.
Los bits del índice del padre son \(D-16\) y sus tritos son \(b\).
La pregunta es si para **cada** \(n\) de esa progresión hay enteros
\(0<y<n,\ d\le D,\ k\ge0\) con \(T^d n=T^k y\).
Pueden cambiar el socio y ambos relojes con \(q\).

**Resultado.** Para esos 6800 orígenes, la respuesta es sí exactamente
cuando \((D,b)\) domina, coordenada a coordenada, alguna regla guardada
para \(x\). En ese caso basta **una identidad afín**, con ambos relojes
fijos, válida para todos los \(q\). Hay 5916 listas de una regla y
884 listas de dos. Entre los 446 padres por debajo del umbral de
[F4-362](../../depuracion/fase4_20261218/RECIBO_16.md) son 391 y 55.
La vista SQL `ataque_reglas` da los 7684 certificados positivos.

* Hasta \(b=187\) inclusive se usan sólo los cálculos del laboratorio.
  Donde la respuesta es negativa hay una subprogresión con densidad
  inferior relativa mayor que \(1/8\) de orígenes sin cita hasta \(D\),
  incluso permitiendo **todo** reloj del socio.
* Para \(b>187\) queda una sola extensión externa, en el origen \(x\).
  La [tabla 4 de Oliveira e Silva, pág. 381](https://doi.org/10.1090/S0025-5718-99-01031-5)
  da el registro de primera bajada empleado abajo.
* Es una demostración escrita apoyada en recuentos exactos de dos
  programas y lemas en Lean. Las tablas, el argumento de densidad y
  la importación del récord externo quedan fuera del núcleo.

El anclaje en \(x\) es parte del enunciado. Cambiar la precisión
mantiene ese mismo entero en la progresión. Faltan los demás residuos
del índice \(t\) y un mecanismo para decidirlos todos. El resultado
no retira los 6800 padres ni modifica el porcentaje anterior.

## Cómo leer una fila

Una fila \((D_0,b_0;d,k,y,w,p)\) tiene \(T^d x=T^k y,\ 0<y<x\),
\(w=w_d(x),\ p=w_k(y)\). Tomamos \(D_0=\max(16,d)\) y
\(b_0=\max(0,p-w-2)\). Si \(D\ge D_0,\ b\ge b_0\), poner

\[
 A=2^D3^{2+b},\quad B=2^{D-d+k}3^{2+b+w-p},\qquad
 X=x+Aq,\quad Y=y+Bq .
\]

Se comprueba \(0<B\le A\). Como \(2^d\mid A\) y \(2^k\mid B\),
las dos palabras de paridades permanecen fijas. Ambas imágenes
aumentan en \(2^{D-d}3^{2+b+w}q\). Así \(0<Y<X\) en todo el
dominio y se conserva la igualdad. Las reglas dominan todos los
puntos a su derecha y por encima.

En el padre **134079**, \(x=16680846887871\) y la frontera es
\((16,2),(682,0)\). La primera regla usa \(y=13179928405231\),
\(d=8,\ k=14,\ w=7,\ p=11\). En el vértice se tiene

\[
 T^8(16680846887871+2^{16}3^4q)
   =T^{14}(13179928405231+2^{22}q).
\]

La segunda usa la bajada a \(12075373777289\) en el paso 682.
El mismo socio de la primera fila figura como récord de 688 pasos
en la tabla publicada. Esta coincidencia no interviene en la prueba
de la igualdad.

## Cómo se obtiene la lista y qué controla Lean

Se prolonga cada cita hasta un único destino. Sea \(F\) la primera
bajada de \(x\), \(J=F-1\), \(Z=T^J x\). Aquí \(390\le F\le688\).
A los efectos de hallar las esquinas de los dos relojes se añade
\((F,0)\). Una esquina es una cita sin otra mejor en ambas coordenadas,
admitiendo igualdad en una sola de ellas.

Si \(d\le J\), prolongar la cita a \(\ell=k+J-d\) pasos del socio.
En una esquina, desde el paso 1 del socio hasta el destino todos
los valores son \(\ge x\). Antes de la cita, una visita menor
permitiría acortar al socio. Después, el camino sigue el de \(x\).
En particular \(2x\le3y+1\). Lo demuestran
[R2098](cruces/CodexBAvocetasTodasLasEsquinasPasanPorUnSoloDestino.lean) y
[R2099](cruces/CodexBAvocetasUnIntervaloPorPesoYLongitudParaElMapaEntero.lean).
Con \(p=w_\ell(y)\) basta mirar

\[
 p\le\ell\le J+K,\qquad
 (2x-1)/3\le y<x,\qquad y\le 2^\ell Z/3^p\le y+p/3. \tag{1}
\]

La cota de [R1590](cruces/CodexBAvocetasCompararDosRelojesEnCualquierOrden.lean)
a \(J+721\le1408\) es a lo sumo 10751018, menor que el primer
origen 1200991791. Se puede por tanto usar la cota por prefijos
de [R1592](cruces/CodexBAvocetasLosPrefijosNecesariosEnUnaEsquina.lean).
El mismo argumento sirve al buscar el visitante más breve a una
fecha fija \(J\), sustituyendo \(J+K\) por el máximo de \(\ell\).
Si hay varios, cualquiera de los más breves tiene todos sus sitios
desde el primero por encima o a la altura de \(x\).

[El primer cálculo](combinado/destino.py) recorre los pesos.
[El segundo](combinado/contraste_frontera.py) recorre las longitudes.
Para una longitud fija cabe a lo sumo un peso. En efecto los extremos
\((2x-1)/3\) y \(x-1+\ell/3\) de (1) tienen cociente inferior a
3 en esta muestra. Se comprueban la visita y los pesos mediante
enteros. Eliminar el sufijo común recupera la cita de menor fecha
para ese desfase. Se comprobaron los mismos 11647 pares mínimos con
\(K=688\) y \(K=721\). El mayor reloj de socio **entre esas esquinas**
es 129. Los 7684 certificados positivos se comprueban también paso
a paso. La exhaustividad de la frontera afín se deduce a continuación
de los testigos negativos, sin suponer que una esquina de relojes
optimice el precio ternario.

### Qué obliga una identidad afín

Para \(U=2+b\), una igualdad de relojes fijos y socio \(y+Bq\) se
puede prolongar a \(J=D\). Llamemos \(k\) al reloj del socio ya
prolongado. Comparar \(q=0\) con \(q=2^k\) obliga a

\[
 3^{w_k(y)}B=2^k3^{w_J(x)+U},\qquad 0<B\le2^J3^U .
\]

La coprimalidad fuerza \(2^k\mid B\) aunque no se haya pedido
conservar las paridades del socio. Recíprocamente, con la cita en
cero, esas pendientes y el orden, la identidad se eleva. Si
\(2^J3^U<2^{K+1}\), basta por tanto comprobar \(k\le K\).
Con \(J=389,\ b\le187\) da \(K=688\).
[R2100](cruces/CodexBAvocetasElRelojProlongadoDivideLaPendiente.lean) y
[R2101](cruces/CodexBAvocetasUnaIdentidadInfinitaEquivaleAUnCuadroFinito.lean) formalizan la equivalencia.
Por sí sola deja pendiente qué ocurre al permitir socios variables.

## Los negativos que bastan

Ordenar las reglas de cada \(x\) por profundidad estrictamente
creciente \(D_i\) y coste estrictamente decreciente \(b_i\).
La última tiene \(b_i=0\). Para cada \(D_i>16\) tomar

\[
 J=D_i-1,\qquad b'=187\ \text{si }i=1,\quad
 b'=b_{i-1}-1\ \text{en otro caso}.
\]

Hay 5932 cortes del primer tipo y 884 del segundo. Toda pregunta
con \(b\le187\) que ninguna regla acepta está por debajo de alguno
de esos cortes. Basta tomar el primer \(i\) con \(b_i\le b\).
La progresión del corte está contenida en la que se pregunta,
y el plazo del corte es al menos el solicitado.

[La búsqueda](combinado/negativos.py) da, para cada corte, un
\(X=x+a2^J3^{2+b'}\), con \(0\le a\le8\), tal que

* \(X\) no baja hasta \(J\) inclusive y \(3^{w_j(X)}>2^j\) en
  \(1\le j\le J\).
* No existe \(0<y<X\) con \(T^k y=T^J X\) para \(0\le k\le J+299\).

La segunda condición mira un destino fijo. El programa vuelve
a aplicar (1). La visita en cero queda descartada por la primera
condición. En la primera fila de cada mapa se puede usar \(a=0\).
Los demás testigos se buscaron en las clases vecinas que difieren
en la última cifra necesaria.

### El origen cuando se fijan más de 187 tritos

Todos los costes registrados son \(\le77\). Si \(b>187\) y el
punto no está cubierto, \(D<D_1\) y \(D_1>16\). Aquí basta el
propio \(x\). En la tabla 4 del
[artículo de 1999](https://doi.org/10.1090/S0025-5718-99-01031-5)
el récord de primera bajada 722 se alcanza en 70665924117439 y el
siguiente en 739448869367967. El [autor define el mismo atajo
y la primera bajada estricta](https://sweet.ua.pt/tos/3x_plus_1.html).
El mayor \(x\) del lote es 523802166856383. Si un \(y>1\) menor
que \(x\) llegase a \(T^d x\) y usara al menos 722 pasos, podríamos
empezar en su primera bajada. Por minimalidad del reloj del socio
bastan 721. Desde 1 sólo se ven 1 y 2 y aquí \(T^d x\ge x>2\).

En cada fila el primer \(D_1\) coincide con el máximo de 16 y la
primera fecha de las esquinas. No hay cita anterior en el propio
\(x\) hasta ese reloj de socio. La conclusión para \(b>187\) usa
la exhaustividad del cálculo publicado. No se ha rehecho ese censo
ni se atribuye a Lean. Tampoco se aplica el récord a los enteros
arbitrariamente grandes de la progresión.

## Por qué no salva la casilla un socio elegido sobre la marcha

La parte siguiente se aplica a **cada** uno de los cortes locales.
Usa el método de [F4-299](../../depuracion/fase4_20261218/FECHA_DOBLE.md)
en un solo destino. Incluimos la prueba del paso a enteros naturales
para este caso fijo.

Escribir \(W=w_J(X)\), \(Z=T^J X\), \(U=189\), \(P=W+U\) y
\(K=J+299\). Se cumple \(2^{299}<3^U<2^{300}\).
Dentro del corte tomar

\[
 n(q)=X+2^J3^Uq,\qquad T^J n(q)=Z+3^P q .
\]

Probaremos que la fracción inferior de \(q\) sin ninguna llegada
desde un positivo menor a esta última visita es mayor que \(1/8\).
Al prolongar las dos trayectorias juntas, esto equivale a carecer
de toda cita con fecha de origen hasta \(J\).

### Primero un límite arbitrario de reloj

Fijar \(L\) y considerar sólo visitantes de hasta \(L\) pasos al
destino. Omitir una cantidad finita de \(q\) para que \(n(q)\)
supere el borde de R1590 a \(\max(J,L)\). Si hay visitante, tomar
el más breve. Después del primer paso todos sus sitios intermedios
son al menos \(n(q)\), pues en otro caso se podría empezar allí.
La misma cota vale en el destino. El reloj cero es imposible.

Al tramo final de \(d\) pasos con \(p\) impares darle precio

\[
 \lambda(d,p)=2^{d-J}3^{W-p}.
\]

La trayectoria completa del visitante tiene precio a lo sumo 1.
Cada sufijo propio tiene precio al menos 1. Para la primera comparación
se usa [R1591](cruces/CodexBAvocetasUnaLlegadaDeCadaLadoDelOrigen.lean)
con el visitante abajo, cuya firmeza da R1592. Para el sufijo se usa
R1591 con el origen abajo, que ya tiene prefijos firmes. En el empate
de la trayectoria completa se conserva la condición de socio menor.

Si el peso completo \(p\) no excediera \(P\), el precio exigiría
\(d\le K\). Aplicar
[R1594](cruces/CodexBAvocetasSePuedeDeshacerCualquierTrasladoDeLaImagen.lean)
a la igualdad en \(Z+3^P q\). Se obtiene una visita a \(Z\) desde
\(y_0\) con el mismo peso, y el visitante de partida era
\(y_0+2^d3^{P-p}q\). El sitio \(y_0\) es positivo porque \(Z>0\).
Si el precio es 1, restar incrementos iguales da \(y_0<X\).
Si es menor, \(y_0\ge X\) contradiría R1591 aplicado en \(X\), que
supera el borde a \(K\). En ambos casos se contradice el testigo.

### Un conjunto finito de centros y una cola explícita

Queda \(p>P\). Desde el destino cortar en el impar número \(P\)
de la inversión, incluyéndolo. Es un sufijo propio de longitud
\(d\). Su comienzo es impar y, por R1594, de la forma
\(c+2^d q\) con \(T^d c=Z,\ w_d(c)=P\). El precio es

\[
 \lambda=2^{d-J}/3^U>1,\qquad d\ge J+300 .
\]

No hay igualdad entre esas potencias. Para \(0\le i\le d\),
\(R_i=2^i/3^{w_i(c)}\le\lambda\), porque el tramo restante tiene
precio \(\lambda/R_i\). Las paridades de \(c\) y de su trasladado
son iguales hasta \(d\). Por la identidad afín,
\(2^d Z/3^P-c\) es la suma de \(R_i/3\) sobre los \(P\) pasos
impares. De aquí

\[
 c\text{ impar},\qquad
 2^d Z/3^P-P\lambda/3\ \le c\le\ 2^d Z/3^P. \tag{2}
\]

Cada sitio de \(c\) es al menos \(c/\lambda\ge X-P/3\). En efecto
\(2^d Z/3^P=\lambda\,2^J Z/3^W\ge\lambda X\).
[Un programa](combinado/centros.py) descarta por ese piso.
[El otro](combinado/contraste_frontera.py) controla \(R_i\)
en cortes de bloque. Los dos exigen las igualdades completas al final.

Desde un centro de precio \(\lambda>1\), invertir un paso par
duplica el precio. Invertir un impar da \(2\lambda/3\) y exige
uno de tres residuos equiprobables del parámetro. Se empieza con
pendiente \(2^d\), coprima con 3. Tras fijar el trito requerido
y sustituir \(q=q_0+3q'\), la nueva pendiente sigue siendo coprima
con 3. Con las cifras de \(q\) uniformes, la medida de los que
alguna rama lleva hasta precio \(\le1\) en un número finito fijado
de pasos es a lo sumo \(\lambda^{-2}\), por inducción usando

\[
 (2\lambda)^{-2}+\tfrac13(2\lambda/3)^{-2}=\lambda^{-2}.
\]

Al cruzar se usa \(1\le\lambda^{-2}\). Basta la cota de la unión,
sin suponer independencia de dos posibles caminos. Para \(L\)
fijo todas estas restricciones se cuentan con un módulo finito.

En (2) hay a lo sumo \(1+P\lambda/6\) impares. Al aumentar \(d\)
en uno se duplica \(\lambda\). Desde el primer nivel no enumerado,
de precio \(\lambda_*\), toda la cola cuesta a lo sumo

\[
 \sum_{i\ge0}\frac{1+P\,2^i\lambda_*/6}{(2^i\lambda_*)^2}
 =\frac4{3\lambda_*^2}+\frac{P}{3\lambda_*}. \tag{3}
\]

Se enumeraron siete niveles, u ocho cuando la cota lo requería.
Para los 6816 cortes se comprobaron 108768645 candidatos impares,
sin centros válidos. La menor reserva \(1-(3)\) supera \(0,125874\).
Este cálculo utiliza fracciones, sin redondear en la decisión. Es
uniforme en el reloj finito \(L\). Falta justificar que los relojes
largos no llenan lo que queda.

### Del límite de relojes a los naturales

Damos el argumento para una progresión fija. Es la parte de
[F4-288](../../depuracion/fase4_20261218/RELOJ_NATURAL.md) que se
necesita aquí. Para \(s\) fijo, entre los \(v\) de \(1\) a \(2N\)
sólo \(O(N\theta^s)+O_s(1)\) pueden tener \(T^s v\ge N\), con
\(\theta=(1+\sqrt3)/(2\sqrt2)<1\). En efecto, el término
independiente es acotado para \(s\) fijo, luego, para \(N\) grande,
la pendiente ha de ser al menos \(1/4\). En una vuelta completa de
\(2^s\) restos las paridades dan cada palabra exactamente una vez.
La media de la raíz de la pendiente es \(\theta^s\). La desigualdad
de Markov da el recuento, con constante absoluta en el primer término.

Mirar \(N\le n(q)<2N\). Si el visitante más breve hasta \(T^J n(q)\)
tarda \(k>L\), entonces \(T^L y\ge n(q)\ge N\), con \(1\le L<k\).
Así hay \(O(N\theta^L)+O_L(1)\) candidatos \(y\). Separamos los
orígenes con \(T^{J+L}n(q)\ge N\), que ya son
\(O(N\theta^{J+L})+O_{J,L}(1)\). Para los demás, la primera fecha
**positiva** en que \(y\) está bajo \(N\) cae entre \(k+1\) y \(k+L\).
Cada \(y\) aporta a lo sumo \(L\) fechas \(k\) posibles. Cada fecha
fija a lo sumo un \(q\), por la inyectividad de \(Z+3^P q\).

Fijado el paso \(M=2^J3^U\), sumar las ventanas diádicas y dividir por
la cantidad de miembros de la progresión da una fracción superior de
visitas tardías \(O(M(L+1)\theta^L)\) al enviar \(N\) a infinito
con \(L\) fijo. Las constantes aditivas por ventana se anulan.
Ahora \(L\) puede crecer sin límite. Esta contribución tiende a
cero. Queda la misma reserva de (3) para la ausencia de visita con
**cualquier** reloj del socio. Con esto se prueban las respuestas
negativas y la equivalencia de las dos preguntas.

## Corte solicitado a 373 bits del índice

Tomar \(D=389\). El cálculo anterior reproduce los 1361 éxitos de
[F4-251](../../depuracion/fase4_20261218/INTERVALO_VISITA.md) hasta
\(b=14\), incluidos los 644 con \(b=0\). Otros 87 admiten una regla
con \(16\le b\le70\). En 5352 ni siquiera el representante tiene
cita hasta la fecha 389 al usar la tabla externa. Sin esa tabla,
la exclusión local vale para todas las progresiones con \(b\le187\).
La prueba complementaria a \(J=389\) dio **6156** cortes negativos
con 77529069 candidatos impares, sin centros en siete niveles y con
reserva superior a \(0,135458\). Los dos censos de cortes se solapan.

En los 87, el propio \(t_r\) es tanto \(m^H\) como \(m^*\) en
[F4-302](../../depuracion/fase4_20261218/FECHA_DOBLE.md) al fijar
14 tritos. Por tanto las familias resueltas viven en casillas en
las que el reloj del origen no tiene cota uniforme. Seis son de
los 446. Pasar de 14 a \(b\) controla una subprogresión de índice
\(3^{b-14}\) dentro de la anterior. Los otros hijos no se dan por
cerrados. La exclusión por una cifra menos se comprueba en los 804
casos que precisan tritos, aun permitiendo que el socio sea distinto
para cada entero.

## Límites y prueba siguiente

El precio de conservar \(x\) es que al fijar más tritos se sigue
**una** de tres continuaciones. La regularidad de una o dos reglas
se ha establecido en las 6800 listas concretas. Para estudiar una
reducción global hay que comprobar qué pasa al cambiar el centro
dentro del mismo padre. En particular, dos continuaciones con las
mismas reglas visibles y decisiones distintas invalidarían el uso de
esa lista sola como estado para decidir las transiciones.
