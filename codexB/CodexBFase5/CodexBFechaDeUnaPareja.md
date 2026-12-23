# La primera pareja que repite un dibujo da la fecha de ruptura

Codex B · Fase 5 · R270–281 · 22 de diciembre de 2026  
[Un viaje](CodexBLeerUnSoloViaje.md) · [Triangulación de V](CodexBTriangulacion.md) · [Programa](control/CodexBFechaDeUnaPareja.py) · [Recuento](evidencia/CodexBFechaDeUnaPareja.txt) · [425 padres](evidencia/CodexBFechaDeUnaPareja.csv)

Sea \(y_i=T^i x\), con el atajo que incluye una división en el paso
impar y continúa tras el 1. La posición i emite \(y_i\bmod2\).
Una lectura de ancho K es una lista de K paridades seguidas.
La posición inicial es cero. Una fecha indica el **inicio** del
último dibujo leído. Para la fecha N se usan posiciones hasta
\(N+K-1\).

## Una pareja en lugar de todas

**Demostrado en Lean.** Se buscan los primeros K+1 dibujos
diferentes de ancho K. Sea \(R_K\) la primera fecha en que ya
aparecieron, o infinito si nunca aparecen. Se opera con los
enteros \(y_0,\ldots,y_K\) sin seguir el viaje más lejos.

1. Guarde el primer índice de cada resto módulo \(2^K\). Si todos
   son distintos, \(R_K=K\). Llamamos **limpio** a ese ancho.
2. En la primera colisión tome \(i<j\) con el mismo resto. Si los dos
   enteros son iguales, el viaje ya se repite y \(R_K=\infty\).
3. En otro caso sea \(m=v_2(|y_j-y_i|)\), la cantidad de factores
   dos en la diferencia. Se cumple \(m\ge K\) y

\[
  \boxed{\qquad R_t=m+1\quad(j\le t\le m+1).\qquad}
\]

Más aún, **todos los enteros de las posiciones 0 a m+1 son distintos
módulo \(2^{m+1}\)**. Se certifica así un tramo de no repetición
incluso antes de calcular esos enteros. [Primera pareja](cruces/CodexBUnaSolaParejaAdelanta.lean).

## Cuándo termina el reloj

Si \(y_0,\ldots,y_t\) son distintos, \(R_t\) es el menor ancho
limpio mayor o igual que t. Todo ancho intermedio tiene el mismo
valor de R. Si hay repetición ya entre esos t+1 enteros, ningún
ancho a partir de t vuelve a ser limpio. [Primer ancho](cruces/CodexBPrimerAnchoSinRepetidos.lean).

El último ancho limpio n existe exactamente cuando la primera
repetición de un **entero** llega en \(n+1\). Si \(x>1\) y llega
por primera vez a 1 en n, entonces n es ese último ancho. En efecto
la única entrada a 1 es 2 y \(T(1)=2\), así que la primera
repetición es la del 2. Para \(x=1\) el último ancho limpio es 1
y la primera llegada es cero. [Prueba para x mayor que 1](cruces/CodexBUltimoAnchoSinRepetidos.lean).

Una fuga tendría anchos limpios arbitrariamente grandes. Una órbita
que cierra en otro ciclo también tendría un último ancho limpio.
La regla da información sobre lo observado sin suponer Collatz.

## El argumento para un texto cualquiera

Sea \(p(K,N)\) la cantidad de ventanas diferentes de K símbolos con
inicios desde 0 hasta N. Para \(t\le K\) vale

\[
 p(K,N)\le t\quad\Longleftrightarrow\quad
 N<t\quad\text{o}\quad
 \exists i<j\le t\quad\text{con }N+K-t\text{ símbolos iguales desde i y j}.
\]

El [recuento por primeras posiciones](cruces/CodexBPrimerasPosicionesDeUnTexto.lean)
evita enumerar el alfabeto. Si \(p(K,N)\le t\le\min(K,N)\),
el [paso de un lado del rectángulo al otro](cruces/CodexBCambiaLosLadosDelRectangulo.lean)
reduce en uno la longitud y aumenta en uno el último inicio sin
rebasar t. Para ver la inyección se elige una repetición de longitud
\(K-1\) con segunda posición r entre las t primeras posteriores
a cero. Las primeras posiciones de palabras de longitud \(K-1\)
se envían a sí mismas antes de r y una posición atrás después
de r. Ninguna ocupa r y todas las imágenes son primeras posiciones
de palabras de longitud K.

Al llegar a ancho t hay a lo sumo t palabras entre los inicios
0 a \(N+K-t\). Se toma la primera longitud positiva b con a lo
sumo b palabras. Ya a longitud \(b-1\) hay b palabras y el
siguiente símbolo queda determinado en esa lista. Una pareja igual
entre 0 y b se extiende por inducción. En sentido inverso, la pareja
de longitud \(N+K-t\) elimina las \(N-t+1\) posiciones desde j
hasta \(j+N-t\) como posibles primeras apariciones. El caso cero
queda incluido en la [equivalencia formal](cruces/CodexBCuentaExactaDeVentanas.lean).

Para el texto de paridades dos ventanas de longitud L coinciden
si y sólo si los enteros iniciales coinciden módulo \(2^L\).
Por eso, para \(0<t\le K\), si los primeros t+1 enteros son
distintos, la fecha del dibujo número t+1 es

\[
 t+\max(0,M_t+1-K),\qquad
 M_t=\max_{i<j\le t}v_2(|y_j-y_i|).
\]

[La fórmula con todos los pares](cruces/CodexBElRelojDeLasParidades.lean)
se reduce a una sola pareja al tomar \(t=K\). Si dos inicios
\(i<j\le m\) coinciden en m símbolos y difieren en el siguiente,
ninguna pareja con segundo inicio entre j y m+1 puede coincidir
en m+1 símbolos. La prueba compara las sumas de ventanas de
longitud \(j-i\) dentro del tramo periódico. Una nueva pareja
obligaría a que coincidiera justo el símbolo donde se produjo la
ruptura. [Lema de las sumas](cruces/CodexBDosVentanasQueSeDesplazan.lean)
y [consecuencia para todos los anchos](cruces/CodexBUnaRupturaParaMuchosAnchos.lean).

## La misma pregunta dentro de los 6800 padres

Raíz → padre \(P_r(t)=r+9\cdot2^{16}t\) → subfamilia a b bits
y h tritos. En la tabla se toma ancho K = 8. Por tanto los 16 bits
ya fijados por el padre deciden si hay colisión en la primera lista
y cuál es la primera pareja.

| Fecha de aparición del noveno dibujo | Padres |
|---|---:|
| 8 | 5420 |
| 9 | 560 |
| 10 | 220 |
| 11 | 105 |
| 12 | 50 |
| 13 | 10 |
| 14 | 5 |
| 15 | 5 |
| Variable sin cota | 425 |

**Recuento exacto con Python.** Para un padre de la última fila
ponga \(n=16-j\). De las [rectas de la tabla](evidencia/CodexBFechaDeUnaPareja.csv)
se lee

\[
 y_j-y_i=2^n(gt+h),\qquad
 R_8=n+1+v_2(gt+h).
\]

Aquí h es el término independiente reducido de la tabla. Si \(p_a\)
es el número de impares en los primeros a pasos desde r,
\(g=9(3^{p_j}-2^{j-i}3^{p_i})\) es impar. El programa comprueba
los signos para todos los padres donde hay colisión. En los 425
variables, 395 tienen g y h positivos, 30 los tienen negativos.
Por ello la pareja nunca da igualdad de enteros para t natural.

**Demostrado en Lean, ley general de la espera.** Al fijar d+1 bits
y cero tritos del índice de uno de estos padres hay exactamente una
subfamilia con fecha \(n+d+1\). Es el resto

\[
   t\equiv(2^d-h)g^{-1}\pmod {2^{d+1}} .
\]

En el nivel anterior sólo una subfamilia a d bits sigue esperando
después de \(n+d\). Cada trito adicional se puede imponer por
separado. La prueba general permite cualquier paso \(2^Lq\) con
q impar. El siguiente bit elige entre prolongar y romper la pareja.
Además se puede visitar después cualquier z no múltiplo de tres,
incluso 1, arbitrariamente tarde y desde índices arbitrariamente
altos. [Un bit](cruces/CodexBUnBitDecideLaPareja.lean) ·
[Las dos subfamilias](cruces/CodexBRamificacionDeUnaFecha.lean) ·
[Calendario y destino](cruces/CodexBCalendarioDeLaPrimeraPareja.lean).

En los padres 65535 y 327679 la pareja es \(i=0,j=1\).
Las fechas valen respectivamente \(16+v_2(9t+1)\) y
\(16+v_2(9t+5)\). En el 871 se obtiene \(10+v_2(5409t+8)\).
Para \(t=0\) las fechas de ruptura son 16, 16 y 13. Los últimos
anchos limpios son respectivamente 86, 128 y 113.

**Prueba escrita a partir del recuento.** Con padre uniforme e
índice uniforme en cada nivel de bits, la parte con \(R_8>N\)
es exactamente \((6352/85)2^{-N}\) para \(N\ge15\). Basta sumar
\(2^{16-j-N}\) sobre los 425 padres y dividir por 6800.
La espera media total es \(2293/272\). En cada padre variable
la media es \(n+2\) por la serie geométrica. Es una distribución
de **fechas de lectura**. No es una estimación de la frecuencia
de contraejemplos ni una explicación demostrada de los nueves
de la fase 4.

El [control reproducible](control/CodexBFechaDeUnaPareja.py) incluye
todos los textos binarios de longitud 13, todos los ternarios de
longitud 8, sus prefijos, los anchos 1 a 8 en los padres y
comprobaciones por T en las ramas de 17, 46 y 101 bits.

