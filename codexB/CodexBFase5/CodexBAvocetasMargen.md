# Avocetas · De un tablero con tramos a otro sin huecos

Codex B · 23 de diciembre de 2026 · R1021–1029 · [Índice](CodexBAvocetasIndice.md).

## Una implicación de una sola altura

Sea \(B(d,L,q)\) el `tablero 0 1 L d q` de [R652](cruces/CodexBAvocetasDecision.lean). Los índices son
\(1,\ldots,2^d-1\). Cada tramo de **\(L+1\)** índices consecutivos
debe contener uno donde se reúnan dos parejas de la columna
\(i+2^d p,\ 0\le p\le3\). Valen los tres emparejamientos y cada rama
tiene su propio reloj de \(T\) entre 0 y \(q\), inclusive. Una columna
acierta si cumple esa condición. El mapa y la firma \((w,y)\) son los
de [las siete firmas](CodexBAvocetasSieteFirmas.md).

**Para todo \(d,q\) se tienen las dos implicaciones**

\[
 B(d+6,1,q)\ \Longrightarrow\ B(d,0,d+\max(q,6)),\qquad
 B(d,0,q)\ \Longrightarrow\ B(d+1,1,q+1).
\]

**Para cada \(L\)** existen constantes \(C,r\) independientes de \(d,q\)
tales que

\[
                 B(d+C,L,q)\ \Longrightarrow\ B(d,0,d+\max(q,r)).
\]

La reducción actúa entre dos tableros finitos. [R653](cruces/CodexBAvocetasCobertura.lean) exige éxitos a
alturas arbitrariamente grandes para deducir Collatz. Sigue faltando
demostrar que esos éxitos se dan.

## Por qué seis niveles bastan para las parejas vecinas

Al elevar \(i\) a \(32i\) en altura \(d+5\) se conserva su firma. En
peso \(w\ge2\) queda fuera de las doce excepciones altas. También se
ve sin calcular los índices. El exceso de altura sobre el peso ya es
al menos cinco. El único caso que quedaría es exceso cinco y llegada
\(V_w\). Para eso \(w=d\), pero entonces la firma original tiene
llegada \(U_w\). [R1021](cruces/CodexBAvocetasCincoNivelesDeMargen.lean) da una pareja consecutiva a altura \(d+6\)
con las mismas llegadas para **todo** prefijo. La holgura de cinco
antes de duplicar es mínima para este tipo de copia. Para cada
\(n<5\) se parte de \(U_w\) en altura \(w+(n\bmod2)\) y al sumar
\(n\) se vuelve a un borde de exceso 0, 2 o 4. Esta optimalidad
no impone un mínimo para métodos que sólo necesiten reuniones.

Si \(T^m x=T^n y\) y \(T^m z=T^n t\), una cita de \(x,z\) en fechas
\(i,j\le q\) da una de \(y,t\) en fechas \(n+i,n+j\). Basta aplicar
\(T^m\) a la igualdad de la cita. [R1022](cruces/CodexBAvocetasTransportarLosCuatroRelojes.lean) permite trasladar las dos
parejas con el mismo emparejamiento. En la aplicación \(m=d+6,n=d\).

El peso uno sólo deja, en fecha \(d\), los cuartetos
\((1,4,7,10)\) y \((2,5,8,11)\). En el primero se emparejan
\(1,4\) y \(7,10\). En el segundo se emparejan \(2,8\) y \(5,11\).
Ambos pasan a seis y ninguno a cinco. [R1023](cruces/CodexBAvocetasElPesoUnoSeResuelveEnSeis.lean) comprueba ese mínimo en
el núcleo. Para la dirección contraria se toma el miembro par de cada
pareja vecina, que desciende un nivel en un paso. [R1024](cruces/CodexBAvocetasDeUnaParejaATodoElPiso.lean) reúne ambos
argumentos.

## La parte infinita de la copia tiene una prueba finita

Escribimos \(R(d,w,y,L)\) si existen \(L+1\) índices positivos
consecutivos menores que \(2^d\) con idéntica firma \((w,y)\).
Una tabla de **semillas** \(S(L,W,H)\) exige \(R(H,W,y,L)\) para
cada \(y<3^W\) no divisible por tres. Fijamos \(W\ge1\).

Al añadir un bit de paridad se traslada todo el tramo por cero o
\(2^d\). En particular, añadir un cero permuta las unidades por
división entre dos módulo \(3^W\). Por eso una tabla de semillas
sirve en todas las alturas posteriores. [R1025](cruces/CodexBAvocetasUnaAlturaDeSemillas.lean) obtiene tablas para
dos pesos consecutivos a la misma altura a partir de
[R508](cruces/CodexBUnaFranjaParaTodosLosPrefijos.lean).

Bajo \(S(L,W,H)\), para un margen fijo \(C\), son equivalentes

1. Para toda firma positiva \((w,y)\) de cualquier altura \(d\) con
   \(w\ge W\), se tiene \(R(d+C,w,y,L)\).
2. Lo mismo restringido a \(w=W\) y \(d+C<H\).

En efecto, las semillas cubren el resto del peso \(W\). Para pesos
mayores se elimina la última paridad. Queda al menos peso \(W\), se
aplica la inducción y se repone esa paridad simultáneamente al tramo.
[R1026](cruces/CodexBAvocetasLaPruebaFinitaDeUnMargen.lean) prueba la equivalencia y la suficiencia de \(C=H-W\).
[R1027](cruces/CodexBAvocetasElAlgoritmoDelMargen.lean) da las decisiones finitas `semillas` y `margen`. En particular,
una tabla certificada permite hallar el menor \(C\) por búsqueda finita.
Esta decisión sólo trata la copia de firmas.

## Recuperar también los pesos bajos

Tómense \(W\ge2\), \(S(L,W,H)\) y \(S(L,W+1,H)\), y un margen
\(C\) que supere el control anterior. Supóngase \(d+C\ge H\) y
\(B(d+C,L,q)\). Cada firma del piso \(d\) con \(w\ge W\) tiene
una racha a altura \(d+C\). Un acierto en esa racha da directamente
un acierto a plazo \(q\) para las cuatro llegadas \(y+3^w p\).
El regreso al piso \(d\) cuesta como máximo \(d\) pasos más.

Las dos tablas de semillas dan el mismo acierto para todas las
unidades en los pesos \(W,W+1\). [R887](cruces/CodexBAvocetasElAmarreEnDosAlturasExactas.lean) recupera así la llegada a 1
de las unidades positivas menores que \(36\cdot3^{W-1}\). Esto
incluye todos los cuartetos de llegada con \(1\le w<W\).
[R1028](cruces/CodexBAvocetasLeerLaRachaEnElTablero.lean) obtiene un plazo común \(r\) para ellos mediante [R886](cruces/CodexBAvocetasUnaFechaParaUnaVentanaFinita.lean).
El control concreto `Pequenios` de [R1029](cruces/CodexBAvocetasUnTramoDaTodoElTablero.lean) permite usar cualquier
\(r\) que ya se haya verificado. En la existencia uniforme se separa
también el caso en que ese intervalo no esté resuelto. En tal caso
las dos tablas impiden el antecedente. Tomando \(C=H\) se cubre
incluso \(d=0\).
