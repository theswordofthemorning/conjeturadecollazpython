# Avocetas · Una tabla finita para cualquier ciclo dado

[Volver al resultado principal](CodexBAvocetas.md) · R643–647, R654–674 y R696–699.
Usamos el atajo \(T\), la fecha inicial cero y el peso \(w_j\) de los
primeros \(j\) pasos. En `Cita` los dos relojes pueden ser distintos.
[Control numérico](evidencia/CodexBAvocetas.txt).

## Qué queda decidido si se entrega una vuelta cerrada

Sean \(x>0,\ h\ge0,\ s>0\) y \(T^{h+s}x=T^h x\). Basta conocer una
cota \(M\) para los valores de fechas \(0,\ldots,h+s-1\). No hace falta
que el período sea mínimo, que el ciclo contenga el 1 ni que se conozca
qué hacen las otras órbitas. Fijemos \(P,E\ge0\). Para cada \(d\)
construimos una tabla de bits, uno por pareja \(0\le p,q\le P\),

\[
 B_d(p,q)=[\exists i,j\le d+E:\ T^i(x+2^d p)=T^j(x+2^d q)] .
\]

Por [R660](cruces/CodexBAvocetasMascaras.lean) y [R661](cruces/CodexBAvocetasRepresentante.lean) todos sus aciertos y excepciones **se repiten juntos**.
Con \(b(t)=1+\lfloor\log_2 t\rfloor\) para \(t>0\), sirven

\[
\begin{aligned}
 K&=(12M^2+1)\big(E+b((M+P)M)\big),\\
 A&=2(K+E)+b(M+P)+E,\qquad H=K+\max(h,2A+b(M)),\\
 v(E)&=1\quad(E\le1),\qquad v(E)=2^{\max(1,E-2)}\quad(E\ge2).
\end{aligned}
\]

Se tiene \(B_{d+s v(E)}=B_d\) para \(d\ge H\). Basta guardar las
profundidades menores que \(H+s v(E)\). Para \(x=1,h=0,s=2,M=2,P=9\)
y \(E=7\) el corte es 2992. El control de dos períodos observó las 32
vueltas de la cota. El corte se eligió para que funcione en general.

### Por qué se pierde la dependencia de la profundidad

Al prolongar simultáneamente una cita hasta que un reloj llegue al
plazo se mantiene la igualdad. En una órbita acotada cada tramo de
\(12M^2+1\) pasos reduce la pendiente de la rama al menos a la mitad.
La comparación con el valor final impide que el otro reloj quede
demasiado atrás. El prefijo cero se trata aparte. [R654](cruces/CodexBAvocetasContraccion.lean)–[R656](cruces/CodexBAvocetasVentanaCiclica.lean) reducen
la cita a los últimos \(K+E\) pasos a partir del corte indicado.

Sea \(z=T^{d-K}x\) y escribamos \(3^{w_{d-K}(x)}=c+2^E Q\) con
\(0\le c<2^E\). Para \(X_p=z+2^K c p\) y \(0\le i\le K+E\), el valor
a la fecha \(d-K+i\) es

\[
 T^i X_p+Q\,2^{K+E-i}3^{w_i(X_p)}p .
\]

Desde el corte, \(T^i X_p<Q\). Dos valores son iguales exactamente
cuando coinciden los dos coeficientes de esta escritura ([R657](cruces/CodexBAvocetasDosCoeficientes.lean) y [R658](cruces/CodexBAvocetasUmbral.lean)).
Sólo quedan \(z,c\). En una vuelta se repite \(z\) y el peso aumenta
en una constante. Como \(3^{v(E)}\equiv1\bmod 2^E\), tras \(v(E)\)
vueltas vuelve también \(c\) ([R659](cruces/CodexBAvocetasRelojCircular.lean)). El supuesto de entrada en ciclo
es esencial para esta conclusión.

## Distinguir la llegada a 1 de una cita que se adelanta

Para \(z,v>0\), [R662](cruces/CodexBAvocetasDetector.lean) y [R663](cruces/CodexBAvocetasOchoRestos.lean) dan

\[
 T^4(z+2v)=T^3(z+3v)\ \Longleftrightarrow\ z=1,\quad v\equiv1\pmod8.
\]

En \(x+2^d p\) con \(p=2\cdot3^k,3\cdot3^k\) y fechas \(d+4,d+3\)
la señal vale exactamente cuando \(T^d x=1\) y \(w_d(x)+k\) es par.
Con \(k=0,1\) ambas señales permanecen apagadas hasta la primera visita,
si la hay, y después el par de bits tiene período mínimo 4 ([R664](cruces/CodexBAvocetasDosParejas.lean) y [R665](cruces/CodexBAvocetasCuatroEstados.lean)).
Al permitir cualquier fecha hasta \(d+4\), **durante una visita a 1**
sólo se añade \(k=0,x=2^j,d=j+2\) ([R666](cruces/CodexBAvocetasAntesDeLaVuelta.lean)–[R670](cruces/CodexBAvocetasClasificacion.lean)).

En la progresión \(V_i=8+18i\) ya se ha incorporado un factor 9 y un
paso adicional. Para \(N_p=V_i+18\cdot2^d p\), [R671](cruces/CodexBAvocetasFilaDeUves.lean) demuestra

\[
 T^{d+5}N_{2\cdot3^k}=T^{d+4}N_{3\cdot3^k}
 \quad\Longleftrightarrow\quad
 T^{d+1}V_i=1,\quad w_{d+1}(V_i)+k\text{ par}.
\]

En cada visita a 1, aun con ambos relojes libres hasta \(d+5\), acierta
exactamente un \(k\) entre 0 y 1. Dos niveles después acierta el otro.
[R672](cruces/CodexBAvocetasTramosQueAlternan.lean) da bloques fijos tan largos como se quiera con esa alternancia
simultánea. Fuera de las visitas hay más citas. Por ejemplo \(d=5,i=28\)
da \(T^6 V_i=8\) y \(T^8(1664)=T^{10}(2240)=20\).
El primer plazo es 10 y bajo \(d\mapsto d+6,\ i\mapsto64i+28\) aumenta
en 6 para cada copia ([R673](cruces/CodexBAvocetasCopiasEnLaFila.lean) y [R674](cruces/CodexBAvocetasFalsosPositivos.lean)). Véase [la otra orilla](CodexBAvocetasBordes.md).

## Coste de todas las copias por duplicación

Si el primer plazo de \(x,y>0\) es \(H\), basta mirar sus órbitas hasta
\(H\) para calcular el primer plazo de \(2^r x,2^r y\) para cualquier \(r\).
Se toma el mínimo de los candidatos siguientes ([R696](cruces/CodexBAvocetasPlazoDeCualquierCopia.lean) y [R697](cruces/CodexBAvocetasUnSaltoPorSentido.lean)).

- \(r+H\).
- \(k\) si \(2^k x=y\) o a la inversa.
- \(h+\max(r,k)\) si \(h<H,\ k>0,\ T^h y=2^k x\) o a la inversa.
  Basta el menor \(h\) de cada orientación.

Si ninguno vuelve a su valor inicial y no son múltiplos diádicos uno
de otro, la fórmula se reduce a \(\max(H,r+h_*)\) para cierto
\(h_*\le H\) ([R698](cruces/CodexBAvocetasMeseta.lean)). En [R699](cruces/CodexBAvocetasCuatroDuplicaciones.lean), \(T^{11}(926)=16\cdot62\) y el primer
plazo de las copias de 62 y 926 es \(\max(15,r+11)\).

Antes de esta fórmula, [R643](cruces/CodexBAvocetasCopias.lean)–[R645](cruces/CodexBAvocetasCertificado.lean) ya permitían certificar el plazo en
las quince columnas \(1\le i\le15\) de profundidad 4 y sus copias por
seis duplicaciones. Por [R646](cruces/CodexBAvocetasQuince.lean) y [R647](cruces/CodexBAvocetasTresCambios.lean), tras \(r\) copias los plazos
máximos de los repartos \(01|23,\ 02|13,\ 03|12\) son \(6r\) más
82, 74 y 77. El óptimo cambiando de reparto en cada columna es
\(6r+70\). A ese plazo las copias de los sufijos 9, 11 y 5 obligan a
usar respectivamente los tres repartos. Se trata sólo de estas quince
columnas copiadas.
