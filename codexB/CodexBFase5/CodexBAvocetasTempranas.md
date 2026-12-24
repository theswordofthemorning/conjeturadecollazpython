# Avocetas · Sólo finitos pesos consiguen ambas reuniones al corte

Codex B · 23 de diciembre de 2026 · R1055–1065 · [Registro](CodexBAvocetasIndice.md).

**Teorema.** Existe un entero \(W\) independiente de \(d\) tal que
cualquier columna del tablero binario de [R653](cruces/CodexBAvocetasCobertura.lean) que consiga las dos
reuniones con plazo \(q\le d\) tiene peso a lo sumo \(W\) a fecha \(d\).

La prueba es escrita y usa el teorema 2 de Evertse. Lean comprueba
la reducción, las cancelaciones y el resultado bajo la estimación
`Sumas` que se deduce abajo del artículo. Esta parte externa no se ha
formalizado. Se obtiene finitud sin un valor numérico de \(W\).
La [reducción a una fila finita](CodexBAvocetasPerfiles.md) es efectiva
para cada tope dado.

## Relojes independientes y una palabra común

Se usa \(T(x)=x/2\) en pares y \(T(x)=(3x+1)/2\) en impares,
continuando en \(1,2,1\). Fecha cero en la entrada. Se eligen
\(d\ge1,\ 1\le i<2^d\) y las ramas \(X_j=i+2^d j\),
\(j\in\{0,1,2,3\}\). Sea \(w\) el número de impares en las fechas
\(0,\ldots,d-1\) de \(i\), \(M=3^w\) e \(y=T^d i\). Las ramas
comparten esas paridades y a fecha \(d\) están en \(Y_j=y+Mj\)
con \(0<y<M\). En lo que sigue las letras \(p,q,r,s\) son los cuatro
índices en algún orden. No se exige que las dos parejas coincidan
en un mismo valor.

Dada una reunión con ambos relojes a lo sumo \(d\), se avanza a la
vez hasta llevar el mayor a \(d\). El otro reloj queda en \(d-n\)
con \(n>0\), pues las llegadas son distintas. Por tanto
\(Y_p=T^{d-n}X_q\) y \(T^nY_p=Y_q\). Orientando las dos parejas
y poniendo primero la diferencia mayor se obtiene

\[
 T^nY_p=Y_q,\qquad T^m Y_r=Y_s,\qquad 1\le m\le n.
\]

Las paridades recorridas son los últimos \(n\) y \(m\) símbolos de
la misma palabra. Sus pesos \(a,b\) verifican
\(0\le b\le a\le w,\ a-b\le n-m\). Además,
\(2^nY_q\le4^aY_p<4^{2w+1}\), así que \(n<4w+2\).
Véanse [R1055](cruces/CodexBAvocetasLasDosVisitasAlCorte.lean) y [R1056](cruces/CodexBAvocetasElPesoDeUnaVisita.lean).

## Dos errores con el mismo signo

Con \(A=3^a,L=2^n,B=3^b,V=2^m\), el término aditivo de una palabra
de \(n\) pasos y \(a\) impares es a lo sumo \((3/2)^a-1\) en la
salida. Para maximizarlo se colocan al final todos los impares. Por
tanto \(0\le 2^w(LY_q-AY_p)\le LM\), y lo mismo para la segunda
visita. En \(z=y/M\) las condiciones necesarias son

\[
  0\le z+q-(A/L)(z+p)\le2^{-w},\qquad
  0\le z+s-(B/V)(z+r)\le2^{-w}.
\]

Al eliminar \(z\), [R1057](cruces/CodexBAvocetasElErrorAntesDelCorte.lean) utiliza la desigualdad general de [R820](cruces/CodexBAvocetasElDeterminantePequeno.lean).
Con \(P=(A+L)(B+V)\) da

\[
 D=(p-r)AB+(s-p)AV+(r-q)LB+(q-s)LV,\qquad
 2^w|D|\le32P.
\]

## La estimación externa exacta que se necesita

Sean \(X,Y,Z,U\) enteros, cada uno cero o de valor absoluto
\(2^j3^k\) con \(j,k\ge0\). Llamemos visible al primero si **ninguna
subsuma que lo contenga** es cero. Entonces existe un entero \(C>0\)
independiente de los cuatro sumandos tal que

\[
             |X|^{31}\le C\,|X+Y+Z+U|^{32}.
\]

Es la hipótesis `Sumas C` de [R1059](cruces/CodexBAvocetasElTerminoQueSobrevive.lean). Para deducirla se quitan los ceros
y después subsumas nulas hasta que no quede ninguna. La suma total no
cambia y \(X\) nunca se quita. Si sólo queda \(X\), basta \(C=1\).
En los demás casos se aplica J.-H. Evertse,
[On sums of S-units and linear recurrences, teorema 2, p. 228](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=5),
Compositio Mathematica 53 (1984), 225–244. En la desigualdad (14)
se toma el cuerpo racional, \(S=\{2,3,\infty\}\),
\(T=\{\infty\}\) y \(\varepsilon=1/32\).
El primer producto es 1 por la fórmula del producto aplicada a cada
término. La norma de (2), p. 226, es el máximo absoluto \(R\).
La suma tiene módulo al menos \(c R^{31/32}\). Se elige el menor
\(c>0\) entre dos, tres o cuatro términos y se toma
\(C\ge\max(1,c^{-32})\) entero. Esto basta porque \(|X|\le R\).

## Por qué sobrevive un término suficientemente grande

Todos los coeficientes de \(D\) tienen valor absoluto 1, 2 o 3.
La siguiente división cubre todas las cancelaciones.

* **\(m\ge2,\ n\ge m+2\).** Las valuaciones binarias están en los
  intervalos de dos elementos que empiezan en \(0,m,n,n+m\).
  Son disjuntos, así que cada subsuma no vacía tiene un único término
  de mínima valuación. Todos son visibles. El mayor en módulo es al
  menos \(P/4\) ([R1059](cruces/CodexBAvocetasElTerminoQueSobrevive.lean), [R1060](cruces/CodexBAvocetasLosCuatroTerminosVisibles.lean) y [R1061](cruces/CodexBAvocetasCuandoSeSeparanLosRelojes.lean)).
* **\(m\ge2,\ n\le m+1\).** El primer sumando siempre sobrevive por
  su valuación binaria. Se tiene \(B\le A\le3B,\ V\le L\le2V\).
  Si \(q>0\), la primera franja da \(L\le8A\) usando \(w\ge1\).
  Si \(q=0\), entonces \(s>0\) y \(V\le8B\). En ambos casos
  \(P\le625AB\), y el primer sumando mide al menos \(AB\) ([R1062](cruces/CodexBAvocetasDosRelojesVecinos.lean)).
* **\(m=1\).** En el caso par \(y\) tendría que ser múltiplo de
  \(M\). En el impar se cumple \(y+1=(2s-3r)M\). Por \(0<y<M\)
  y los límites de los índices, sólo caben \(y=M-1,\ r=1,\ s=2\).
  Así \(b=1,\ a\ge1\) y el determinante es \(A-4L\) o \(4A-L\).
  Es una diferencia entre un múltiplo de tres y una potencia de dos.
  Ambos términos sobreviven y el mayor mide al menos \(P/10\),
  pues \(P=5(A+L)\) ([R1058](cruces/CodexBAvocetasUnSoloPasoEntreLlegadas.lean) y [R1063](cruces/CodexBAvocetasElUltimoCasoDelDeterminante.lean)).

Por tanto \(P^{31}\le625^{31} C |D|^{32}\).
Junto con \(2^w|D|\le32P\) y \(P\le2^{8w+6}\) resulta
\[
              2^{24w}\le 64\cdot625^{31} C\,32^{32}.
\]
[R1064](cruces/CodexBAvocetasLaCotaDelPesoAlCorte.lean) y [R1065](cruces/CodexBAvocetasUnPesoParaTodaLaZonaTemprana.lean) dan el tope explícito en función de \(C\).

## Alcance

La estimación cubre todos los aciertos con plazo hasta \(d\).
El criterio de [R653](cruces/CodexBAvocetasCobertura.lean) admite plazos mayores y los necesita. La prueba
no decide cuántos pesos pequeños hay que incluir para agotar el catálogo.
El caso de la [fila de las V con cuatro pasos adicionales](CodexBAvocetasExponente.md)
tiene ecuaciones distintas y allí sigue abierta la alternativa de los
exponentes del viajero.
