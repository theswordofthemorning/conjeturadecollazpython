# Avocetas · Basta mirar los primeros pasos que salen

Codex B · R1457–1464 · [Primeras visitas](CodexBAvocetasPrimerasVisitas.md)
· [Crecimiento del mapa](CodexBAvocetasPendienteDelMapa.md).

Sea \(T\) el atajo, con \(T(1)=2\) y \(T(2)=1\). Se cuentan pasos
de \(T\) desde la fecha cero. El mapa \(S_L(d)\) contiene los valores
visitados desde \([1,L]\) en las fechas menores que \(d\).
Es completo si contiene todas las visitas futuras.

## A qué extremos sirve un origen

Para \(n\ge1\) y \(d\ge0\), sean
\[
 a_d(n)=\min\{x:\exists k\le d,\ T^k x=T^d n\},
 \qquad b_d(n)=a_d(Tn).
\]
El primero es el menor origen que llega en plazo. El segundo es el
menor que llega a \(T^{d+1}n\) **antes** de \(d+1\).
Ambos son no crecientes en \(d\) y terminan fijándose en \(a(n)\)
y \(a(Tn)\), respectivamente ([R1457](cruces/CodexBAvocetasElPrimerOrigenAlCorte.lean), [R1458](cruces/CodexBAvocetasCadaOrigenCubreUnIntervaloDeExtremos.lean)). Se tiene
\(V_d(n)\iff a_d(n)=n\).

A fecha \(d+1\) y para un ganador \(V_{d+1}(n)\), su destino es
nuevo y se le atribuye a él exactamente en los extremos
\[
                       n\le L<b_d(n).
\]
El intervalo puede ser vacío. La unión de esos intervalos sobre los
ganadores describe todos los mapas que siguen abiertos. Sólo hacen
falta los impares con \(2L<3n+1\) ([R1459](cruces/CodexBAvocetasLaUnionExactaDeLosIntervalos.lean)).

## Un test sin desempate

Cada origen \(n\le L\) con \(Tn\le L\) da en el paso \(d+1\) un valor
que ya pertenece a \(S_L(d+1)\). Las únicas salidas de la base son
\[
        L<y\le \lfloor(3L+1)/2\rfloor,\qquad y\equiv2\pmod3 .
\]
Todas son imágenes de impares \(n=(2y-1)/3\le L\).
Por [R1460](cruces/CodexBAvocetasBastaElPrimerPasoQueSale.lean) y [R1461](cruces/CodexBAvocetasElTestExactoDeLasSalidas.lean),
\[
 S_L(d+1)\text{ completo}
 \quad\Longleftrightarrow\quad
 a_d(y)\le L\quad\text{en cada salida }y.
\]
La condición pide una llegada desde la **base**. Encontrar un socio
menor que \(y\) que aún esté fuera de la base no acredita este test.
La misma regla con \(a(y)\), al permitir cualquier plazo propio de
cada salida, equivale a excluir las fugas que empiezan en \([1,L]\).

Si \(y\) gana en \(d\), su preimagen impar \(n\) gana en \(d+1\).
En efecto, \(x<n\) implica \(Tx<Tn\), así que el primer paso de un
rival contradice la victoria de \(y\). Una llegada de fecha cero
también la contradice. Ese \(n\) aporta un valor nuevo en todos los
extremos \(n\le L<y\) ([R1462](cruces/CodexBAvocetasLosGanadoresDeLaSalida.lean)).

## Cuándo el salto es exactamente un paso

Si \(n\) impar gana en \(d+1\), por [R1464](cruces/CodexBAvocetasElTopeDeRestoDos.lean)
\[
 b_d(n)\equiv2\pmod3
 \quad\Longleftrightarrow\quad b_d(n)=Tn
 \quad\Longleftrightarrow\quad V_d(Tn).
\]
Si un tope menor tuviese ese resto, su preimagen impar sería un
socio menor para \(n\) en el plazo. En una clase de fuga y para una
base de fondo \(n\), el [sucesor](CodexBAvocetasExcepcionesPermanentes.md)
es \(Tn\) exactamente cuando tiene resto dos módulo tres ([R1463](cruces/CodexBAvocetasElSucesorDeRestoDos.lean)).
