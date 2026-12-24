# Avocetas · Una sola clase alcanza el máximo en cada largo

Codex B · R1623–1628 · [El coste y sus unidades](CodexBAvocetasCostePorBloques.md)
· [Control y reproducción](CodexBAvocetasCostePorBloques.md#reproducción)
· [Clases extremas](evidencia/CodexBAvocetasCostesExtremos.csv).

Usamos el atajo \(T\) sobre los naturales. Para \(h=d+1\ge1\)
comparamos \(S_h(n)=2^h T^h n/3^{w_h(n)}-n\) entre entradas cuyos
prefijos **anteriores** al último paso son firmes. Esto significa
\[
 w_j(n)\ge m_j,\qquad
 m_j=\min\{w\in\mathbb N:3^w\ge2^j\},\qquad 0\le j\le d.
\]
Aquí \(m_j\) es un peso, distinto del primer índice del árbol.
En el código se llama `minimo j`. Como siempre, \(w_j\) cuenta
entradas impares anteriores a \(j\). Llamemos \(r_j=2^j/3^{w_j}\).

**El máximo se alcanza en exactamente una clase módulo \(2^h\).**
Sus entradas tienen \(w_j=m_j\) hasta \(d\) incluido y \(T^d n\)
impar. Cualquier otra clase admisible pierde al menos \(1/27\)
de unidad de entrada, cualquiera que sea el largo.

## Por qué la misma elección optimiza todos los prefijos

Las diferencias \(m_{j+1}-m_j\) son cero o uno. [R1623](cruces/CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo.lean) construye los
bits de paridad en ese orden por [R1297](cruces/CodexBAvocetasUnirDosPalabrasDeParidades.lean). Se puede añadir un último
bit impar. Para cualquier otra entrada admisible se tiene
\(r_j\le R_j=2^j/3^{m_j}\) para \(j\le d\), y el paso final da
\(r_{d+1}\ge2r_d/3\). [R1612](cruces/CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.lean) implica
\[
 4S_{d+1}=1+\sum_{j<d}r_j+r_d-r_{d+1} .
\]
Por tanto el máximo es
\[
 4M_{d+1}=1+\sum_{j<d} R_j+R_d/3.
\]
[R1624](cruces/CodexBAvocetasElUltimoPasoQueHaceMayorElSumando.lean) produce la igualdad. En igualdad también debe coincidir el
inverso final. De aquí se recuperan el peso final y el sumando
entero. La identidad afín y la coprimalidad de 2 con 3 fuerzan el
mismo resto binario y todos los miembros del resto lo alcanzan
([R1625](cruces/CodexBAvocetasUnaUnicaClaseDeMaximosPorLargo.lean)).

## Contar cuánto se puede apartar una entrada

Si \(w_j>m_j\), entonces \(r_j\le R_j/3\) y
\(R_j-r_j\ge2/9\), ya que \(R_j\ge1/3\) ([R1626](cruces/CodexBAvocetasElPrecioDeCadaPrefijoPorEncimaDelMinimo.lean)).
Con \(E=\#\{j<d:w_j>m_j\}\) y \(\Delta=M_{d+1}-S_{d+1}\),
[R1627](cruces/CodexBAvocetasCuantosDesviosPermiteLaCercaniaAlMaximo.lean) da la contabilidad completa
\[
 2E+3(R_d-r_d)+3(3r_{d+1}-2r_d)\le36\Delta .
\]
Así **\(E\le18\Delta\)**. Para estar a menos de \(1/18\) del
máximo, todas las fechas anteriores a \(d\) deben llevar el peso
mínimo. Si únicamente se tiene exceso en \(d\), el paso que
llevó allí debía ser par en la clase máxima. Por ello
\(R_d=2R_{d-1}\ge2/3\), lo que eleva a \(1/27\) la pérdida
mínima. Un último paso par con todos los pesos previos mínimos
cuesta al menos \(1/9\). [R1628](cruces/CodexBAvocetasUnaSeparacionFijaEntreElMaximoYLosDemas.lean) reúne los casos.

El control recorre directamente todos los restos hasta \(h=18\)
y obtiene una sola clase máxima cada vez. Para comprobar también
largos altos, la construcción por levantamiento binario se siguió
hasta \(h=2456\). La prueba no depende de esos datos. Esta
optimización estudia el sumando de un prefijo. Todavía hace falta
incorporar la [reunión desde el otro origen](CodexBAvocetasVuelco.md)
para descartar un desacuerdo.
