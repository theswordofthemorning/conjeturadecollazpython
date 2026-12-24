# Avocetas · Una fuga dejaría infinitas ramas que terminan en ceros

Codex B · R1352–1362 · [El árbol de los récords](CodexBAvocetasArbolDeRecords.md)
· [La suma de recíprocos](CodexBAvocetasReciprocos.md).

**Una órbita positiva carece de repeticiones si y sólo si en su clase
hay un entero positivo cuyos restos sean elegidos en todas las alturas.**
Además, si existe uno, hay índices de esa misma clase tan grandes como
se quiera con esa propiedad. Para excluir la fuga bastaría probar que
sólo hay una cantidad finita de ramas que terminan en ceros.

Los bits se añaden **desde el menos significativo**. La rama de \(x\)
es \(x\bmod2^d\) en altura \(d\). Una vez que \(2^d>x\), sólo añade
ceros. Esta condición distingue las ramas naturales de las otras ramas
infinitas del árbol. Por ejemplo, \(2^d-1\) añade siempre unos.

Se usa el atajo \(T\) que divide por dos en pares y aplica
\((3x+1)/2\) en impares. Un positivo tiene una órbita inyectiva si todas
sus iteraciones son distintas. En los naturales eso implica salir
definitivamente de cada intervalo finito. Se continúa después de 1.
Compartir clase significa que hay una igualdad de visitas con relojes
independientes.

## La coordenada que permite escoger

Sea \(r_j(n)\) el número de impares antes de la fecha \(j\).
Reutilizamos el normalizado de [Perdices](../../depuracion/perdices20261007/PerdicesColisiones.lean).
Si \(n\) tiene órbita inyectiva, existe
\[
 A(n)=\lim_{j\to\infty}\frac{2^jT^j n}{3^{r_j(n)}},
 \qquad n\le A(n)\le n\,\exp(79/3).
\]
Cada paso par conserva el término normalizado. Cada paso impar lo
multiplica por \(1+1/(3T^j n)\). La cota se sigue de \(1+t\le e^t\)
y [R1351](CodexBAvocetasReciprocos.md). Véanse [R1352](cruces/CodexBAvocetasLaCoordenadaDeCadaVisita.lean), [R1353](cruces/CodexBAvocetasElProductoNormalizadoDePerdices.lean) y
[R1354](cruces/CodexBAvocetasLaCoordenadaLimiteDeUnaFuga.lean). Si \(T^kx=T^dn\), ambas órbitas tienen una cola común.
La composición del normalizado da exactamente ([R1355](cruces/CodexBAvocetasCompararDosCoordenadasPorUnaLlegada.lean))
\[
  \frac{A(x)}{A(n)}
     =\frac{2^k}{3^{r_k(x)}}\frac{3^{r_d(n)}}{2^d}.
\]

## Del escape a una rama natural

Llamemos \(C(n)\) al conjunto de los \(x\) que llegan a alguna visita de
\(n\) con reloj no mayor, es decir, \(T^kx=T^dn\) para algún \(k\le d\).
El propio \(n\) pertenece al conjunto y \(x\in C(n)\) implica
\(C(x)\subseteq C(n)\) ([R1356](cruces/CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias.lean)).

Escogemos en \(C(n)\) un origen \(x\) de **menor \(A\)** y, en empate,
el menor entero. Esto se puede hacer porque toda mejora cumple
\(x\le A(x)\le A(n)\), un intervalo finito. La existencia de este
mínimo no presupone un algoritmo para comparar los límites ([R1357](cruces/CodexBAvocetasElMenorPuntoDisponible.lean)).

Fijemos cualquier fecha \(d\) de \(x\). Todo origen \(y\) que llega a
\(T^d x\) en \(k\le d\) está en \(C(n)\). Así, \(A(y)\ge A(x)\).
Por la fórmula de la cola, el multiplicador de ese rival es como máximo
el de \(x\). Si coinciden el peso y la fecha, los dos límites son iguales
y el desempate da \(x\le y\). Son exactamente las dos condiciones de
[R1336](CodexBAvocetasArbolDeRecords.md). La reducción a los \(d\)
bits bajos vale para todo \(d\) ([R1358](cruces/CodexBAvocetasElIndiceQueNuncaSeDescarta.lean)).

## De una rama natural al escape

Si \(T^ix=T^{i+b}x\) con \(b>0\), el multiplicador del tramo repetido
es estrictamente menor que uno. La identidad afín da la desigualdad
débil y las potencias de dos y tres excluyen la igualdad. Por tanto
la fecha \(i\) llega al mismo destino con multiplicador **mayor**
que la fecha \(i+b\). La rama queda fuera a más tardar allí ([R1359](cruces/CodexBAvocetasUnaRepeticionDescartaLaRama.lean)).
[R1360](cruces/CodexBAvocetasRamasDeCerosYOrbitasInyectivas.lean) formaliza la equivalencia, incluso por clase.

## Por qué serían infinitas

Para un mismo \(x\), dos acuerdos \(T^kx=T^dn\) y \(T^jx=T^mn\)
obligan a \(d+j=m+k\) si la órbita de \(n\) es inyectiva. En particular
el desfase está fijado. Si \(x\in C(T^tn)\), ese desfase a favor de
\(x\) tiene que ser al menos \(t\). Cualquier conjunto finito de
enteros queda excluido de \(C(T^tn)\) a partir de cierto \(t\)
([R1361](cruces/CodexBAvocetasElDesfaseDeUnaLlegada.lean)). Aplicar la selección a esa cola da una rama permanente de la
misma clase fuera del conjunto. [R1362](cruces/CodexBAvocetasUnaFugaDariaInfinitasRamas.lean) lo prueba para cada umbral.

**Límite.** La equivalencia aísla la fuga. Una órbita que acaba en
un ciclo, sea cual sea, tiene repeticiones. El argumento no decide
la existencia de otros ciclos positivos.
