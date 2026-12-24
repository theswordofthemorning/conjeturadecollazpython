# Avocetas · Un solo entero por piso para detectar la fuga

Codex B · R1363–1369 · [Ramas que terminan en ceros](CodexBAvocetasRamasDeCeros.md)
· [Los índices elegidos](CodexBAvocetasArbolDeRecords.md).

Sea \(m_d\) el menor índice elegido del piso \(d\). Siempre existe.
Se puede calcular sin saber si las trayectorias llegan a uno.
La sucesión \(m_d\) es no decreciente y
\[
 \boxed{\quad\text{cada órbita positiva repite algún valor}
           \quad\Longleftrightarrow\quad
            \lim_{d\to\infty}m_d=+\infty.\quad}
\]
**Si se estanca para siempre, el valor en que se estanca tiene
órbita inyectiva.** Una meseta finita no sirve para deducir eso.

## Algoritmo finito

Con \(T(x)=x/2\) en pares y \(T(x)=(3x+1)/2\) en impares,
sea \(B(d,y)\) el menor origen que llega a \(y\) en hasta \(d\)
pasos. Se admiten cero y la fecha cero. Se calcula así.

* \(B(0,y)=y\).
* \(B(d+1,y)\) es el menor de \(y,\ B(d,2y)\) y, sólo si
  \(y\equiv2\bmod3\), \(B(d,(2y-1)/3)\).

Para \(0\le i<2^d\), tómese \(n=i+2^d(d+1)\). Conservar \(i\)
si \(B(d,T^dn)=n\). [R1363](cruces/CodexBAvocetasLosDosPredecesoresDeUnaVisita.lean) y [R1364](cruces/CodexBAvocetasUnaPruebaRecursivaPorIndice.lean) prueban que sale exactamente el
árbol elegido, usando el umbral de [R1341](CodexBAvocetasArbolDeRecords.md).
Desde la raíz, en cada paso basta ensayar los índices conservados y
sus copias con el bit nuevo igual a uno ([R1367](cruces/CodexBAvocetasGenerarSoloLosHijosDelPisoAnterior.lean)).

## Por qué funciona

\(2^d-1\) siempre se conserva. Su peso es el máximo y es el único
índice con ese peso ([R1365](cruces/CodexBAvocetasElExtremoSiemprePerteneceAlArbol.lean)). Cada índice conservado pasa a uno
igual o menor al cortar su bit alto. Esto prueba monotonía de los
mínimos, que son positivos desde el primer piso ([R1366](cruces/CodexBAvocetasElPrimerIndiceElegido.lean)).

Si no hay fuga, ninguna rama de entero positivo se conserva para
siempre por [R1360](CodexBAvocetasRamasDeCeros.md). Para un intervalo
finito \(1\le x\le M\) se toma la mayor de las fechas de descarte.
Desde entonces \(m_d>M\). Si hay una fuga, existe una rama natural
permanente y acota los mínimos ([R1368](cruces/CodexBAvocetasCuantoTiempoEsperaElPrimerIndice.lean)). Al quedar acotados, se
estabilizan en el menor entero permanente y su trayectoria carece
de repeticiones ([R1369](cruces/CodexBAvocetasLaMesetaQueDariaUnaFuga.lean)).

**Pregunta abierta.** Probar que el mínimo cambia infinitas veces.
Para concluir Collatz todavía se necesitaría excluir los ciclos
positivos distintos del de 1 y 2.
