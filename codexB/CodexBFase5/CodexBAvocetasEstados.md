# Avocetas · ¿Cuántos estados hacen falta para reconocer las excepciones?

Codex B · R1194–1203 · [Una pareja en lugar de dos](CodexBAvocetasUnaPareja.md) ·
[La paridad de las ramas](CodexBAvocetasParidad.md).

Se usa \(T(n)=n/2\) en pares y \(T(n)=(3n+1)/2\) en impares, también
en 1. En el tablero binario \(D=2^d,\ 1\le i<D\) miramos las dos
ramas altas \(2D+i,\ 3D+i\). **Acierto a plazo \(q\)** significa que
coinciden en dos fechas independientes \(0\le j,k\le q\). Una
**excepción definitiva** es una columna sin reunión en ningún plazo.

## Qué bastaría probar

Un autómata finito determinista lee los \(d\) bits de \(i\), con los
ceros iniciales y desde el bit más significativo. Usa la misma regla
para cada bit. Después del último bit el estado dice sí o no. Se
ignora la respuesta en cero.

Cada una de las siguientes afirmaciones equivale a Collatz. En cada
caso se pide un número fijo \(N\) de estados y alturas \(d\) sin
cota. **Se puede cambiar el autómata entero de una altura a otra.**

1. Se reconocen exactamente las excepciones definitivas, usando el
   no para marcarlas.
2. El autómata dice sí en todo acierto a plazo \(d+4\), y no en
   toda excepción definitiva. Puede elegir libremente en las demás
   columnas, incluso entre copias que se reúnen tarde.
3. Para algún \(q\ge d+4\), que también puede cambiar con la altura,
   se reconocen exactamente los aciertos a plazo \(q\).

[R1202](cruces/CodexBAvocetasLosEstadosDeLasExcepciones.lean) prueba el segundo criterio y [R1203](cruces/CodexBAvocetasDosMapasParaElMismoCriterio.lean) los otros dos. En el tercero,
para \(d,q\) y un lector dado, `revisa` es una prueba finita. El campo
`paso` acepta naturales por comodidad, pero sólo se consulta en 0 y 1.
Así que también se pueden enumerar todas las tablas para \(N\) fijo.

**Límite.** La existencia de esos lectores sigue abierta. Si Collatz
es cierta, un solo estado que siempre dice sí resuelve los dos primeros.
Para el tercero se toma además el máximo de los plazos requeridos en
las finitas columnas. La implicación útil es la contraria. Si hubiese
un contraejemplo, incluso en el segundo criterio, para cada \(N\)
**todo** lector de \(N\) estados fallaría en **cada** piso suficientemente
alto.

## Por qué las rachas importan

**Sin hipótesis.** Para cualquier \(L\), en cada piso suficientemente
alto hay \(L+1\) aciertos seguidos a plazo \(d+4\). En [R1025](cruces/CodexBAvocetasUnaAlturaDeSemillas.lean) se elige
el peso par \(w\) entre dos pesos consecutivos. La firma
\((w,3^w-1)\) aparece en racha. Al llegar al corte, con \(M=3^w=4a+1\),
las dos entradas son \(3M-1\) y \(4M-1\). Las cuentas de [R1194](cruces/CodexBAvocetasCuatroPasosParaLaParejaAlta.lean) son

\[
\begin{aligned}
12a+2 &\to 6a+1 \to 9a+2,\\
16a+3 &\to 24a+5 \to 36a+8 \to 18a+4 \to 9a+2.
\end{aligned}
\]

Tomando \(L=2\cdot2^k\), caben todas las columnas
\(u2^k+j,\ 0\le j<2^k\), con el mismo prefijo de \(r=d-k\) bits
y \(0<u<2^r\). Así lo hace [R1195](cruces/CodexBAvocetasUnBloqueAlineadoEnCadaAltura.lean). Se fija \(k\) antes de hacer crecer
la altura.

**Si Collatz fallara.** Fijemos \(B,L\). En cada altura grande,
dentro de **cada** prefijo de hasta \(B\) bits habría \(L+1\)
excepciones definitivas consecutivas. Para \(r\le B,\ u<2^r,\ d=r+k\),
en las columnas \(u2^k+j\) se comparan

\[
          j+(u+2\cdot2^r)2^k,\qquad j+(u+3\cdot2^r)2^k .
\]

Estas dos ramas son distintas y están fijas al variar \(k\). Se aplica
[R641](cruces/CodexBAvocetasParejas.lean) con ellas y se toma un máximo finito de umbrales. [R1196](cruces/CodexBAvocetasEnCadaPrefijoHayExcepciones.lean) da la
afirmación simultánea, con \(j>0\) incluso cuando \(u=0\). En
particular, [R1197](cruces/CodexBAvocetasUnSoloPrefijoDeLongitudAcotada.lean) demuestra que bastaría **un solo bloque completo**
de longitud relativa al menos \(2^{-B}\) en alturas sin cota, alineado
en un prefijo que puede variar, con plazo libre.

## Cómo se alarga un bloque sin cambiar de piso

En un autómata consideremos dos conjuntos de estados.

* \(E(t)\) contiene los alcanzables desde el inicio en exactamente
  \(t\) bits.
* \(S(t)\) contiene los estados desde los que **toda** continuación
  de exactamente \(t\) bits acaba en sí.

[R1198](cruces/CodexBAvocetasLaLecturaDeLasColumnas.lean) prueba la concatenación aun con ceros iniciales. En [R1199](cruces/CodexBAvocetasDosConjuntosDeEstados.lean) se
demuestra que existe un bloque aceptado de \(2^k\) columnas con
prefijo de \(r\) bits si y sólo si \(E(r)\cap S(k)\ne\varnothing\).

El par \((E(t),S(t))\) tiene a lo sumo \(4^N\) valores. Su sucesor
depende sólo de ese par. Para \(E\) se añade el último bit y para
\(S\) se consideran los dos primeros bits posibles. Por [R1200](cruces/CodexBAvocetasUnPeriodoParaLaEntradaYLaSalida.lean) hay
\(a,c\), con \(c>0,\ a+c\le4^N\), tales que ambos conjuntos se
repiten con período \(c\) desde \(a\).

Fijemos \(k=4^N\) y tomemos el bloque de aciertos tempranos. Mientras
\(r>4^N\), se puede sustituir \((r,k)\) por \((r-c,k+c)\). Tanto
\(E(r)\) como \(S(k)\) se conservan porque \(r-c\ge a,\ k\ge a\).
La suma sigue siendo \(d\). Se obtiene otro bloque aceptado con
prefijo de longitud a lo sumo \(4^N\), sin exigir que coincida con
el primero. [R1201](cruces/CodexBAvocetasAcortarUnPrefijoSinCambiarLaAltura.lean) formaliza esta reducción finita.

Todas las columnas positivas del nuevo bloque deben reunirse. Esto
contradice [R1196](cruces/CodexBAvocetasEnCadaPrefijoHayExcepciones.lean) con \(B=4^N,\ L=0\) si Collatz falla. Se usa una
sola altura durante el cambio de prefijo. No se presupone una ley
para las transiciones entre alturas.

[Pruebas Lean](CodexBAvocetasIndice.md) · [Recibo](evidencia/CodexBCrucesFase5.txt).
