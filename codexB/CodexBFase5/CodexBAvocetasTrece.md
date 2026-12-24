# Avocetas · La familia que adelanta dos pasos

Codex B · R1074–1083 · [Finitud de pesos](CodexBAvocetasTempranas.md) ·
[Prueba de un peso](CodexBAvocetasPerfiles.md).

En el tablero binario de [R653](cruces/CodexBAvocetasCobertura.lean) se habla de acierto temprano si cada
reloj de las dos parejas es a lo sumo la altura \(d\). El atajo
\(T\) conserva las fechas posteriores a 1. La entrada tiene fecha 0.
La firma es \((w,y)\), peso y llegada de \(i\) en fecha \(d\).

**Teorema en Lean.** Con \(w\le2\), la lista completa de los aciertos
tempranos es

\[
  a_0=13,\quad a_{k+1}=4a_k+1,\qquad
  d=r+2k+6,\quad i=2^r a_k,\qquad r,k\ge0.
\]

Todas las columnas de la lista tienen firma \((2,2)\) y el único
reparto que puede llegar a tiempo es 02 con 13. Los plazos mínimos son
\(d\) para \(k=0\) y \(d-2\) para \(k>0\).

| \(k\) | Primera altura | Índice en esa altura | Primer plazo |
|---:|---:|---:|---:|
| 0 | 6 | 13 | 6 |
| 1 | 8 | 53 | 6 |
| 2 | 10 | 213 | 8 |
| 3 | 12 | 853 | 10 |
| 4 | 14 | 3413 | 12 |

## La dirección obligada

Al alinear los relojes en el corte se necesitan dos visitas entre
\(Y_j=y+3^w j\). Por [R1056](cruces/CodexBAvocetasElPesoDeUnaVisita.lean) basta examinar diferencias
\(0<n<4w+2\) de peso a lo sumo \(w\). [R1074](cruces/CodexBAvocetasLasVisitasDePesoUnoYDos.lean) comprueba en el núcleo
que en los dos primeros pesos sólo la firma \((2,2)\) puede cubrir
los cuatro índices. Las visitas son de 20 a 2 en cinco o siete pasos
y de 29 a 11 en tres. La primera de siete sería incompatible con la
segunda. A fecha \(d-3\) habría 4 en la rama cero y 29 en la uno,
cuya diferencia 25 no es múltiplo de 8 ([R1075](cruces/CodexBAvocetasSoloElRepartoCruzado.lean)).

Por ello la condición exacta de [R1076](cruces/CodexBAvocetasCincoPasosDesdeVeinte.lean) es que, para \(t=d-5\),
\(T^t i=20\) y \(w_t(i)=1\). En esa fecha las cuatro ramas son
\(20,116,212,308\). Se comprueba \(T^5(212)=20\) y
\(T^5(308)=T^2(116)=29\).

Si el único impar está en fecha \(r<t\), entonces
\(3i+2^r=20\cdot2^t\). La igualdad es también suficiente.
Reducir módulo 3 obliga a \(t-r=2k+1\). Ésta es la fórmula anterior
porque \(3a_k+1=20\cdot 2^{2k+1}\). [R1077](cruces/CodexBAvocetasLaDireccionDeUnSoloImpar.lean) y [R1078](cruces/CodexBAvocetasTreceYCadaCuadrupleMasUno.lean) prueban que no
hay omisiones ni repeticiones.

## Cuándo se reúnen por primera vez

* Para la raíz 13 al intentar \(d-1\), la rama dos vale 40 en su
  último reloj y la rama cero vale 13 cinco pasos antes. No coinciden.
* Para las demás raíces, siete pasos antes del corte la columna vale
  80 y las ramas están separadas por 384. A fecha \(d-2\) las cuatro
  son \(8,44,80,116\). Las dos reuniones existen con diferencias 5 y 3.
  Al intentar \(d-3\), la rama tres vale 77 y la uno valía 232 tres
  pasos antes. Tampoco coinciden.

[R1079](cruces/CodexBAvocetasLosDosPasosGanados.lean), [R1080](cruces/CodexBAvocetasLosRelojesQueFaltan.lean) y [R1081](cruces/CodexBAvocetasLaPrimeraFechaDeCadaRaiz.lean) usan la necesidad de las mismas diferencias
en cualquier plazo anterior, porque se puede prolongar al corte
un encuentro ya conseguido.

## El conteo y su alcance

[R1082](cruces/CodexBAvocetasElConteoHastaPesoDos.lean) da una biyección. A plazo \(d\) hay
\(\max(0,\lfloor d/2\rfloor-2)\) aciertos de peso a lo sumo 2.
A plazo \(d-1\) o \(d-2\), cuando sea no negativo, hay
\(\max(0,\lfloor d/2\rfloor-3)\). Antes no hay ninguno.

[R1083](cruces/CodexBAvocetasElConteoEnCadaAltura.lean) demuestra que el conteo a plazo \(d\) vale en el tablero
**completo para toda altura** si y sólo si ningún peso desde tres
supera la prueba finita de [R1073](cruces/CodexBAvocetasUnaAlturaDecideCadaPesoTemprano.lean). El [control por franjas](CodexBAvocetasCienMillones.md)
descarta esos pesos hasta cien millones y por tanto incluye todos
los tableros hasta esa altura. La extrapolación universal está abierta.
El teorema de finitud no proporciona el último peso que debe revisarse.
