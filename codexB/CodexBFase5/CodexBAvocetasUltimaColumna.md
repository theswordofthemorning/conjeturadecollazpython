# Avocetas · La última columna y la primera vuelta de ocho pasos

Codex B · R1084–1095 · [El tablero](CodexBAvocetas.md) · [Los pesos tempranos](CodexBAvocetasTempranas.md).

En [R653](cruces/CodexBAvocetasCobertura.lean) tomamos \(i=2^d-1\), \(d\ge1\). Las ramas son
\(X_p=(p+1)2^d-1\), con \(p=0,1,2,3\). Cada reloj empieza en cero
y aplica \(T(x)=x/2\) para pares y \(T(x)=(3x+1)/2\) para impares.
Un acierto exige reunir las dos parejas de algún reparto, con
cuatro relojes independientes. El plazo es el mayor de los cuatro.

**Resultado para toda altura desde 3.** El primer plazo obedece a la tabla.

| Alturas | Primer plazo |
|---|---|
| \(d\equiv30\pmod{64}\) | \(d+8\) |
| \(d\equiv78\pmod{128}\) | \(d+9\) |
| Resto | Mayor que \(d+9\) si existe |

En las dos primeras filas sólo sirve el reparto 02 con 13 al primer
plazo. Para 02 ambos relojes marcan el plazo. Para 13 sirven \(d+3\)
y \(d+4\), respectivamente. En las alturas 1 y 2 los primeros
plazos son 7 y 6. Se puede seguir iterando desde 1.

## Por qué el cálculo es finito

Sea \(t\ge3\) el número de pasos permitidos después de la altura.
Las ramas llegan a \(Y_p=(p+1)3^d-1\) en fecha \(d\) tras \(d\)
impares. En cualquier palabra de \(t\) pasos y \(a\) impares,
[R1084](cruces/CodexBAvocetasElRestoAlSumarUno.lean) da

\[
  2^t(T^t x+1)=3^a(x+1)+R_t(x),\qquad 0\le R_t(x)<3^t .
\]

En un paso par se añade 1 y en uno impar se triplica el valor
trasladado. Si \(R_t(x)=0\), entonces \(2^t\mid x+1\). En \(Y_p\)
esto es imposible porque \(p+1\le4\).

En caso de reunión se avanzan los dos relojes por igual hasta que uno
marque \(d+t\). Si el otro marca \(b\le d\), al sustituir el valor
de esa rama se obtiene \(3^b\mid R_t(Y_p)\), luego \(b<t\).
Al comparar tamaños resulta \(3^{d-b}\le4\cdot2^{t+d-b}\).
Para \(d\ge3t+3\) se tiene \(d-b\ge2(t+2)\), que lo contradice
porque \(3^2>2^3\). Por [R1085](cruces/CodexBAvocetasLosImparesDelBorde.lean)–[R1087](cruces/CodexBAvocetasTrasladarLasDosReuniones.lean) se pueden decidir ambas reuniones
mirando sólo las llegadas y sus \(t\) pasos siguientes. Se conserva
también el reparto, incluso si la primera reunión de una pareja
ocurrió antes del corte.

En la fila \(x_p=(p+1)M-1\), escribimos cada salida de reloj \(b\le t\)
en la escala común \(2^t\). Con \(a_b\) el peso de esos \(b\) pasos,

\[
  2^t(T^b x_p+1)
  = M\cdot2^{t-b}3^{a_b}(p+1)+2^{t-b}R_b(x_p).
\]

El último término es menor que \(3^t\). Para \(M\ge3^t\), la igualdad
de dos salidas exige exactamente la igualdad de sus cocientes y de
sus restos. Ambos datos dependen de \(M\bmod 2^t\) por la ley de
levantamiento de una palabra ([R1088](cruces/CodexBAvocetasSepararElCoeficienteDelResto.lean) y [R1089](cruces/CodexBAvocetasUnRepresentantePorResiduo.lean)).

Por [R1090](cruces/CodexBAvocetasLaVueltaDelTresEntrePotenciasDeDos.lean), \(3^{2^{t-2}}\equiv1\pmod{2^t}\). [R1091](cruces/CodexBAvocetasElBordeVuelveEnUnMapaFinito.lean) prueba que
en cualquier altura \(d\ge3t+3\) se puede usar la fila pequeña con

\[
  e=d\bmod 2^{t-2},\qquad M=4^t+(3^e\bmod 2^t).
\]

Se obtiene un período válido. La respuesta sí o no puede tener
un período menor. En [R1092](cruces/CodexBAvocetasLasPrimerasFasesDelBorde.lean) el núcleo de Lean verifica las 32 fases
con siete pasos, las 64 con ocho y las 128 con nueve. En la última
tabla aciertan 30, 78 y 94. [R1093](cruces/CodexBAvocetasDesdeLaTerceraAltura.lean) cubre directamente las alturas
pequeñas. [R1094](cruces/CodexBAvocetasOchoPasosYPesoSinCota.lean) y [R1095](cruces/CodexBAvocetasLosRelojesDeLasDosFases.lean) deducen los plazos y los cuatro relojes.

## Qué cambia al mover el corte

La última columna tiene peso exactamente \(d\). Por tanto **con ocho
pasos extra hay aciertos de peso sin cota**. A plazo \(d\),
[el teorema con Evertse](CodexBAvocetasTempranas.md) asegura
sólo finitos pesos de acierto. La distinción está probada sin
suponer que todas las órbitas convergen. No se ha probado aquí que
ocho sea el primer margen con pesos sin cota en todo el tablero.
