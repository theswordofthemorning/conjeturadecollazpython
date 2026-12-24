# Avocetas · Rachas de cualquier largo con plazo exacto en cada altura grande

Codex B · R1096–1101 · [La última columna](CodexBAvocetasUltimaColumna.md) ·
[Las semillas de una racha](CodexBAvocetasMargen.md).

**Teorema en Lean.** Se elige cualquier \(L\ge0\). Existe \(C\)
tal que en cada altura \(d\ge4C+30\) del tablero binario de [R653](cruces/CodexBAvocetasCobertura.lean) hay

* \(L+1\) columnas consecutivas con primer plazo **exactamente \(d+8\)** cada una.
* Otras \(L+1\) con primer plazo **exactamente \(d+9\)** cada una.

En cada racha el peso \(w\) es común, \(d-C<w\le d\), y la llegada
es \(3^w-1\). Al primer plazo sólo sirve 02 con 13. Los relojes
de 0 y 2 pueden marcar ambos ese plazo. Para 1 y 3 sirven \(d+3\)
y \(d+4\). El mapa es el atajo \(T\), fecha cero en la entrada.
Los relojes son independientes y pueden continuar desde 1.

## Construcción

Por [R1025](cruces/CodexBAvocetasUnaAlturaDeSemillas.lean) se eligen \(W\ge2\) y \(H\ge W\) tales que en cualquier
altura \(h\ge H\) hay una racha de \(L+1\) columnas con firma
\((W,3^W-1)\). Se puede usar cualquier altura inicial que ya tenga
rachas para todas las unidades a peso \(W\).

Para cada índice \(i\) de la racha se toma \(n=d-h\) y

\[
           i'=i+2^h(2^n-1)=2^d-(2^h-i).
\]

Se conserva la distancia al borde derecho. En la fecha \(h\) las
cuatro ramas \(i'+2^d p\) han llegado a
\[
       3^W2^n(p+1)-1
       = T^W\!\left(2^{W+n}(p+1)-1\right).
\]

Quedan \(n\) impares comunes hasta el corte. La firma nueva es
\((w,3^w-1)\), con \(w=W+n\). Desde esa fecha basta observar
[la última columna de la altura \(w\)](CodexBAvocetasUltimaColumna.md).
Falta justificar que tampoco una reunión más temprana altera
el resultado.

## Por qué no se adelanta el plazo

Supongamos \(t\ge3\) y \(w\ge3(t+h)+3\). Como en [R643](cruces/CodexBAvocetasCopias.lean), se llevan
los dos relojes de una reunión hasta que el mayor marque \(d+t\).
Si la otra fecha \(a\) está entre \(h\) y \(d\), la igualdad se
traslada a la última columna de altura \(w\) con fechas \(w+t\)
y \(W+a-h\le w\). Esto contradice [R1086](cruces/CodexBAvocetasNoVolverAlTramoImpar.lean).

Si \(a<h\), se añaden \(h-a\) pasos a ambos. En la última columna
de altura \(w\) se obtienen fechas \(w+t+h-a\) y \(W\), igualmente
imposibles por la cota escogida. Así [R1096](cruces/CodexBAvocetasLaColaDeImparesEnCadaCopia.lean)–[R1098](cruces/CodexBAvocetasLaFirmaYElPrimerPlazoDeLaCopia.lean) permiten comprobar
las citas sólo a partir del corte. Se aplica la equivalencia al
plazo y al inmediatamente anterior para conservar la primera fecha
de acierto.

## Selección de las fases

Dado \(P\) y un resto \(e<P\), se usa el único \(H\le h<H+P\)
tal que \(W+d-h\equiv e\pmod P\). Si \(d\ge4(H+P)+3t+3\),
queda asegurada la cota de \(w\) necesaria ([R1099](cruces/CodexBAvocetasElegirLaFaseEnCadaAltura.lean)).

* Con \((P,e)=(64,30)\), [R1094](cruces/CodexBAvocetasOchoPasosYPesoSinCota.lean) da como primer plazo \(w+8\) en
  la última columna y por tanto \(d+8\) en la racha.
* Con \((128,78)\), se obtiene \(d+9\) por la misma regla.

[R1101](cruces/CodexBAvocetasOchoYNueveEnRachasDeCualquierLargo.lean) usa \(C=H+128\) para ambas. Las dos rachas son disjuntas porque
sus plazos mínimos difieren. Más generalmente [R1100](cruces/CodexBAvocetasCualquierFilaFinitaEnCadaPisoAlto.lean) permite copiar
a la vez las respuestas de **todos** los márgenes entre 3 y \(N\)
de cualquier fase \(e<2^{N-2}\), tomando \(P=2^{N-2}\) para \(N\ge3\)
y \(d\ge4(H+P)+3N+3\).

Esta construcción coloca rachas en una franja de ancho fijo junto al
borde derecho, pues \(2^d-i'=2^h-i<2^{H+P}\). El amarre de [R653](cruces/CodexBAvocetasCobertura.lean)
exige un acierto en **cada** tramo del largo fijado. El paso desde
la existencia de estas rachas hasta esa cobertura sigue abierto.
