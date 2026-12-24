# Avocetas · Rotar y contar palabras de paridad

Codex B · R1296–1303 · [Cuatro pisos](CodexBAvocetasCuatroPisos.md)
· [Distancias de copias](CodexBAvocetasDistancias.md).

Tomamos \(0\le i<2^d\). Sea \(r_n\) el número de impares en las
primeras \(n\) entradas de la trayectoria de \(i\) por el atajo
\(T\), que divide por dos en pares y aplica \((3x+1)/2\) en
impares. \(r_0=0,\ w=r_d,\ y=T^d i\). Llamamos firme a la palabra
con \(2^n\le3^{r_n}\) para **todos** los prefijos \(0\le n\le d\).
Esto compara los multiplicadores de la parte lineal. Las cantidades
se cuentan sobre índices, con todas sus multiplicidades.

## Cuántas hay

Si \(2^d\le3^w\), hay al menos \(\binom dw/(d+1)\) índices firmes
de peso \(w\).

* Para cortar en \(d=j+k\) guardamos
  \((i\bmod2^j,T^ji\bmod2^k)\). Dos índices con la misma pareja
  tienen iguales partes bajas. El multiplicador de las partes altas
  es \(3^{r_j}\), coprimo con \(2^k\). Por tanto también coinciden
  sus partes altas. Hay tantas parejas posibles como entradas. Se
  puede reunir cualquier par y se suman los pesos ([R1296](cruces/CodexBAvocetasSepararDosPalabrasDeParidades.lean) y [R1297](cruces/CodexBAvocetasUnirDosPalabrasDeParidades.lean)).
* Cada índice en \(d\) tiene dos levantamientos en \(d+1\), uno
  para cada paridad final. El triángulo de Pascal da \(\binom dw\)
  índices de peso \(w\) ([R1298](cruces/CodexBAvocetasLasDosContribucionesAUnPeso.lean) y [R1299](cruces/CodexBAvocetasCuantasPalabrasTienenCadaPeso.lean)).
* Elegimos \(j\) donde \(3^{r_j}/2^j\) es mínimo. Empezamos por las
  últimas \(k\) paridades y terminamos por las primeras \(j\).
  Hasta el final del primer tramo el multiplicador es el cociente
  de un valor posterior por el mínimo. Pasado ese punto es el
  multiplicador total por el cociente de un valor anterior por el
  mínimo. En ambos casos es al menos uno ([R1300](cruces/CodexBAvocetasElMenorCocienteDeUnRecorrido.lean) y [R1301](cruces/CodexBAvocetasEmpezarDespuesDelMinimo.lean)).
* Para deshacer la rotación basta conocer \(j\) entre 0 y \(d\).
  La cota resulta contando las posibles parejas de corte e índice
  firme ([R1302](cruces/CodexBAvocetasCuantasPalabrasNuncaPierden.lean)). Se permite el corte redundante en los extremos.

## Cuántas caben cerca de un récord

El prefijo firme asegura \(T^n(i+3\cdot2^d)\ge2^d\) para \(n\le d\),
por la identidad afín y su término constante no negativo. Si \(w>0\),
el [centro](CodexBAvocetasDistancias.md)
\(\lfloor2^dy/3^w\rfloor\) está entre \(i\) e \(i+w-1\). Para
cada salida caben a lo sumo \(w\) copias firmes.

Entre las firmes, las de máximo \(P\le2^L3^w\) son a lo sumo
\(w R_{d+2L}\) por [R1295](CodexBAvocetasCuatroPisos.md) y [R1303](cruces/CodexBAvocetasLaVentanaDeUnaPalabraFirme.lean).
Para que esto dé muchos récords hay que acotar por separado las
firmes de máximo mayor.
