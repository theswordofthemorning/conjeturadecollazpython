# Avocetas · El mayor intervalo que cierra en cada fecha

Codex B · R1465–1469 · [Salidas de la base](CodexBAvocetasSalidasDelIntervalo.md).

En el atajo \(T\) sobre positivos, definimos
\[
 J_d=\max\{L\ge0:\{T^k n:1\le n\le L,\ 0\le k<d\}
                \text{ contiene todas las visitas futuras}\}.
\]
Se permite \(L=0\) para el conjunto vacío. No se exige que los
extremos menores que \(J_d\) también pasen el test. Añadir un nuevo
origen puede acortar mucho los caminos y cerrar antes el mapa.

**Para \(d\ge4\), se tiene \(J_d\le 2^d-2\).** La búsqueda del máximo
es finita sin necesidad de suponer que las órbitas repiten.

## Lo que impide cerrar a todos los extremos altos

1. Para cada \(n\), \(2^d(T^dn+1)\le3^d(n+1)\). Si
   \(n+1=2^a b\), los \(a\) pasos iniciales son impares y
   \(T^a n+1=3^a b\). En ese corte no hay socio menor en plazo,
   puesto que alcanza el máximo ([R1465](cruces/CodexBAvocetasLasPrimerasImagenesMaximas.lean)).
2. Si \(a\ge2\), tampoco lo hay al paso siguiente ([R1466](cruces/CodexBAvocetasUnaDivisionDespuesDeLaRacha.lean)). Para
   \(b\) par se prolonga la racha. Para \(b\) impar el paso es una
   división, su salida sigue siendo al menos \(n\) y tiene resto
   uno módulo tres. Su única preimagen es el propio valor precedente.
3. Si \(L+1\ge 2^d\), se toma
   \[
     A=2^{d-1},\quad b=\lfloor(L+1)/A\rfloor,\quad n=Ab-1.
   \]
   Como \(b\ge2\), se cumple \(2(L+1)<3(n+1)\). Por tanto
   \(n\le L<Tn\). Ahora \(Tn+1=2^{d-2}(3b)\) y, por el segundo punto,
   \(Tn\) gana en \(d-1\). Por R1462 el origen \(n\) da un valor nuevo
   en el paso \(d\). Queda prohibido el cierre ([R1467](cruces/CodexBAvocetasLaColumnaQueImpideCerrar.lean)).

Para fechas menores que cuatro se puede buscar en \(0\le L<16\)
por monotonía temporal. [R1468](cruces/CodexBAvocetasElMayorExtremoQueCierra.lean) construye el máximo para cada fecha y
demuestra que \(J_d\) es no decreciente.

## Qué decidiría su crecimiento

Por [R1469](cruces/CodexBAvocetasLaFugaYElMayorCierre.lean), si escapa algún \(n\), entonces \(J_d<n\) para todo \(d\).
Y si ninguna órbita escapa, cada intervalo finito termina cerrando, de
modo que \(J_d\to\infty\). Se obtiene una prueba de Collatz exactamente
si hay \(J_d\) arbitrariamente grandes que además pasan la prueba de
la copia en el plazo igual al cardinal del mapa, como en
[una vuelta](CodexBAvocetasUnaVuelta.md). La primera afirmación sola
deja abierta la existencia de otros ciclos.

La cota es un techo **por fecha**. No garantiza que en alguna fecha
se alcance una escala prefijada.
