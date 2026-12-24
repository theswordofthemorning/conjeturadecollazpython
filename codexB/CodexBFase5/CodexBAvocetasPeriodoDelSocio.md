# Avocetas · El período para encontrar un socio menor

Codex B · R1398–1409 · [Árbol](CodexBAvocetasArbolDeRecords.md)
· [El borde de los récords](CodexBAvocetasBordeAritmetico.md).

Usamos \(T(x)=x/2\) en pares y \((3x+1)/2\) en impares. Sobre los
naturales, sea \(V_d(n)\) la ausencia de un socio menor para el destino
exacto del corte. Esto significa
\[
 V_d(n)\quad\Longleftrightarrow\quad
 \forall k\le d,\ \forall x<n,\quad T^k x\ne T^d n .
\]
Se admiten fechas cero. La pregunta por una reunión sin plazo es distinta.

## Un intervalo inicial explícito

Sea \(q_d\) el factor de [R1391](CodexBAvocetasBordeAritmetico.md).
Usamos ahora también el otro lado de las potencias. Sea \(t_d\) el
menor entero positivo que satisface
\[
 (t_d+1)2^j\le t_d 3^r
 \quad\text{para todo } j\le d,\ r\ge0 \text{ con } 2^j<3^r.
\]
En cada \(j\) basta comparar con la primera potencia de tres sobre
\(2^j\). Si es \(c\), se incorpora el cociente
\(\lfloor(c-1)/(c-2^j)\rfloor\) al máximo ([R1402](cruces/CodexBAvocetasElCocientePorEncimaDeLaPotenciaDeDos.lean) y [R1404](cruces/CodexBAvocetasElFactorMinimoPorLaDerecha.lean)).

Definimos el margen
\[
 L_d=\max\left\{\lfloor q_dd/3\rfloor,\
         \lfloor t_d\max(d-3,0)/3\rfloor\right\}.
\]
**Para todo \(n>L_d\), \(V_d(n)\) equivale a que el resto
\(n\bmod 2^d\) sea elegido.** Por tanto, para dos naturales mayores
que \(L_d\) que difieran en un múltiplo de \(2^d\), la respuesta
es la misma ([R1405](cruces/CodexBAvocetasLasExcepcionesDeUnPeriodoExacto.lean)). Esto no afirma que el período sea mínimo.
Con la [cota de Rhin](CodexBAvocetasRhin.md), externa a Lean,
se tiene \(3L_d\le d^{15}\) ([R1406](cruces/CodexBAvocetasElOtroLadoDeLaCotaDeRhin.lean) y [R1407](cruces/CodexBAvocetasUnMargenPolinomicoParaElPeriodo.lean)). La fórmula exacta no
requiere dicha cota.

## Por qué basta comparar dos factores

El sentido \(V_d(n)\Rightarrow n\) elegido por encima del primer borde
estaba en [R1390](cruces/CodexBAvocetasLaZonaDondeVencerExigeSerElegida.lean). Para el recíproco falta controlar el sumando afín
de un posible rival \(x<n\) con \(T^k x=T^d n\). Sus prefijos
pueden no ser firmes.

En cualquier trayectoria de \(k\) pasos hay un sufijo de \(j\) pasos
desde \(z\), con \(u=w_j(z)\) impares, para el que
\[
  2^j\le3^u,\qquad
  2^j\cdot 3\,T^k x\le 3^u(3x+w_k(x)).
\]
Se empieza con el sufijo vacío. Al añadir un paso se conserva
el sufijo alargado si su multiplicador sigue valiendo al menos uno.
Si baja de uno, se vuelve al vacío. La cota de coste se conserva
en ambas operaciones, y el sufijo de longitud completa parte de
\(x\) ([R1400](cruces/CodexBAvocetasElSufijoQuePagaElSumando.lean)).

Si \(n\) está elegido, el multiplicador del sufijo es estrictamente
menor que \(3^{w_d(n)}/2^d\). El empate obligaría a \(j=k=d\),
el mismo peso y un origen menor que el elegido ([R1401](cruces/CodexBAvocetasTodoSufijoDeUnSocioMenorPierde.lean)).
Con \(A=2^d3^u,\ C=2^j3^{w_d(n)}\) se tiene
\[
  (t_d+1)A\le t_d C,\qquad 3Cn\le A(3x+w_k(x)).
\]
En consecuencia \(3n\le t_d\max(w_k(x)-3,0)\), pues \(x\le n-1\)
([R1403](cruces/CodexBAvocetasDondeUnIndiceElegidoNoPuedePerder.lean)). Esto prueba el segundo borde.

## Cómo se suprimen las excepciones

Si \(V_d\) coincide con la elección para todos los enteros mayores
que uno y \(L_{d+1}<m_d\), la coincidencia se prolonga un piso.
En efecto, ambas condiciones se heredan al acortar el plazo. En
ambos casos el entero es al menos \(m_d\), el primer índice elegido
del piso anterior, y ya se puede aplicar [R1405](cruces/CodexBAvocetasLasExcepcionesDeUnPeriodoExacto.lean). También se pueden
saltar pisos usando monotonía ([R1408](cruces/CodexBAvocetasLaUnicaExcepcionEnElPeriodo.lean)).

Desde el plazo 2, **el 1 sí es excepcional**. No tiene socio menor,
pero deja de ser elegido. Si hay coincidencia por encima de 1, su
primera copia \(1+2^d\) sí tiene socio menor ([R1409](cruces/CodexBAvocetasElUnoYLaPrimeraCopia.lean)).

## Base comprobada en el núcleo de Lean

[R1398](cruces/CodexBAvocetasUnaPruebaDeDescensoAntesDelCorte.lean) y [R1399](cruces/CodexBAvocetasLaBaseHastaElPisoOchentaYUno.lean) verifican que todo \(2\le n\le2349\) baja de \(n\)
en los primeros 81 pasos. Esto prueba el intervalo base para el
borde aritmético. Por sí sola bastaría la siguiente desigualdad
para cada \(d\ge81\) para concluir Collatz.
\[
  B_{d+1}<m_d,\qquad B_j=\lfloor q_jj/3\rfloor .
\]
Sigue abierta la prueba a todas las alturas. Para la base de Collatz
se usa sólo el borde izquierdo \(B_j\). El margen mayor \(L_j\)
se necesita para las dos direcciones del criterio de periodicidad.
