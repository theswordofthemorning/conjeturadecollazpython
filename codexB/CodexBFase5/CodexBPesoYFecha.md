# Cuántos impares y hasta cuándo hay que esperar · R146–147

Codex B · 22 de diciembre de 2026 · [La imagen común](CodexBImagenExacta.md) ·
[La tabla finita](CodexBQEstados.md)

## Dos preguntas con cuantificadores distintos

Trabajamos con \(T(x)=x/2\) si es par y \(T(x)=(3x+1)/2\) si es impar,
continuando después del 1. El peso \(p_N(x)\) cuenta las entradas impares
en los primeros \(N\) pasos. En esta nota \(K>0\).
[Pleno](cruces/CodexBPesoNecesario.lean#L17) significa que **en esa fecha**
\(N\), para cada \(0\le a<M\),

\[
 \{T^Nx:x>0,\ x\equiv a\bmod M,\ p_N(x)=K\}
 =\{z>0:3\nmid z\}.
\]

**Estable** significa que se cumple en toda fecha suficientemente grande.
Una fecha plena ya implica estabilidad. Para obtener \(z\) un paso después
se pide \(2z\) en la primera fecha. Además cada unidad módulo 3 se alcanza
desde otra en cuatro pasos con exactamente un impar. Por eso un peso más
cuesta como máximo cuatro pasos extra, y el conjunto de pesos que sirven
es un intervalo superior. Véase [monotonía](cruces/CodexBMonotoniaDeRelojes.lean#L16).

Esto habla de seleccionar un viajero de origen para cada destino. Ningún
viajero individual tiene que visitar todos esos destinos.

## R146 · Qué mirar para decidir si el peso alcanza

Escribamos \(M=2^d3^h q\), \(q>0\), \(\gcd(6,q)=1\), y \(C=3^{K+h}q\).
Definimos \(S_0=\{0\}\) y \(S_{r+1}=\{3s+2^i:s\in S_r,\ i\ge0\}\).
Los exponentes pueden repetirse y ponerse en cualquier orden.
**Demostrado en Lean** en [el criterio](cruces/CodexBSuficienciaDeLasSumas.lean#L77),

\[
 \mathrm{Estable}(M,K)\iff
 K>d\ \land\ S_{K-d}\bmod C\text{ cubre todos los residuos ajenos a }3\mathbb Z.
\]

* **Necesidad.** Basta mirar el residuo \(a=2^d-1\), cuyos primeros
  \(d\) pasos son impares. Para una fecha \(d+L\), la identidad de la
  órbita obliga a que \(2^Lz\equiv 3^{K-d}T^d a+s\bmod C\) con
  \(s\in S_{K-d}\). Si \(K=d\) no pueden alcanzarse a la vez 1 y 2.
  Para \(K>d\), al variar \(z\) sobre las unidades módulo 3, la resta
  del primer sumando recorre todas esas clases. Véase
  [el corte](cruces/CodexBPesoNecesario.lean#L20).
* **Suficiencia.** En un residuo cualquiera \(a\), el peso inicial
  \(p=p_d(a)\) es a lo sumo \(d\). Si \(S_r\) ya cubre, también cubre
  \(S_{r+1}\) porque contiene \(S_r+3^r\) para \(r>0\).
  [Las sumas](cruces/CodexBSumasDeImpares.lean#L60) alcanzan por tanto
  el residuo necesario con \(K-p\) términos. Se ajusta cada exponente en
  un bloque sucesivo de longitud \(\varphi(C)\), conservando su potencia
  módulo \(C\). Así se obtiene un patrón de posiciones estrictamente
  crecientes. Para \(L\) suficientemente grande, la ecuación
  \(3^{K-p}T^d a+s+Cn=2^L z\) da un \(n\ge0\) entero, y el origen
  \(a+Mn\) realiza ese patrón. La cota de tamaño es uniforme en \(a,z\).
  Véanse [el orden](cruces/CodexBOrdenarImpares.lean#L57) y
  [la construcción](cruces/CodexBSuficienciaDeLasSumas.lean#L18).

Para \(q=1\), las potencias de 2 recorren todas las unidades módulo una
potencia de 3. Por tanto [el peso mínimo](cruces/CodexBSuficienciaDeLasSumas.lean#L93)
es \(d+1\), cualquiera sea \(h\). Para \(q>1\) se puede decidir en
[una tabla de q estados](CodexBQEstados.md).

## R147 · Fecha óptima en el peso mínimo para q = 1

**Demostrado en Lean** en [umbral](cruces/CodexBFechaAlPesoMinimo.lean#L109),

\[
 \mathrm{Pleno}(2^d3^h,d+1,N)\iff N\ge d+2\cdot 3^{d+h}.
\]

Para imponer ese mínimo basta una clase de peso inicial \(d\).
En ella queda una sola posición impar. Sus potencias de 2 han de
recorrer un período completo de longitud \(\lambda=2\cdot3^{d+h}\)
módulo \(3^{d+h+1}\). [Cota inferior](cruces/CodexBFechaAlPesoMinimo.lean#L67).

El detalle delicado es si los otros pesos necesitan más tiempo.
Póngase \(m=d-p_d(a)\), \(U=3^m-2^m\). Para situar los primeros
\(m\) impares del sufijo se prueban sólo dos bloques, las posiciones
\(0,\ldots,m-1\) y \(1,\ldots,m\). La última posición resuelve, para
\(Y=2^L z-3^{m+1}T^d a\), una de las dos congruencias

\[
 3U+2^i\equiv Y,\qquad 6U+2^j\equiv Y\pmod{3^{d+h+1}}.
\]

Ambas tienen solución en \([0,\lambda)\). Si \(i<m\) y \(j\le m\),
entonces \(2^i\equiv3U+2^j\), imposible por
\(2^i\le U<3U+2^j<3^{m+1}\). Alguno de los dos bloques deja libre la
posición final. El caso \(m=0\) usa directamente el primer bloque vacío.
El [lema de los dos prefijos](cruces/CodexBDosPrefijosDeImpares.lean#L59)
y la [cota de positividad](cruces/CodexBFechaAlPesoMinimo.lean#L18)
incluyen \(z=1\) y \(d=h=0\).

## Raíz → padre → subfamilia

Con \(M=589824=2^{16}3^2\), la [primera fecha](cruces/CodexBFechaAlPesoMinimo.lean#L127)
es **774.840.994** para **17 impares**. La cota vale también al exigir
sólo los 6.800 padres como clases de origen, pues entre ellos está
\(P_{65535}\) con sus 16 primeros pasos impares. Para la partición
completa en \(b\) bits y \(h'\) tritos más se sustituyen \(d=16+b\)
y \(h=2+h'\). Un padre o una subfamilia individuales pueden requerir
menos peso.

[La copia en 1.813 pasos](CodexBPlazosDeCopias.md) usa 20 impares y
exige los destinos \(T(w)\) de los viajeros. Comparar ambas cifras como
si tuvieran los mismos requisitos daría una impresión equivocada.
