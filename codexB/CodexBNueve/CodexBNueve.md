# Codex B · Nueve visitantes en un paso del origen

[Manuscrito VI de Steeven Frosio Roncalli, versión 1.7](https://doi.org/10.5281/zenodo.25445469)
· [Enteros de las 28 columnas](CodexBColumnas9.csv)
· [Los 252 testigos](CodexBTestigos9.csv)
· [Registro de Lean](CodexBLean9.txt)

## 1. Resultado nuevo en el árbol de Omar

Raíz → los cinco padres de peso 16, \(x=P_r(t)=r+589824t\),
\(t\ge0\) → subfamilias a b tritos de t. Usar \(T(x)=x/2\) en par,
\((3x+1)/2\) en impar, también tras 1. Se piden nueve \(0<y_f<x\),
uno por cada resto \(f\bmod9\), todos 3 módulo 4, y un mismo destino
\(T^Jx=T^{d_f}y_f\). Cada reloj satisface \(2\le d_f\le L\).

Aquí se prescribe **J**, durante los impares iniciales. Para cada
padre, el menor L que sirve a algún x y todos los restos que lo
consiguen son los de la tabla. La condición de columna es
\(t\bmod3^b\). Cuando J supera 16 se añaden \(J-16\) bits de t para
que \(2^J\mid x+1\). Hasta J=16 bastan los tritos indicados.

J | Padre | L mínimo | b | Restos de t
---|---:|---:|---:|---
0 | 524287 | 17 | 11 | 48796, 53413, 143647, 158227, 165679, 167317
0 | 327679 | 22 | 14 | 351850, 3118405, 3728578
0 | 65535, 262143, 458751 | imposible | | Son múltiplos de tres
≥1 | 524287 | J+17 | 11 | 48796, 53413, 143647, 158227, 165679, 167317
≥1 | 327679 | J+19 | 12 | 149333, 160268
≥1 | 458751 | J+19 | 12 | 331858, 342793
≥1 | 262143 | J+22 | 14 | **19069, 2785624, 3395797**
≥1 | 65535 | J+25 | 16 | 4174029, 7972848, 12353409, 26140257, 34190604, 38304351

**Demostrado en Lean.** Las 28 filas individuales de
[CodexBTabla9.lean](CodexBTabla9.lean) funcionan para todo entero de
la columna y permiten prolongar ambos relojes el mismo número de
pasos, incluso después de terminada la racha. En el padre 262143,
la primera reunión con cualquier menor es **exactamente en 1**
para esas tres subfamilias, porque a un múltiplo de tres sólo se
llega duplicando hacia atrás. Lo mismo vale para los otros dos
padres múltiplos de tres, 11 columnas en total.
Los [lemas generales](CodexBNueve.lean) certifican las progresiones
de testigos. La minimalidad de L y la exhaustividad de las listas
combinan prueba escrita y dos recuentos externos.

Los nueve visitantes simultáneos exigen más que la retirada del
laboratorio. Basta uno para esa retirada. Estas columnas pueden
estar ya descontadas por los pases directos. No se añade su medida
al porcentaje de ninguna unión. Los 16 tritos de t en 65535 superan
los 14 del corte principal.

## 2. Qué se tomó del manuscrito

La copia del HP está en `ESTUDIO_B/papers/zenodo`, registro
25445469. La definición 2.1 y el apartado 2.3 dejan libre J y acotan
los nueve relojes de los visitantes. Las reglas inmediatas del apartado 3
dejan cinco clases de origen, las de resto \(1,3,6,7,0\bmod9\)
que además son 3 módulo 4. La [lista de 6800 padres](../../depuracion/zorro20261213/padres_tres_20261215.txt)
tiene exactamente 1360 en cada una. Esta coincidencia coloca al
laboratorio dentro de esas cinco clases, sin cubrirlas enteras.

**Reproducción independiente del teorema 6.1**. Sin exigir todavía
menores, se parte de las nueve progresiones de imagen a dos pasos,
cada una de paso 81. En cada paso se dividen en par e impar, y se
levantan módulo \(3^{12}\). Hasta nueve no hay destino común. Hasta
diez se obtiene \(Z\equiv8180\bmod59049\). Al invertir desde estos
destinos, la séptima rama exige un único testigo
\(y_7=(256Z-5)/9\). Se comprueban también las otras ocho ramas en
las fechas de la tabla 4 del manuscrito. Pueden elegirse con
\(y_f\le y_7\) en toda la progresión. Para ello se comprueban el
valor inicial, la pendiente y el peso que conserva el residuo.

La condición de tamaño a diez es \(256Z-5<9x\). Obliga a una
bajada fuerte. Por debajo de 234769 basta revisar desde 232676 y
sólo cabe el destino 8180. El primero es 234768 y llega a 8180
en 73 pasos. [Comprobación](CodexBCertificados.py) ·
[Registro](CodexBControl9.txt). El manuscrito también estudia el
componente de 1 y la densidad con J libre. Aquí no se da por
probado un descenso para todos los enteros.

## 3. Por qué el desplazamiento deja de crecer

Si \(w_J(x)=J\), todo menor que llega a \(T^Jx\) tarda más de J
pasos, por \(T^d y+1\le(3/2)^d(y+1)\). Escribir \(d=J+q\).
Con k entradas pares y p impares del visitante,
[el margen de Astra](../../depuracion/fase4_20261218/lean/ColaDeCima.lean)
implica
\[
                 2^q 3^k(x+1)\le3^q(y+2^k).
\]
Una palabra con \(3^p>2^q3^J\) garantiza \(y<x\) pues
\(3^p(y+1)\le2^{J+q}(T^J x+1)=2^q3^J(x+1)\).
La igualdad de pendientes fuerza \(q=k=0\). Si se pierde en
pendiente, el posible x cumple
\[
 x\le\frac{3^p(2^k-1)-2^q3^J}{2^q3^J-3^p}.
\]
Para \(J=0,\ldots,5\) y \(1\le q\le25\) el máximo entero es 3012,
menor que todos los orígenes de los cinco padres. Con \(q=1\)
sólo quedaría una ruta de puros impares, que exigiría \(3\mid x+1\).
Ninguno de los cinco cumple esa condición.

**Demostrado en Lean**. [CodexBCinco.cinco](../CodexBImpares/CodexBCinco.lean)
reduce toda reunión con \(q\le27\) y \(J\ge5\) de esta racha
a \(J=5\), preservando el mismo y y el mismo q. Su demostración usa
[la primera llegada a 1 por el mapa reflejado](../CodexBImpares/CodexBImpares.md).
Como se exhiben soluciones con \(q\le25\), para la minimalidad
basta revisar J hasta 5. Para \(J>16\) cada columna admite los
bits adicionales por el teorema chino de los restos.

## 4. Dos cálculos de las columnas mínimas

**[Recorrido directo](CodexBNueve.cpp).** Para \(y_0<2^d\) con
\(y_0\equiv3\bmod4\) calcular \(z=T^d y_0\) y p. Se exige la ventaja
anterior y \(3^J\mid z+1\). Para \(y=y_0+2^d c\), el origen
correspondiente es
\[
      x=2^J\left((z+1)/3^J+3^{p-J}c\right)-1 .
\]
Se tiene \(0<z<3^p\), comprobado en el recorrido. Los \(c=0,\ldots,8\)
dan las nueve clases de visitante y fijan x módulo \(3^{p-J+2}\).
La restricción binaria pertenece al origen. Todo x positivo con
ambas congruencias tiene parámetro \(c\ge0\). El orden de tritos de
menor a mayor convierte cada clase en un intervalo. En cada parte
del barrido se toma el menor q por rama y luego el máximo de esos
nueve valores.

**[Recorrido por el mapa F](CodexBNueveF.cpp).** Se fijan las
paridades de las primeras q entradas de y, empezando en 11.
La fórmula \(2^q T^q y=3^a y+C\) da el único \(y_0<2^q\)
correspondiente. Con k pares en los J pasos finales, por
[CodexBReflejo.vuelta y dentro](../CodexBPrincipia/CodexBReflejo.lean)
la llegada es equivalente a
\[
       T^q y+M=3^k(x+1),\qquad F^J M=1
           \quad\text{con k pares},\qquad
       F(u)=u/2\text{ o }(3u-1)/2.
\]
Se construye hacia atrás desde 1. Con la ventaja
\(3^{a-k}>2^q\) y \(3^k\mid T^q y_0+M\) se tiene
\(x=x_0+3^{a-k}c\) para \(y=y_0+2^q c\). El representante x queda
entre 0 y \(3^{a-k}-1\) porque \(1\le M\le2^k\).
Se agrupa por tritos del representante. Cada grupo combina los
visitantes propios con las clases que lo contienen. Una solución
usa alguna clase de exponente máximo entre los nueve testigos.
Por tanto basta revisar las nueve elevaciones de cada grupo.

Los dos cálculos concuerdan en los 104 registros de J=0 a 5.
Las 19 filas de J=1 se repiten con los mismos restos y q para
J=2 a 5. A J=0 se obtienen las otras nueve. El cálculo de testigos
invierte desde cada destino concreto y vuelve a avanzar sobre la
progresión. [Huellas](CodexBHuellas9.txt). El [generador de Lean](CodexBGenerar9.py)
sólo traduce esos datos. El núcleo verifica el enunciado general
en cada una de las 28 filas.

## 5. Por qué conservar el quinto paso

Hay dos ejemplos de igualdad por primera vez en el paso cinco
**con el visitante y el desplazamiento fijados**. Ambos usan
\(y=y_0+2^{41}v\), \(t=t_0+3^{14}v\), \(v\ge0\), y \(d=J+25\).

Padre | t₀ | y₀
---:|---:|---:
524287 | 32521 | 14952300543
458751 | 1671467 | 768475922431

[CodexBCincoJusta.lean](CodexBCincoJusta.lean) acredita para cada v
el encuentro a relojes 5 y 30, y la desigualdad para J menor que 5
y reloj \(25+J\) del mismo visitante. Una afirmación sobre el mínimo
entre todos los visitantes requiere un argumento adicional.

## 6. Repetición en el HP

```bash
c="$lab/codexB/CodexBNueve"
bash "$c/CodexBRepetir9.sh" "$lab" "$w/nueve"
bash "$c/CodexBFormal9.sh" "$lab" ~/trabajoB/mathlib
```
