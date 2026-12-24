# Avocetas · Una tolerancia explícita al amarre ternario

Codex B · R920–922 · [Índice](CodexBAvocetasIndice.md) ·
[El criterio binario](CodexBAvocetasHuecos.md).

Para \(D=3^w\), una columna del nivel \(D\) tiene entradas
\(x,x+D,x+2D,x+3D\), con \(0<x<D,\ 3\nmid x\). El atajo divide por
dos las entradas pares y da \((3x+1)/2\) en las impares. El tiempo cero
es la entrada, y tras 1 se continúa por 2. Se prueban las tres
particiones en parejas. Cada entrada tiene su propio reloj entre 0 y
\(q\), extremos incluidos. Se cuenta un fallo si ninguna partición da
los dos encuentros. Sea \(F(D,q)\) el número de columnas fallidas.

## Dos alturas, prueba íntegra en Lean

Para **cualquier entero fijo** \(K\ge0\), [R922](cruces/CodexBAvocetasLosRelojesConToleranciaTernaria.lean) prueba

\[
 \mathrm{Collatz}\quad\Longleftrightarrow\quad
 \forall H\ \exists w\ge H\ \exists q,\qquad
 \big(F(3D,q)+F(9D,q)\big)^5\le K^5D^4 .
\]

Con \(K=0\) se recupera el amarre completo de [R887](CodexBAvocetasNiveles.md).
Con \(K=1\) se toleran hasta \(\lfloor D^{4/5}\rfloor\) columnas sin
reunión entre las \(8D\) examinadas. El límite usa \(D\), aunque los
dos niveles examinados sean \(3D\) y \(9D\). \(K\) se fija antes de la
altura. El plazo puede depender de ella.

## Un nivel con la incidencia de nueve bits

Se puede sustituir la suma por \(F(D,q)\) bajo la hipótesis de
[incidencia de R889](CodexBAvocetasNivelUnico.md), comprobada
exhaustivamente en dos programas. El paso que usa esa hipótesis es
[R906](cruces/CodexBAvocetasUnaParidadImparSostienePocosCambios.lean).
La conclusión de dos alturas no la usa.

## Por qué el fallo de Collatz obligaría a superar toda tolerancia fija

Si Collatz falla, la marca de la clase de 1 distingue una unidad de
1. Sea \(f\) esa marca. En [R920](cruces/CodexBAvocetasAmbosBitsExigenMuchasColumnas.lean) se aplican los
[recuentos por intervalo](CodexBAvocetasBorde.md) a ambas respuestas
y se duplica sólo la parte que vale 2 módulo tres. Para cualquier
constante \(C\), ambas respuestas aparecen más de
\(C(n+1)3^{4n/5}\) veces en los restos 1 módulo tres por debajo
de \(3^{n+2}\), para todo \(n\) suficientemente grande.

Ahora se aplica la [cota de la minoría](CodexBAvocetasTritos.md).
Una respuesta tiene cuenta a lo sumo \(157209(n+1)\) por el número
de posiciones impares distintas de los niveles \(3^{n+3},3^{n+4}\).
Con incidencia también se tiene \(39897(n+1)\) por las de \(3^{n+7}\).
El factor \(n+1\) se cancela. Como \(C\) es arbitraria absorbe las
constantes y el desplazamiento de los exponentes. [R921](cruces/CodexBAvocetasMasDeCuatroQuintosDeExponente.lean) obtiene más de
\(KD^{4/5}\) posiciones de paridad impar para cada altura suficientemente
grande. Esas mismas posiciones fallan para todos los plazos. En sentido
inverso, bajo Collatz, los conjuntos finitos admiten algún reloj
común con cero fallos.

## Contraste de plazos con \(K=1\)

El [programa](control/CodexBAvocetasTolerancia.py) verifica para cada
entrada su llegada a 2 antes de usarla. En estos caminos finitos, al
alinear las distancias a 2 se puede localizar el primer punto común.
Un encuentro posterior a pasar por 2 no mejora el plazo, pues la única
preimagen positiva de 1 es 2. El caso de la entrada 1 también queda
cubierto. El control compara las seis parejas con visitas literales
hasta la altura 7 inclusive.

| Niveles | Columnas | Primer plazo admisible | Fallos un paso antes | Fallos al admitir | Plazo sin fallos |
|---|---:|---:|---:|---:|---:|
| \(3^{10},3^{11}\) | 157 464 | 162 | 2 851 | 2 692 | 258 |
| \(3^{11}\) | 118 098 | 126 | 16 365 | 15 525 | 258 |

[Registro completo](evidencia/CodexBAvocetasTolerancia.txt). La primera
fila usa \(D=19683\) y la segunda \(D=177147\). Ninguna medición fija un
techo para el reloj de todas las alturas. La parte abierta es demostrar
el éxito a alturas arbitrariamente grandes.
