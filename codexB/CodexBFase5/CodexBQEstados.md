# Una tabla de q estados que decide el umbral · R148–149

Codex B · 22 de diciembre de 2026 · [Definiciones y peso](CodexBPesoYFecha.md) ·
[Lectura de un destino y módulo 73](CodexBCincoAusencias.md)

## R148 · Una reducción finita exacta

Se fijan \(M=2^d3^h q\), \(q>0\) coprimo con 6, y un peso \(K>0\).
Se pregunta si, a toda fecha suficientemente grande, desde **cada**
residuo se puede alcanzar **cada** destino ajeno a \(3\mathbb Z\) con
exactamente \(K\) pasos impares. El origen puede depender de la fecha,
el residuo y el destino.

Pónganse \(v=v_3(\varphi(q))\), \(k=\min(K+h-1,v)\) y \(H=3^{k+1}\).
Con \(S_0=\{0\}\), \(S_{r+1}=3S_r+\{2^i:i\ge0\}\), sea

\[
 R_r(k,q)=\{A\bmod q:A\in S_r,\ A\equiv1\bmod H\}.
\]

**Demostrado en Lean** en [decide_peso](cruces/CodexBRecortarLosTritos.lean#L66).
La respuesta es sí exactamente cuando

\[
             K>d \quad\text{y}\quad R_{K-d}(k,q)=\{0,\ldots,q-1\}.
\]

Hay \(q\) residuos posibles. Cada capa de la tabla es un **subconjunto**
de esos residuos. Esto distingue el número de residuos de la cantidad
de subconjuntos que se podrían escribir.

### Por qué se puede tirar casi todo el módulo

1. El [criterio de las sumas](CodexBPesoYFecha.md) pide todas las
   unidades módulo 3 en el módulo \(3^{K+h}q\). Para cada sección
   ternaria unitaria \(a\), multiplicar todos los sumandos por \(2^j\)
   la lleva a la sección \(2^j a\). En módulo \(q\) se trata de una
   permutación. Las secciones se alcanzan mutuamente y por tanto tienen
   el mismo tamaño. Una sola sección, la del 1, decide la cobertura.
   [Normalización](cruces/CodexBEstadosDelResto.lean#L40).
2. Si el exponente ternario supera \(v+1\), se puede reajustar el
   último exponente binario de cualquier suma de peso positivo para
   levantarla a la precisión exigida sin tocar el residuo módulo \(q\).
   Los dos relojes que hay que conciliar tienen períodos \(2·3^{K+h-1}\)
   y \(\varphi(q)\). Su máximo común divisor divide \(2·3^v\). Basta
   el teorema chino de los restos con módulos no necesariamente
   coprimos. [Recorte](cruces/CodexBRecortarLosTritos.lean#L39).
3. \(R_1\) contiene los \(2^i\bmod q\) con \(2^i\equiv1\bmod H\).
   Para pasar de una capa a la siguiente se aplican a cada \(y\)
   todas las transformaciones
   \[
    y\longmapsto 3·2^j y+2^i\bmod q,\qquad 3·2^j+2^i\equiv1\bmod H.
   \]
   Bastan \(j<2·3^k\) e \(i<\varphi(Hq)\). La [regla de transición](cruces/CodexBTablaDelResto.lean#L37)
   prueba ambas direcciones.
4. **A precisión fija**, el cardinal de las capas aumenta estrictamente
   hasta llegar a \(q\). Si se estancara, prefijar un término de
   exponente 0 daría una biyección entre las secciones de \(a\) y
   \(a+3^r\) en dos capas sucesivas. Prefijar un término de exponente 1
   permite el mismo destino desde \(a-3^r\). Esto fuerza el traslado
   por \(3^r\) entre secciones de una misma capa. Al reiterar en bloques
   de longitud \(H\), la sección vuelve a la de partida y recorre todos
   los residuos módulo \(q\). [Crecimiento](cruces/CodexBCrecimientoDelResto.lean#L73).
   La inclusión de una capa en la siguiente no se presupone.

En particular [hay un umbral único](cruces/CodexBMonotoniaDeRelojes.lean#L67)
\(d<K_0\le d+q\). Para cada \(K\) se usa su propio \(k\).
Si \(d+h\ge v\), la tabla a precisión \(v\) sirve para **todos** los
pesos admisibles de esa partición, aunque se sigan añadiendo bits y
tritos. El coste de construir la tabla depende de \(q\), que puede ser
grande.

## R149 · En el laboratorio

Raíz → todos los padres → subfamilia \(P_a(c+qn)\), sin añadir bits
ni tritos y distinguiendo el índice módulo \(q\). Para la partición
completa de los naturales el módulo es \(589824q\). La prueba de
necesidad usa \(P_{65535}(qn)\), que es una de las subfamilias, de
modo que el mismo umbral vale para la exigencia común a los 6.800 padres.

**Recuento exacto** con [el programa](control/CodexBQEstados.py) y
[su salida](evidencia/CodexBQEstados.txt). Los cardinales se leen desde
peso 17 hasta el primer peso que cubre.

| \(q\) | Cardinales sucesivos | Peso mínimo común |
|---:|---|---:|
| 1 | 1 | 17 |
| 5 | 2, 5 | 18 |
| 7 | 1, 5, 7 | 19 |
| 13 | 2, 11, 13 | 19 |
| 17 | 4, 16, 17 | 19 |
| 19 | 1, 10, 19 | 19 |
| 35 | 2, 19, 35 | 19 |
| 73 | 1, 16, 72, 73 | 20 |
| 163 | 1, 108, 163 | 19 |

Para \(q=163,d=0\), el peso mínimo pasa de 2 a 3 al cambiar \(h=1\)
por \(h=2\). Por eso no se debe suponer que los tritos son irrelevantes
antes de la estabilización.

El contraste reconstruye las sumas en todo el anillo antes de
normalizar y sin recortar tritos. Compara los **conjuntos completos**
para \(1\le q\le53\) coprimo con 6 y \(k=0,1,2,3\), en 72 pares y
180 capas. La comprobación numérica del programa y el teorema general
de Lean son verificaciones distintas.

```bash
python3 -IB control/CodexBQEstados.py
python3 -IB control/CodexBQEstados.py 589824 43057152
python3 -IB control/CodexBQEstados.py --factores 1000000000 1000000000 163
```

La información que se ha vuelto finita es la capacidad de **elegir**
orígenes de cada clase para cumplir una cita. Para el destino de un
origen **ya dado**, esta tabla sola no decide si existe una fecha en
la que se reúna con 1.
