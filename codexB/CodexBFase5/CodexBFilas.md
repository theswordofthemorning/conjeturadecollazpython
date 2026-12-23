# Vicuñas y Ratón · Un árbol de reuniones con dos señales distintas

[Inicio](README.md) · [Las tres preguntas de Omar](../../fase5.md#las-tres-preguntas) ·
[Primera visita y V](CodexBVisitas.md) · [Cuántas ramas salen de un origen](CodexBGrado.md)

**Resultado demostrado en Lean.** En cada clase de reunión, las
comparaciones que siguen forman un árbol al quitar los lazos. La raíz
es el menor entero de esa clase. Aparecen exactamente dos posibilidades.

| Destino de la clase | En qué comparación aparece la raíz como extremo mayor | Veces que aparece como extremo menor |
|---|---|---|
| Un ciclo | Una vez, empatada consigo misma | Finitas, contando el lazo |
| Una trayectoria que escapa | En ninguna | Infinitas |

Cada otro nodo aparece una vez como mayor y un número finito de veces
como menor. En la clase del 1, el lazo está en la fila 1. Una segunda
clase obligaría a otro lazo o a la ausencia permanente de un entero
concreto en la columna de los mayores.

## Cómo se obtiene una fila

Trabajamos en positivos. \(T\) divide el par por dos y lleva el impar a
\((3x+1)/2\), aun después de 1. Dos enteros tienen la misma identidad
si \(T^i x=T^j y\) en alguna pareja de fechas libres. Equivale a la
relación clásica de [fase 2](../../depuracion/raton20261212/IgualdadIdentitaria.lean).
Escribir
\[
 o(s)=\min\{a>0:\exists k\ge0,\ T^k a=s\}.
\]
Se incluye la fecha cero. Este mínimo es la función `owner` del
[suplemento de fase 4](../CodexBPaperF4/CodexBSupplementF4.zip),
módulo `CodexBIdentidad`. Puede ser mayor que el mínimo de la clase.

Usamos filas \(n=3k+1\), con \(k\ge0\), y nodos
\(x\in\mathcal O=\{6j+1,6j+3:j\ge0\}\). El conjunto de nodos retiene
todos los posibles mínimos de clase. Un par ya tiene a su mitad y un
impar de resto 2 módulo 3 tiene al menor \((2x-1)/3\).
Las filas pares son exactamente las V clásicas. En una fila impar
se compara el propio inicio con los que llegan desde atrás.

\[
 \begin{array}{c|ccc}
   &L_n&R_n&s_n\\ \hline
   n\text{ impar}&n&o(2n)&n\\
   n\text{ par}&o((n-1)/3)&o(2n)&n/2
 \end{array}
 \qquad
 F(n)=\max(L_n,R_n),\quad b(n)=\min(L_n,R_n).
\]

Los dos extremos llegan a \(s_n\), y \(b(n)=o(s_n)\).
Ambos son elementos de \(\mathcal O\). En efecto, el menor origen de
un sitio, si es estrictamente menor que el sitio, es impar. Un primer
paso par permitiría quitarlo y empezar en la mitad. El mínimo de un
impar es por tanto impar. Además \(R_n\le(4n-1)/3<2n\) por el paso
desde ese impar. Ningún mínimo de origen puede tener resto 2 módulo 3.
Resulta la cota \(3F(n)+1\le4n\).

| n | \(L_n\) | \(R_n\) | \(F(n)\to b(n)\) | \(s_n\) |
|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 → 1 | 1 |
| 4 | 1 | 3 | 3 → 1 | 2 |
| 10 | 3 | 7 | 7 → 3 | 5 |
| 13 | 13 | 7 | 13 → 7 | 13 |
| 19 | 19 | 25 | 25 → 19 | 19 |
| 46 | 15 | 27 | 27 → 15 | 23 |
| 76 | 25 | 39 | 39 → 25 | 38 |
| 628 | 123 | 703 | 703 → 123 | 314 |

[Control por dos métodos](control/CodexBFilas.py) ·
[Valores y primeras fechas](evidencia/CodexBFilas.csv).
La fila 1 se deduce también del ciclo 1, 2. Los números de fila
son índices, no indican una fecha ni un orden de descubrimiento.

## Por qué cada origen no mínimo aparece una sola vez como mayor

Sea \(H(x)\) la primera fecha en que \(T^h x\) tiene algún visitante
positivo menor que \(x\), con reloj del socio libre. Si falta tal
fecha, \(H(x)=\infty\). Sea \(c(t)=t\) para resto 1 módulo 3
y \(c(t)=2t\) para resto 2. Para \(x\in\mathcal O\) vale exactamente
\[
 F(n)=x,\ L_n\ne R_n
 \quad\Longleftrightarrow\quad
 H(x)<\infty,\quad n=c(T^{H(x)}x).
\]

**Prueba escrita de la regla formalizada.** La función \(o\) no
aumenta al aplicar \(T\). Hasta \(H(x)\), sin incluir la llegada,
el mínimo del sitio de paso es \(x\). Si \(H=0\), el origen tiene
resto 1, pues a un múltiplo de tres solo lo alcanzan sus múltiplos
por potencias de dos. En la fila impar \(n=x\) gana como menor
\(o(2x)<x\). Para \(H>0\) el sitio \(t=T^H x\) nunca es múltiplo de tres.

* Si \(t\equiv1\bmod3\), la única entrada de \(T\) es \(2t\).
  La bajada obliga a \(x=o(2t)>t\), y en la fila \(n=t\) el mayor es
  \(R_n=x\). Si \(t\) es par, la fila termina en \(t/2\), un paso
  después de la primera visita. Por ejemplo, \(703\) encuentra al
  propio 628 antes de reunirse con 123 en 314.
* Si \(t\equiv2\bmod3\), las entradas son \(u=(2t-1)/3\) y \(n=2t\).
  Alguna de las dos tiene mínimo \(x\) y la otra uno menor.
  Como \(o(n)=\min(n,R_n)\) y \(n\) es par, \(R_n<n\) en este caso.
  Así se leen ambos mínimos en la fila \(n\).

A la inversa, \(R_n>n\) da la bajada en \(2n\to n\).
Si \(R_n<n\), una fila impar da la fecha cero y una fila par sin
empate da la bajada al reunirse las entradas. En todo descenso
estricto \(o(y)>o(Ty)\), el origen \(o(y)\) llega a \(y\) y ningún
menor lo alcanzó antes. Esto prueba la primera fecha en las tres
situaciones. Por su unicidad queda fijada la fila.
[CodexBFila.baja](lean/CodexBFila.lean) y
[CodexBCorrespondencia.sin_empate_iff](lean/CodexBCorrespondencia.lean).

## Dónde se produce un empate

En la fila impar \(n\), empatar implica \(n=o(2n)\). Entonces \(n\)
regresa a sí mismo y es el menor de la clase. En la fila par, un mismo
origen \(x\) alcanza dos entradas distintas de \(s_n\). Visita dos
veces \(s_n\), que por ello es periódico. Al menos una entrada está
fuera del ciclo, pues el mapa sobre un ciclo es una permutación. Por esa
entrada \(x\) entra por primera vez al ciclo. Todos los miembros de
la clase alcanzan \(s_n\), por lo que \(x=o(s_n)\) es su mínimo.

Recíprocamente, si \(x\) es mínimo de clase y alcanza un ciclo, sea \(y\)
el primer sitio periódico de su trayectoria. Si \(x=y\), es impar y
tiene resto 1. El antecesor en el ciclo es \(2x\) y \(n=x\) empata.
Si \(x\ne y\), el antecesor exterior y el interior son distintos.
Ambos tienen mínimo de origen \(x\). Dan el empate par en \(n=2y\).
Esto prueba la fórmula única \(n=c(y)\).
[Entrada](lean/CodexBEntrada.lean) · [Empate](lean/CodexBEmpate.lean).

## Qué conserva el árbol

La fila orientada \(F(n)\to b(n)\) lleva a un socio estrictamente menor
salvo en el empate. [CodexBArbol.termina](lean/CodexBArbol.lean) prueba
que desde cualquier nodo se llega en un número finito de estas
comparaciones al mínimo de la clase. Dos nodos de una misma clase
alcanzan la misma raíz. Dos de clases distintas no pueden hacerlo.
Así se conserva la igualdad identitaria incluso al agrupar tramos
de longitudes diferentes.

La función \(F\) es inyectiva. Su imagen omite precisamente los mínimos
de las clases con trayectoria inyectiva. En particular

* que \(F\) cubra \(\mathcal O\) equivale a que toda trayectoria termine
  en algún ciclo,
* que 1 sea el único empate equivale a que todo recorrido que repite
  entre en el ciclo del 1,
* la conjunción equivale a Collatz.

[Formalización de las dos obstrucciones](lean/CodexBCorrespondencia.lean),
incluido `mismo_origen`. Si el mínimo \(m>1\) existe, el mismo \(m\)
pertenece a un padre pendiente \(m=r+589824t\) y figura en un empate
distinto del 1 o queda ausente de la columna \(F\). Para toda elección
de \(m\), las dos alternativas son incompatibles. Esta disyunción
todavía permite las dos formas de contraejemplo.

## Qué falta para convertir la correspondencia en una prueba

Los mínimos \(o(s)\) admiten aproximación por plazos crecientes.
Congelar un plazo común puede romper la inyectividad. Por ejemplo,
al admitir solo dos pasos previos resulta \(F_2(10)=F_2(13)=13\).
En la tabla exacta, \(F(10)=7\). La dificultad está en saber cuándo
acabaron de llegar las ramas de menor origen. Un listado de filas
resueltas, por grande que sea, tampoco excluye un hueco fijo.

