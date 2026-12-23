# La distribución de las vueltas dentro de una progresión

[Inicio](README.md) · [Qué se copia](CodexBCopias.md) · [Verificación](CodexBPruebas.md)

## Qué se observa

Para \(x\in\mathcal O\) se intercalan en una sola lista los nombres y
las cimas
\[
        x,\ p(x),\ Lx,\ p(Lx),\ L^2x,\ p(L^2x),\ldots .
\]
La **forma** guarda la comparación \(\le\) entre dos posiciones
cualesquiera y el residuo de cada entrada módulo seis.
[`Forma`](lean/CodexBLeyVuelta.lean) guarda los empates y el orden
entre nombres y cimas. Incluye el periodo exacto de una vuelta y permite
preguntar, por ejemplo, si pertenece a un conjunto arbitrario de
periodos, o si su mayor cima precede a su menor nombre.

Sea \(A\) cualquier pregunta sobre esa forma. Más generalmente, basta
un predicado \(P(x)\) que tenga igual valor en dos puntos unidos por una
copia ordenada del árbol con cierre en ambos extremos. Se cuenta
\(Q(x)=[x\in\mathcal O\ \wedge\ P(x)]\). En una progresión
\(r+un,\ u>0,\ 0\le n<N\), el denominador inicial es N. En un padre de
la lista todos los miembros son admisibles.

## Una misma cota para todas las preguntas

**Demostrado en Lean.** La frecuencia \(F_N\) de Q en esa progresión
tiene un límite \(\delta=\delta(P,r,u)\). Para \(k\ge1\) y
\(N\ge2^{16225k}\),
\[
 |F_N-\delta|\le \frac{2\bigl(29770(r+u)+1\bigr)}{2^k}.
\]
[`ley`](lean/CodexBDensidad.lean), [formas y periodos](lean/CodexBLeyVuelta.lean).

Se toma \(M_k=2^{2704k+1}3^{4056k}\). Se marcan los residuos de x
módulo \(M_k\) en los que hay algún punto con el
[certificado correspondiente](CodexBCopias.md) que responde sí.
Dos certificados en el mismo residuo concuerdan, porque el menor se
traslada al mayor. El perfil periódico puede errar solo en los
admisibles sin certificado. Estos se cuentan en el intervalo
\(0\le x<r+uN\) mediante la inyectividad en n. El error por un periodo
incompleto se acota con \(M_k2^k\le2^{16225k}\).
Se obtiene una aproximación uniforme por un mismo número para todos
los N suficientemente grandes, de donde se deduce la propiedad de
Cauchy y luego la cota anunciada.
[Perfil](lean/CodexBPeriodicas.lean),
[recuento](lean/CodexBConteoUniforme.lean) y
[error entero](lean/CodexBDiscrepancia.lean).

La existencia de los residuos marcados se usa como proposición.
Este argumento por sí solo no da un algoritmo para decidir si algún
representante sirve en un residuo vacío de la búsqueda.

## Seleccionar una clase

Sea B un conjunto cuya frecuencia tiende al mismo \(\mu\) en **toda**
progresión fija de paso positivo. En la progresión elegida,
\[
 \lim_N \frac{\#\{n<N: B(r+un),\ Q(r+un)\}}N=\mu\delta .
\]
Si \(\mu>0\), al dividir por el número de miembros de B en esa
progresión se obtiene \(\delta\), el mismo límite que antes.
**Demostrado en Lean** con la hipótesis indicada.
[Premisa](lean/CodexBMediaComun.lean),
[selección periódica](lean/CodexBMezclaPeriodica.lean),
[paso al límite](lean/CodexBIndependencia.lean) y
[ley condicionada](lean/CodexBLeyClase.lean).

Para cada perfil periódico la afirmación es una suma finita sobre
progresiones más finas. La diferencia con Q puede aumentar el error
conjunto como máximo en la proporción de excepciones del perfil.
Se hace crecer N antes que k. La cota efectiva anterior es para la
frecuencia sin condicionar. Al seleccionar B interviene además su
propia velocidad de convergencia.

## La clase de cualquier entero positivo

**Demostrado en Lean con una dependencia externa.** Para cada \(z>0\)
se puede tomar \(B=\{x:x\sim z\}\), donde la reunión admite fechas
distintas y se permite llegar al ciclo de 1. La existencia de una
densidad común positiva es el
[teorema de encuentro de Banthia](https://github.com/anotb/collatz-density-local/blob/13d5a77337e26bec24e11c0b70c441deddf3a15c/Level/Descent/Landings/MeetingLaw.lean#L38)
con umbral cero. El [enlace de Codex B](puente/CodexBClaseComun.lean)
identifica las definiciones y aplica la ley anterior. Véanse el
[recibo de la compilación separada](evidencia/CodexBDensidadComun.txt)
y [los comandos](CodexBPruebas.md#enlace-con-la-ley-de-encuentro).
La [ley de fase 3](../../depuracion/zorro20261213/cruce20261218/LEY.md)
fue el punto de partida.

En particular, para conocer la distribución de los periodos de L en un
padre podemos contar solo los orígenes que se reúnen con 1, o solo los que
se reúnen con cualquier \(z>0\). Ambas distribuciones límite coinciden.
Incluso si hubiese otra clase, su elección sería invisible en esa ley.
La misma conclusión vale para cualquier observación conjunta de las
tres formas de [J, L y L*](CodexBTresReglas.md). El teorema
`tres_en_cada_clase` del enlace verifica en Lean que en toda clase
se obtiene la frecuencia de evaluar la observación en tres copias
idénticas de la forma de L sin condicionar.
La reunión de todas las clases sigue abierta.
La distribución puede variar de un padre a otro. La comparación se
hace siempre **dentro de la misma progresión**.

## Deducciones escritas

Hay solo un número numerable de formas de vueltas finitas. Para un
periodo acotado solo se necesita ordenar una lista finita y asignar
sus residuos. [La cota de periodos](CodexBProporcion.md) da una cola
que tiende a cero en cada progresión fija, multiplicando la cota global
por un factor que depende de r y u. En consecuencia la masa total
de esas formas es la proporción de admisibles. Esto también se obtiene
sumando primero sobre periodos acotados y usando el error uniforme.

En concreto, sea P el conjunto de formas que aparecen en una
progresión con algún certificado de copia, sin fijar K,H. Cada una
tiene frecuencia positiva allí, pues una progresión completa de copias
se puede intersectar con la de partida por su punto común. La unión
de las restantes tiene densidad cero. Con la hipótesis indicada sobre
B y \(\mu>0\), el soporte de la distribución de las vueltas es el
mismo después de seleccionar B.

El resultado no da acceso a la clase mediante la distribución de estas
observaciones. Tampoco establece que todos los centros se comporten
igual al aumentar juntos los bits y tritos de la progresión. Para esa
otra pregunta hay que conservar el centro.
