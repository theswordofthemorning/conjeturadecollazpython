# Dos caminos obligados a reencontrarse

[Inicio](README.md) · [Camino físico](CodexBRayo.md) · [Regla de los centros](CodexBLimite.md) · [Diagonal](CodexBDiagonal.md)

**Respuesta a la pregunta de Omar.** Imaginemos una clase de reunión
donde ninguna trayectoria de T se repite. Tendría un menor entero m
y un primero por precio v. Aunque fueran distintos, al seguir las dos
reglas
\[
             m,Lm,L^2m,\ldots \qquad
             v,L_*v,L_*^2v,\ldots
\]
se tendrían que encontrar enteros comunes arbitrariamente altos, con
índices arbitrariamente avanzados en ambas listas. Se trata del mismo
entero en los dos recorridos. Los pasos transcurridos pueden diferir.

**Demostrado en Lean.** Sea x un nombre que no vuelve bajo L. Sea z
de la misma clase tal que los periodos de las copias cercanas a z
tienden a infinito. Para cada N existen \(i,j,y>N\) con
\[
                 L^i x=y=L_*^j z .
\]
Sirve incluso después de adelantar cualquiera de los dos puntos de
partida tantas veces como se quiera. Si se vuelve a arrancar con
\(x=z=y\) se repiten las condiciones para el siguiente encuentro.
[`encuentro` y `mismo`](lean/CodexBMismoNombre.lean).

## En qué nombres se cruzan

Tome la pendiente \(\lambda_j(v)=3^{w_j(v)}/2^j\). Una marca se produce
si \(j>0\), el punto \(P=T^j v\) es par y
\(\lambda_j(v)>\lambda_i(v)\) para todo \(i<j\).

**Cada marca suficientemente alta sirve.** El nombre común y es el
único admisible cuya primera cima es P. Puede obtenerse directamente
escribiendo \(P+1=3^d u\), con u no divisible por tres. Entonces
\(y=2^d u-1\). P es par y de resto dos módulo tres pues la llegada
a un máximo estricto se hace desde un impar. Por ello d es positivo,
u es impar y la racha de y hasta P tiene d pasos impares.
La fórmula se deduce por escrito de \(T(s)+1=3(s+1)/2\) para s impar.
La [unicidad del pie](lean/CodexBCima.lean) está formalizada.

1. **Hay marcas arbitrariamente altas.** La pendiente del permanente
   tiende a infinito. Se toma la primera fecha que supera una cota.
   Si el sitio es impar se sigue por impares hasta el primer par,
   multiplicando la pendiente por \(3/2\) a cada paso.
2. **Cada marca es récord de altura de T.** Si \(i<j\), la pendiente
   del tramo desde i hasta j es \(\lambda_j/\lambda_i>1\).
   El término aditivo es no negativo, luego \(T^jv>T^iv\).
   Esto vale igualmente en copias con los bits necesarios.
   [Récords](lean/CodexBRecordPrecio.lean).
3. **El pie aparece en el camino por precio.** Se levantan v y la
   marca P a V y Q. Para una fecha j fija, \(Q\le 2^j V\).
   Por [permanencia](CodexBCentro.md), V sigue activo a ese techo
   en todas las copias suficientemente precisas. En \(Q-1\) lidera la
   salida Q. Su cadena física termina en el pie de Q. Todos los pasos
   anteriores son interiores al árbol, de manera que se proyectan en un
   tramo de \(L_*\) que sale de v. La última subida se proyecta en el
   pie de P. [Proyección de la cima](lean/CodexBCimaProyectada.lean) y
   [`marca`](lean/CodexBMarcasPrecio.lean).
4. **El mismo pie aparece en el camino físico.** Fije una cita
   \(T^a m=T^b v\). Para \(P>2^a m+2^b v\) los dos prefijos caben bajo
   \(P-1\). A partir de la cita tienen la misma continuación. La
   primera salida de m es P y el propio m la encabeza a ese techo por
   minimalidad. Por lo tanto su cadena llega al mismo pie de P.
   [`desde_minimos`](lean/CodexBMarcasComunes.lean).

Basta poner P por encima de las cimas de todos los nombres menores
o iguales que N y de los prefijos de longitud N de los dos caminos.
Se fuerza así \(y,i,j>N\). La demostración no estima cuánto se
separan los dos índices.

## La condición simultánea

Denote por \(\mathcal D(x)\) la divergencia local de los periodos de
L, definida con todos los múltiplos positivos de una potencia de seis.
Entonces
\[
 \text{hay una órbita positiva de T sin repetición}
 \ \Longleftrightarrow\
 \exists x\in\mathcal O,\quad
 (\forall j\ge1,\ L^j x\ne x)\ \land\ \mathcal D(x).
\]
[`criterio`](lean/CodexBMismoNombre.lean). La implicación difícil
exige las dos propiedades en **el mismo x**. Si hay una órbita de ese
tipo, hay tales x arbitrariamente altos dentro de su propia clase.

La segunda condición puede observarse mediante
[una sucesión de enteros que llegan a 1](CodexBDiagonal.md).
En una clase que escapara, cada prefijo de su camino por precio se
podría realizar, con tantos bits y tritos por posición como se pidan,
en **una sola vuelta física** de la clase de 1. Eso explica por qué
encontrar coincidencias finitas, incluso muy largas, no identifica por
sí solo la clase.

Una vía de exclusión sería probar que para cada x de la carretera
que no retorna físicamente hay una cota, dependiente de x, para los
primeros retornos de copias arbitrariamente precisas. Bastaría
obtenerlo para una colección de posibles nombres comunes que corte
todas las sucesiones de marcas anteriores. Esta última propuesta
es una pregunta abierta.
