# Avocetas · Las dos paridades en cada banda

Codex B · R831–840 y R857 · [Índice](CodexBAvocetasIndice.md) ·
[De la banda al número de tramos](CodexBAvocetasHuecos.md).

Trabajo con \(T(x)=x/2\) en pares y \(T(x)=(3x+1)/2\) en impares
positivos. El instante cero es la entrada y se continúa tras 1. Una
fila \(G_j\) es un bit constante cuando dos trayectorias se encuentran
en tiempos que pueden ser distintos. Llamo unidad a un entero no
divisible por tres. La suma de bits se toma en \(\mathbb F_2\).

## Resultado

Sean \(m>0\), \(n\ge0\) y \(G_0,\ldots,G_n\) filas invariantes.
Supongamos que \(G_n\) distingue dos positivos. Para cada bit \(b\)
se obtiene

\[
 \bigoplus_{j=0}^n G_j(3^w m j+y)=b,\qquad 0<y<3^w,\quad 3\nmid y
\]

en alguna altura de **cada** intervalo \([W,W+B]\), \(W\ge1\).
En [R840](cruces/CodexBAvocetasHuecosAcotadosEntreLosPesos.lean) se fija un mismo \(B\) para los dos bits. En [R857](cruces/CodexBAvocetasAnchoIndependienteDeLasClases.lean) se puede
elegir \(B\) usando sólo \(n,m\) si se pide el resultado para \(W\)
suficientemente grande. El umbral entonces depende de las filas.

## Quitar todos los factores tres en el mismo intervalo

Para \(r\) fijo, [R831](cruces/CodexBAvocetasUnSaltoQueVuelveAlIntervalo.lean) elige \(0<w\le k\) con
\(3^w\le2^k\) y \(2^k(4r+2)\le3^w(4r+3)\). El atajo lleva

\[
 2^{k-w}(2^w b-1)\ \longmapsto\ 3^w b-1
\]

en \(k\) pasos. En [R832](cruces/CodexBAvocetasElMargenDelSalto.lean) se toman \(N=4\cdot2^k Z\) y
\((4r+3)Z\le b<(4r+4)Z\). Entrada y salida pertenecen a
\(I=[Nr,N(r+1))\). El coeficiente de \(b\) en la entrada es \(2^k\).
Para un módulo impar \(3M\le Z\), cada resto de entrada está disponible.

Si la fila depende del resto módulo \(3M\) en las unidades de \(I\),
tómense dos unidades congruentes módulo \(M\). Sustitúyanse por sendas
entradas congruentes módulo \(3M\) con ellas. Los dos parámetros \(b\)
son congruentes módulo \(M\). Las salidas son unidades congruentes
módulo \(3M\). La invariancia da igualdad entre las dos respuestas
iniciales. Así baja el período de \(3M\) a \(M\) sin cambiar \(I\).
Se repite en [R833](cruces/CodexBAvocetasUnTritoMenosDePeriodo.lean). [R834](cruces/CodexBAvocetasReducirTodoElPeriodo.lean) quita también la parte binaria copiando por
duplicación, que sí cambia la escala de la ventana.

## Cómo se obtiene el período que lleva a contradicción

Si la paridad fuera siempre cero en la banda, en cada resto unidad
\(b<3^W\) se formarían las filas \(F_j(i)=G_j(3^W i+b)\). Para
\(s=2^k3^v\le B\) y \(0\le i<s\), al aplicar \(T^k\) a todas las
entradas el nuevo peso es \(W+v+w_k(3^W i+b)\). Está en la banda.
La salida común del sufijo es unidad y queda por debajo de la potencia
de tres correspondiente. [R838](cruces/CodexBAvocetasUnaBandaDePesosDaLasEscalas.lean) deduce todas las ecuaciones
\(\bigoplus_j F_j(smj+i)=0\) de ese dominio finito.

Por la eliminación de [R837](cruces/CodexBAvocetasSoloSeUsanFinitasEscalas.lean), el prefijo \(r\) y un período \(P>0\)
pueden elegirse antes de las filas. Se puede disponer de una ventana
binaria de ancho \(2^H\) tan grande como se necesite solicitando un
número finito de ecuaciones. Al juntar los restos en [R839](cruces/CodexBAvocetasJuntarLosRestosDeLaBanda.lean) resulta
período \(3^W P\) para \(G_n\) en las unidades de la ventana de ancho
\(3^W2^H\). Ahora se aplica la reducción anterior.

[R835](cruces/CodexBAvocetasUnaSubventanaBinaria.lean) encuentra en esa ventana una subventana binaria de \(3i+1\),
con prefijo de un conjunto finito. [R836](cruces/CodexBAvocetasNingunPeriodoConTritosLibres.lean) usa la presencia de las dos
respuestas en el mismo resto fijo para excluir tal período cuando la
escala es grande. El bit uno se trata complementando una fila. Todo
este argumento está formalizado en Lean. El enunciado es condicional
a que la última fila distinga dos clases.
