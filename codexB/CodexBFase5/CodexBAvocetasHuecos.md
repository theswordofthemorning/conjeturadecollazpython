# Avocetas · Cuántos tramos fallarían para siempre

Codex B · R841–863 · [Banda de pesos](CodexBAvocetasBandas.md) ·
[Amarre de R653](CodexBAvocetasParidad.md) · [Índice](CodexBAvocetasIndice.md).

Sean \(a\ge0,\ m>0,\ L\ge0\) enteros fijos. En la profundidad \(d\)
se consideran los inicios \(0<i,\ i+L<2^d\). Para una columna \(j\)
las entradas son \(a+m(2^d p+j)\) con \(p=0,1,2,3\). El atajo positivo
\(T\) divide por dos si la entrada es par y da \((3x+1)/2\) si es
impar. Se cuenta desde cero y se continúa el ciclo de 1. Cada pareja
tiene dos relojes propios en \([0,q]\) y hay tres particiones posibles.
\(F(d,q)\) cuenta los inicios en que **ninguna** de las \(L+1\) columnas
de \(i\) a \(i+L\) logra ambos encuentros.

## Un criterio con tolerancia

[R854](cruces/CodexBAvocetasCuantosHuecosQuedanParaSiempre.lean) demuestra que, si Collatz falla, hay \(C,K>0\) tales que para
**cada** \(d\ge C\) se pueden escoger por lo menos
\((33/25)^d/K\) tramos disjuntos que fallan a la vez para todo \(q\).
El conjunto de tramos se escoge antes del reloj. En [R855](cruces/CodexBAvocetasDosQuintosDeExponente.lean) y [R856](cruces/CodexBAvocetasElAmarreToleraHuecosExponenciales.lean) resulta

\[
 \mathrm{Collatz}\quad\Longleftrightarrow\quad
 \forall H\ \exists d\ge H\ \exists q\quad F(d,q)^5\le 4^d .
\]

La desigualdad estricta \(33^5-4\cdot25^5=72893\) absorbe la constante.
En el otro sentido, bajo Collatz, cada conjunto finito de entradas tiene
un plazo común para llegar a 1. Este criterio permite huecos incluso
cuando \(L=0\). Sigue haciendo falta controlar alturas arbitrariamente
grandes.

## Cómo se producen los tramos

En [R841](cruces/CodexBAvocetasUnaEleccionPorCuatroPasos.lean), cada uno de \(t\) bloques de cuatro pasos inversos admite
una opción de peso cero y otra de peso uno, con margen inicial para
alcanzar la progresión. Se obtienen \(\binom tk\) elecciones de peso \(k\).
Para mejorar la cota se usa la cuenta exacta

\[
 C(j,v,y)=\#\{z\ge0:T^j(4+9z)=y,\ w_j(4+9z)=v\},
\]
donde \(w_j\) cuenta las entradas impares de los primeros \(j\) pasos.

[R842](cruces/CodexBAvocetasUnaFranjaPorCadaAntecesor.lean), [R843](cruces/CodexBAvocetasTramosDisjuntosDelTablero.lean) y [R844](cruces/CodexBAvocetasTramosEnUnaFibraTernaria.lean) eligen \(H,s\) en función de la progresión y del
largo. Si \(y<3^{s+v}\), cada \(z\) contado da un tramo interior de
largo \(L+1\). Al tiempo \(H\), todos sus sufijos llevan a \(4+9z\)
con peso \(s\). Dos tramos de distinto \(z\) son disjuntos porque la
salida al tiempo \(H\) es única. Al tiempo \(d=H+j\), cada columna del
tramo lleva el prefijo \(p\) a \(3^{s+v}mp+y\). Con la banda de [R840](cruces/CodexBAvocetasHuecosAcotadosEntreLosPesos.lean) se
puede pedir cualquier bit a la suma de una tabla invariante cuya última
fila distinga dos positivos. [R845](cruces/CodexBAvocetasDosParidadesEnMuchosTramos.lean), [R846](cruces/CodexBAvocetasHuecosQueNingunRelojTapa.lean) y [R847](cruces/CodexBAvocetasContarLosTramosSinReunion.lean) aplican esto a la marca
de una clase. Un número impar de marcas entre las cuatro ramas impide
toda reunión en dos parejas.

## Prueba entera del crecimiento

[R848](cruces/CodexBAvocetasPesosEnUnaBandaDeSesentaYCuatro.lean) contiene una tabla \(g_s(y)\) de 64 estados y 243 restos, entre
0 y 4095. Fuera de \(0\le s<64\) se toma cero. Para cada estado se
comprueban los 729 restos de \(y\) necesarios para la división por tres.
La desigualdad es

\[
 33g_s(y)\ \le\ 25\left(g_{s+1}(2y)+
 {\bf1}_{y\equiv2\ (3)} g_{s-3}((2y-1)/3)\right).
\]

Cuando la condición del segundo término falla se omite. El estado 16
vale como mínimo 1506 en unidades. [R849](cruces/CodexBAvocetasLosTresLevantamientosDeCadaResto.lean) y [R850](cruces/CodexBAvocetasDosHijosDeDistintoPeso.lean) prolongan las
desigualdades y cuentan las dos preimágenes posibles. La relación
\(s+j+4v=4w+16\) ajusta el peso en cada paso. En el borde \(j=0\)
se utiliza la existencia de una preimagen con el peso residual. Así,
para \(v\ge5,\ h\ge4v+58,\ 3\nmid y\), [R851](cruces/CodexBAvocetasUnaExponencialConElPesoFijado.lean) prueba

\[
  33^{4t}\le 3\cdot25^{4t} C(h+4t,v+t,y)
  \qquad(t\ge0).
\]

[R852](cruces/CodexBAvocetasUnaFibraDePesoCercanoAlCuarto.lean) y [R853](cruces/CodexBAvocetasCantidadExponencialDeCadaParidad.lean) aplican la cota con una sola salida \(y\) y peso común
para todos los tramos de una misma familia. El
[segundo cálculo](control/CodexBAvocetasPesos.py) reconstruye la tabla
y contrasta [46 656 transiciones](evidencia/CodexBAvocetasPesos.txt).
Las desigualdades se han verificado también en el núcleo de Lean.

## Menos inicios que mirar

[R857](cruces/CodexBAvocetasAnchoIndependienteDeLasClases.lean) y [R858](cruces/CodexBAvocetasUnMargenFijoDebajoDelCuarto.lean) permiten fijar \(R,K\) antes de escoger las filas. [R859](cruces/CodexBAvocetasSoloLosTramosQueConfluyen.lean)
filtra un inicio usando los \(L+1\) sufijos \(a+m(i+k)\), \(0\le k\le L\).
Se pide que tras \(d\) pasos coincidan en la misma unidad \(y<3^w\)
con el mismo peso \(w\) y \(4w\le d\le4w+R\). [R860](cruces/CodexBAvocetasSoloUnaFranjaYConHuecos.lean) conserva la cota de
fallos para el filtro adecuado. [R863](cruces/CodexBAvocetasUnaFranjaSinConstantesOcultas.lean) admite \(R=\lfloor\log_2 d\rfloor\)
o cualquier función que acabe superando toda constante. Para esos
filtros vale la equivalencia anterior con \(F\) restringido.

El recuento en [R861](cruces/CodexBAvocetasElPesoDeLosPares.lean) y [R862](cruces/CodexBAvocetasColasQueOcupanPocoTablero.lean) pesa cada paso par por 3 y cada impar por 1.
La masa de una vuelta binaria completa es \(4^d\) cuando \(m\) es impar.
Se miran como máximo \((44/25)^d\) inicios en ese caso y a lo sumo
\((a+m)(44/25)^d\) en general. Este es el tamaño del conjunto seleccionado.
El coste de localizarlo y de ejecutar los relojes es otra cantidad.
