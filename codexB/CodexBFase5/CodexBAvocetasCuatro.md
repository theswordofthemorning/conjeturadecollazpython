# Dos parejas en la misma columna

[Avocetas](CodexBAvocetas.md) · [Las 110 semillas](CodexBAvocetasSemillas.md) ·
[Programa](control/CodexBAvocetasCuatro.py) · [Evidencia](evidencia/CodexBAvocetasCuatro.txt).

## Trasladar la ventana

Para una profundidad \(d\) y un entero \(0\le K\le d+1\), admitimos todos
los relojes entre \(J=d+1-K\) y \(d+5\). En la fecha \(J\) se tienen
\(x=T^J V_i\), \(w=w_J(V_i)\). Las cuatro entradas son
\(x+Cp\), con

\[
 C=9\cdot2^K3^w,\qquad 0<x<C,\qquad 3\nmid x,\qquad p=0,1,2,3.
\]

El atajo conserva las paridades al añadir un múltiplo de \(2^J\)
durante los primeros \(J\) pasos. Eso da el paso \(C\). La desigualdad
del extremo derecho equivale al rango del índice, por [R779](cruces/CodexBAvocetasVentanaSobreLaFila.lean) para \(J>0\)
y [R791](cruces/CodexBAvocetasLaClasificacionYUnaCuarta.lean) para \(J=0\). Un destino es el par \((w,x)\) que satisface esas
condiciones y permite dos citas que usen los cuatro prefijos sin
repetir ninguno, en la ventana trasladada de \(n=K+4\) pasos.

Al avanzar un paso común con \(K>0\) queda el mismo problema con
\((K-1,w+(x\bmod2),T x)\). Si ese hijo ya admite dos citas, el
destino actual las hereda. Llamamos **origen** al destino que no las
hereda, incluyendo los destinos de \(K=0\). Si es nuevo, podemos
prolongar cada pareja hasta que uno de sus relojes llegue al final.
Alguna cita así obtenida tiene que usar la fecha cero. De lo contrario
ambas ocurrirían en el hijo. [R777](cruces/CodexBAvocetasElRelojMasTemprano.lean), [R785](cruces/CodexBAvocetasLosTresOrigenes.lean) y [R786](cruces/CodexBAvocetasLaPreguntaPorUnCuartoOrigen.lean).

## Por qué el peso se acota

**Teorema de separación, [R772](cruces/CodexBAvocetasCotaParaDosParejas.lean).** Sean \(0<x<C\), \(n\ge3\) y cuatro
prefijos distintos \(p,q,r,s\) de 0 a 3, con \(r<s\). Si
\(T^n(x+Cp)=x+Cq\) y la pareja restante se reúne con ambos relojes
a lo sumo \(n\), entonces \(C\le4\cdot18^n\).
En esta proposición \(C\) es un entero positivo arbitrario.

Escribimos \(2^k T^k X=3^{w_k(X)}X+R_k(X)\).
El término adicional está entre 0 y \(3^k-2^k\), por [R768](cruces/CodexBAvocetasLaConstanteDeUnaPalabra.lean).
Sea \(u=w_n(x+Cp)\), \(D=3^u-2^n\) y \(A=2^n q-3^u p\).
La primera cita equivale a \(Dx=CA-R_n(x+Cp)\).
Si \(C>4\cdot18^n\), al orientar \(D\) con signo positivo quedan
\(h=|D|\) y \(a=|A|\), con \(0\le a\le h\). Para \(b_i=a+hi\),

\[
  3^u b_p=2^n b_q,\qquad
  \big|h(x+Ci)-Cb_i\big|\le3^n.
\]

Tras multiplicar por el denominador de la otra fecha, el error de
cada trayectoria es a lo sumo \(2\cdot18^n\). La segunda cita obliga
a la igualdad exacta de sus coeficientes de \(C\), pues una diferencia
entera no nula ya costaría al menos \(C\). En consecuencia \(b_s/b_r\)
sólo contiene factores 2 y 3 con exponentes enteros. [R769](cruces/CodexBAvocetasNormalizarLaPrimeraPareja.lean), [R770](cruces/CodexBAvocetasDosErroresAcotados.lean) y [R771](cruces/CodexBAvocetasLaSegundaPareja.lean).

El paso \(h\) es impar y \(8\mid b_p\). Los extremos \(a=0,h\)
quedan excluidos por la primera igualdad y \(p\ne q\).
Ningún otro término es múltiplo de cuatro.
Si \(r>0\), entre 1 y 3 sólo caben entonces los cocientes \(3/2\) y 2.
Ninguno se obtiene con \(0<a<h\) para dos términos entre los tres
últimos. Si \(r=0\), se tiene \(q>0,\ u>0,\ 3\mid b_q,\ 3\nmid h\).
Luego \(3\nmid b_s\) y el cociente \(b_s/b_0\) es a lo sumo 2, pero
\(b_s>2b_0\). Así se descarta una separación mayor.
El argumento incluye los relojes iguales de la segunda pareja.
Véanse [R764](cruces/CodexBAvocetasUnaSolaPotenciaDeDos.lean), [R765](cruces/CodexBAvocetasLasDosRazonesRestantes.lean), [R766](cruces/CodexBAvocetasCuatroEnProgresion.lean) y [R767](cruces/CodexBAvocetasLaProgresionImposible.lean).

**Caso inicial.** En cuatro pasos y con \(9\mid C\), las dos reuniones
sólo son posibles para \(x=1,C=9\), por [R776](cruces/CodexBAvocetasUnSoloEmparejamientoLocal.lean).
Se escribe \(x=r+16X,\ C=r+z+1+16(X+Z)\), con \(r,z<16\).
Para cada cita se elige la orientación y el reloj libre de 0 a 4.
Cada opción es una recta entera en \(X,Z\ge0\). Se descartan las
incompatibles con el cuadrante y se elimina \(X+Z\) al cruzar dos
rectas. Si el determinante es cero se conserva el caso compatible.
El núcleo verifica las 256 casillas y los tres emparejamientos en
[R773](cruces/CodexBAvocetasRectasDeCuatroRelojes.lean), [R774](cruces/CodexBAvocetasComprobarElPaso.lean) y [R775](cruces/CodexBAvocetasTablaDeLasDosReuniones.lean). El caso \(C=9\) se verifica aparte.

**Consecuencia.** Para una cita temprana, dividir la cota de [R772](cruces/CodexBAvocetasCotaParaDosParejas.lean)
por \(9\cdot2^K\) da \(9\cdot3^w\le64\cdot3^{2K+8}\), luego
\(w\le2K+9\). Para una cita heredada se usa inducción, pues el hijo
tiene menos ventana y peso al menos igual. [R778](cruces/CodexBAvocetasElPesoDeLasDosParejas.lean).
Por [el recorte de los pares](CodexBAvocetasConteo.md), para \(d=j+K\)
todas las columnas de esta ventana se generan con semillas
\(j<3^{2K+11}-3\) seguidas de inserciones. [R780](cruces/CodexBAvocetasSemillasParaLosCuatroPrefijos.lean). Este primer corte
es explícito y grande. El control siguiente evita enumerar esas columnas.

## El examen de cada K

[R787](cruces/CodexBAvocetasLaPruebaFinitaPorVentana.lean) da la decisión literal, con pesos \(0,\ldots,2K+9\) y
\(0<x<9\cdot2^K3^w\). La aceleración de Python considera sólo orígenes.
Para \(K=0\) usa el caso inicial. Para \(K>0\) elige los cuatro
prefijos y las dos igualdades

\[
 T^n(x+Cp)=x+Cq,\qquad T^n(x+Cr)=T^t(x+Cs),\qquad 0\le t\le n.
\]

Se prueban las dos orientaciones de \(r,s\). Sean \(a,b,v\) los
pesos de las tres iteraciones en ese orden. Escribimos
\(M(n,a)=2^{n-a}3^a-2^n\). [R781](cruces/CodexBAvocetasElIntervaloDeUnaPalabra.lean) prueba que es el máximo posible de
\(R_n\) a peso \(a\). Se alcanza poniendo primero todos los pares.
La primera ecuación da un intervalo para \(x\) al usar
\(CA-M(n,a)\le Dx\le CA\), con \(D=3^a-2^n\) y \(A=2^n q-3^a p\).

Las cuatro entradas tienen idénticos primeros \(K\) bits de paridad.
Por [R783](cruces/CodexBAvocetasLosTresPesosDelFiltro.lean) se necesitan \(|a-b|\le4\) y
\(\max(0,a-\max(4,n-t))\le v\le\min(t,a+\max(0,t-K))\).
Sean \(V=2^{n-t}3^v,\ U=3^b-V,\ B=Vs-3^b r\).
Al eliminar \(x\) se obtiene

\[
 C(AU-DB)=U R_n(x+Cp)+D\big(2^{n-t}R_t(x+Cs)-R_n(x+Cr)\big).
\]

Se conservan los signos en los máximos de [R782](cruces/CodexBAvocetasEliminarLaEntrada.lean) y [R784](cruces/CodexBAvocetasElFiltroDelDeterminante.lean).
Un determinante nulo desactiva este filtro. Se comprueba cada
superviviente por iteración exacta y se eliminan los casos heredados.
En el otro sentido, cada destino aceptado da como posibles predecesores
\((w,2x)\) y \((w-1,(2x-1)/3)\) cuando son legales. La unión recupera
todas las columnas de cada ventana y permite detectar solapamientos.

## Qué se ejecutó y qué falta

El [control](evidencia/CodexBAvocetasCuatro.txt) recorrió \(1\le K\le64\),
39 966 intervalos y 17 768 451 candidatos contando multiplicidades.
Una segunda búsqueda por todos los restos módulo \(2^n\) coincidió en
\(1\le K\le12\). La iteración directa de las cuatro trayectorias coincidió
en \(0\le d\le14\). Con \(K=d+1\), \(w=0,\ x=8+18i\), se cuentan 744
columnas en total entre las profundidades 0 y 63. Para profundidades
mayores sólo queda cubierto el tramo final de 68 pasos.
Cada cota se refiere al atajo. El programa usa enteros y no toma muestras.

Los únicos orígenes hallados son \((0,0,1),(1,0,4),(2,2,152)\).
[R788](cruces/CodexBAvocetasDeUnOrigenALaFila.lean) instala cualquier otro en una V a profundidad \(\le9K+50\)
y también por encima de toda altura dada. [R789](cruces/CodexBAvocetasNoSeOcultaAlAmpliar.lean) prueba que ampliar la
ventana no ocultaría el origen. [R790](cruces/CodexBAvocetasLasTresFormasEnLaV.lean) y [R791](cruces/CodexBAvocetasLaClasificacionYUnaCuarta.lean) traducen las tres respuestas
a la fecha inicial real. Por [R792](cruces/CodexBAvocetasOSiempreExcepciones.lean), probar que no hay un cuarto origen
para **todo** \(K\) es equivalente a la clasificación completa de las
columnas a plazo \(d+5\).

El [siguiente cálculo](CodexBAvocetasDoce.md) encontró un cuarto
origen justo en \(K=65\). En total hay nueve adicionales comprobados.
El [nuevo filtro](CodexBAvocetasExponente.md) cubre hasta \(K=4096\).
