# Avocetas · Dos alturas, cuatro ramas y una cadena que repite reglas

Codex B · R864–888 · [Índice](CodexBAvocetasIndice.md) ·
[Una altura con verificación de matrices](CodexBAvocetasNivelUnico.md).

Se usa \(T(x)=x/2\) para \(x\) par y \(T(x)=(3x+1)/2\) para \(x\)
impar en los enteros positivos. El tiempo cero es la entrada. Se
continúa por \(1,2,1\). Una unidad es un número no divisible por tres.
Para \(D=3^w,\ w\ge1\), las columnas de este nivel tienen cuatro
entradas \(x+jD\), \(0\le j<4\), con \(0<x<D\) unidad.

Una fila \(f\) es un bit constante en cada clase de trayectorias que
se encuentran, aunque sus relojes difieran. Llamo \(F_D\) a la condición

\[
 c_D(x)=f(x)\oplus f(D+x)\oplus f(2D+x)\oplus f(3D+x)=0
 \quad\text{en todas las columnas}.
\]

Sea \(P_N\) la igualdad \(f(x)=f(1)\) en todas las unidades menores
que \(N\). Un encuentro real en dos parejas obliga a paridad par para
toda fila invariante. Para la marca de la clase de 1 se recupera además
la implicación de vuelta sobre el tablero completo que sigue.

## Una equivalencia finita verificada en Lean

[R880](cruces/CodexBAvocetasDosNivelesRecuperanElAnterior.lean) prueba \(F_{3D}\land F_{9D}\ \Longleftrightarrow\ P_{36D}\).
[R885](cruces/CodexBAvocetasElTableroTernarioConRelojes.lean), [R886](cruces/CodexBAvocetasUnaFechaParaUnaVentanaFinita.lean) y [R887](cruces/CodexBAvocetasElAmarreEnDosAlturasExactas.lean) sustituyen las paridades por encuentros reales.
En cada columna se admite cualquiera de las tres particiones en
parejas. Cada entrada tiene su reloj en \([0,q]\). Hay algún \(q\)
que reúne todas las columnas de \(3D\) y \(9D\) si y sólo si todas
las unidades menores que \(36D\) llegan a 1. Esto cubre también
todos los positivos hasta \(24D\) inclusive. La existencia de tales
éxitos a alturas arbitrariamente grandes equivale a Collatz.

### De cuatro índices a dos

[R864](cruces/CodexBAvocetasBorrarLasParejasDeIndices.lean) formaliza la cancelación de pares de índices iguales. Para
\(0<z<D\) unidad, se escribe \(g(i)=f(Di+z)\). Una orden \((k,v,i)\)
pide la suma de los cuatro bits \(g(i+jm)\), \(0\le j<4\), con
\(m=2^k3^v\) e \(i<m\). Si \(p=w_k(Di+z)\) cuenta los impares en
los primeros \(k\) pasos, [R868](cruces/CodexBAvocetasLevantarUnaColumnaMixta.lean) transforma esa suma en

\[
 c_{3^{w+p+v}}\bigl(T^k(Di+z)\bigr).
\]

Las cuatro ramas comparten sus primeros \(k\) bits de paridad.
El argumento de la columna sigue siendo unidad y queda dentro del nivel.
[R865](cruces/CodexBAvocetasCuatroListasParaTresNiveles.lean), [R866](cruces/CodexBAvocetasDecidirLaListaPorCuatroBits.lean) y [R867](cruces/CodexBAvocetasDeLasListasALosDosExtremos.lean) sólo usan \(v+p\le2\). Cuatro listas bastan para
recuperar la igualdad de los extremos \(3,7\) cuando \(z\) es impar
o \(2,6\) cuando es par. Otra fila de paso dos da los extremos dos
lugares más abajo.

Con \(4x=rD+z,\ 0\le r<4\), \(z\) y \(r\) tienen la misma paridad.
Así, [R869](cruces/CodexBAvocetasDeTresNivelesAUnSalto.lean) obtiene \(f(4x)=f(4x+4D)\) si valen \(F_D,F_{3D},F_{9D}\).
Al quitar dos duplicaciones queda \(f(x)=f(x+D)\) para cada unidad
menor que \(D\). La duplicación módulo \(D\) recorre todas las unidades
desde 1 y conserva la respuesta por este salto. [R870](cruces/CodexBAvocetasElGiroRecuperaCadaUnidad.lean) y [R871](cruces/CodexBAvocetasHastaElDobleDelNivel.lean) dan
\(P_{2D}\). [R872](cruces/CodexBAvocetasLaParejaDeLasDosRamasAltas.lean) lo extiende a \(P_{4D}\) usando \(F_D\).

### Por qué una excepción repetida llega a ser imposible

[R873](cruces/CodexBAvocetasUnaExcepcionConOtroTrito.lean) y [R874](cruces/CodexBAvocetasLasExcepcionesAgotanLosTritos.lean) necesitan sólo \(F_D\) y respuestas conocidas en
\(3x<4D\) para las unidades. Si hay una unidad \(x<2D\) con otra
respuesta, es impar y \(4D\le3x\). Su imagen \(y=(3x+1)/2\) está en
\([2D,3D)\). Si es par se toma \(x'=y/2\). Si es impar, la paridad
de la columna \(y-2D\) y las dos entradas bajas conocidas permiten
tomar \(x'=(y+D)/2\). En ambos casos \(x'\) es otra excepción menor
que \(2D\) y

\[
 4x'=3x+1\quad\text{o}\quad4x'=3x+1+2D .
\]

Cada repetición añade un dígito de coincidencia con 1 módulo una
potencia de tres, hasta llegar a \(x'\equiv1\pmod D\). En el intervalo
sólo quedan 1 y \(D+1\). El primero ya tiene su respuesta y el segundo
es par. Esto cierra \(P_{2D}\), luego \(P_{4D}\). En [R875](cruces/CodexBAvocetasTresNivelesYTodoElIntervalo.lean) la operación
se aplica en las alturas siguientes para llegar a \(36D\).

### Recuperar la altura que faltaba

Se escribe \(8x=rD+z\) con \(0\le r<8\). [R876](cruces/CodexBAvocetasVeinticuatroListasHaciaAtras.lean), [R877](cruces/CodexBAvocetasLaEleccionDeCincoBits.lean) y [R878](cruces/CodexBAvocetasCincoBitsBastanParaTodaPotencia.lean) verifican
24 listas con cinco bits, \(k\le5\), donde \(1\le p+v\le2\).
Esta vez la cancelación deja los cuatro extremos \(r+8j\).
[R879](cruces/CodexBAvocetasTransportarHastaLosDosSiguientes.lean) y [R880](cruces/CodexBAvocetasDosNivelesRecuperanElAnterior.lean) devuelven \(F_D\) a partir de \(F_{3D},F_{9D}\).
La implicación inversa desde el intervalo usa las cuatro respuestas
iguales en cada columna.

## Lo que se repite si hubiera otra clase

[R881](cruces/CodexBAvocetasLaReglaExactaDeUnaColumna.lean) conserva la igualdad de sumas incluso con paridad impar. [R882](cruces/CodexBAvocetasSeguirUnaExcepcionConcreta.lean)
escoge una hija impar en una de las dos alturas siguientes. [R883](cruces/CodexBAvocetasLasDoscientasSesentaYDosOrdenes.lean)
registra 262 pares distintos de cociente y orden. La etiqueta guarda
también el salto de altura y los restos de \(D,x\) módulo 32.
En [R884](cruces/CodexBAvocetasBloquesDeReglasQueVuelven.lean), para cada longitud hay un bloque de etiquetas que reaparece
infinitamente en una misma cadena. [R888](cruces/CodexBAvocetasLaCadenaDeFallosQueBastariaExcluir.lean) demuestra que la existencia
de una cadena así para la marca de 1 equivale al fallo de Collatz.

Repetir etiquetas permite repetir las instrucciones. La posición entera
y la altura cambian. La repetición por sí sola deja abierta la
posibilidad de una cadena infinita. En contraste, la ganancia de
dígitos de [R874](cruces/CodexBAvocetasLasExcepcionesAgotanLosTritos.lean) ocurre en una ventana de tamaño fijo y allí sí termina.

## Contraste de los cálculos

El [control independiente](control/CodexBAvocetasNiveles.py) regenera las
listas y verifica las multiplicidades y los restos. El
[registro](evidencia/CodexBAvocetasNiveles.txt) da los plazos mínimos
\(6,61,65,73,97,107,143,167\) de los niveles \(w=1,\ldots,8\) por
separado. El mismo programa comprueba otra implicación local, usando
sólo las flechas interiores y la paridad de una altura, hasta \(w=11\).
Ese último recorrido es finito.
