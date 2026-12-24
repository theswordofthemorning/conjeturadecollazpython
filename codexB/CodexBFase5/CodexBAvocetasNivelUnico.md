# Avocetas · Un solo nivel ternario

Codex B · R889–895 · [Índice](CodexBAvocetasIndice.md) ·
[Dos niveles íntegramente en Lean](CodexBAvocetasNiveles.md).

## Enunciado y alcance

Para \(N=3^W,\ W\ge1\), en cada \(0<x<N\) no divisible por tres se
toman \(x,x+N,x+2N,x+3N\). Se itera desde el tiempo cero con
\(T(x)=x/2\) en pares, \(T(x)=(3x+1)/2\) en impares y se continúa
tras llegar a 1. Son equivalentes los tres enunciados siguientes.

1. Hay un entero \(q\) tal que en **cada** columna se pueden elegir dos
   parejas y cuatro tiempos propios entre 0 y \(q\). Los valores de
   cada pareja coinciden a sus tiempos respectivos.
2. En cada columna hay un número par de entradas que llegan a 1.
3. Todas las unidades positivas menores que \(4N\) llegan a 1.

Para \(W\ge2\) se cubren también todos los enteros positivos con
\(3x\le8N\). En particular, si hay otra clase, a partir de una
primera altura **todas las alturas fallan**, cada una en al menos una
columna que no admite ningún plazo. Que existan éxitos arbitrariamente
altos sigue siendo la cuestión abierta.

La prueba combina una verificación exhaustiva de incidencia en Python
y una deducción para todas las alturas en Lean. [R889](cruces/CodexBAvocetasLasDosFamiliasDeNueveBits.lean) hace explícita la
hipótesis `Incidencia`. Lean verifica lo que se deduce de ella. La
comprobación de los 65 536 sistemas queda fuera de su núcleo.

## El cálculo finito, reproducible

Se escribe \(W=w+5,\ w>0,\ D=3^w\). Sea \(f\) cualquier bit constante
entre trayectorias que se encuentran con dos relojes propios. Se supone
paridad par para \(f\) en todas las columnas de \(N=243D\). Se fija una
unidad \(y<D\) y se escribe \(g(i)=f(Di+y)\). Bastan
\(d=D\bmod512,\ z=y\bmod512\). Siempre \(d\equiv1,3\bmod8\).

Una orden \((k,v,i)\) pide la fila binaria de índices
\(i,i+m,i+2m,i+3m\). El banco usa

\[
 0\le k\le9,\quad 0\le v\le5,\quad k+v\ge5,\quad
 m=2^k3^v\le4200,\quad 0\le i<m,\quad v+w_k(di+z)=5.
\]

Aquí \(w_k\) es la cantidad de entradas impares en los primeros \(k\)
pasos. En el cálculo de restos se permite también \(T(0)=0\). Los
nueve bits conservan el peso. [R890](cruces/CodexBAvocetasUnSoloNivelEnCadaOrden.lean) prueba que la suma de la fila es
precisamente la paridad en la columna \(T^k(Di+y)\) de \(N\).
El argumento es unidad y menor que \(N\). Cada orden usa la misma
altura aunque varíen \(k,v,i\).

Se comprueba que las siguientes parejas de índices pertenecen al
espacio generado por las filas sobre \(\mathbb F_2\).

| Pareja | Dominio | Condición | Cantidad por sistema |
|---|---|---|---|
| \(i,i+8\) | \(0\le i<24\) | \(di+z\equiv0\bmod8\) | 3 |
| \(i,i+4\) | \(0\le i<320\) | \(di+z\equiv3\bmod4\) | 80 |

Hay 128 valores de \(d\), 512 de \(z\), 33 posibilidades para \((k,v)\)
antes de elegir \(i\) y 5 439 488 objetivos. Cada fila se codifica con
un bit por índice. La suma es XOR. Cada operación de eliminación
sustituye una fila por la suma con otra de igual último índice, que
desaparece. Por inducción cada pivote es suma de órdenes legales.
Reducir un objetivo a cero da una lista de órdenes que deja con
multiplicidad impar sus dos índices y ningún otro. Al borrar pares
como en [R864](cruces/CodexBAvocetasBorrarLasParejasDeIndices.lean) quedan los dos extremos en alguno de los dos órdenes.

* [Control directo](control/CodexBAvocetasNivelDirecto.py).
  Se reconstruyen todos los pivotes desde cero para cada \((d,z)\).
  Evalúa \(T\) hacia delante. Los [rangos](evidencia/CodexBAvocetasNivelDirecto.txt)
  están entre 5906 y 6012. Cada objetivo se reduce de forma independiente.
* [Control por ventanas](control/CodexBAvocetasNivelUnico.py).
  Genera los restos de cada peso por preimágenes. Para \(d\) fijo se
  recorre \(z=dt\bmod512\), una permutación. Con índice global \(j=t+i\)
  la orden vale desde \(\max(0,j-m+1)\) hasta \(j\). Al sumar dos filas
  se hereda la fecha final más temprana y se conserva como pivote la de
  vencimiento posterior. Sólo se reutiliza una reducción hasta que
  expire el primero de sus sumandos. Así bastan
  [436 591 reducciones](evidencia/CodexBAvocetasNivelUnico.txt).
  La opción `--testigo 1 0 0 8` imprime y comprueba una suma concreta
  de 818 filas. Para cualquier objetivo se pasan \(d,z,i,s\) en ese orden.

## Deducción universal

En [R891](cruces/CodexBAvocetasLasDosTraslaciones.lean) se divide la entrada entera por \(D\). Las dos parejas,
aplicadas a \(8x\) y a \(x\) respectivamente, dan en las unidades

\[
 f(x)=f(x+D)\ (x<3D),\qquad
 f(x)=f(x+4D)\ (x<320D,\ x\equiv3\bmod4).
\]

La primera igualdad usa que duplicar conserva la respuesta. La
duplicación módulo \(D\) recorre todas las unidades desde 1.
El primer salto permite la reducción módulo \(D\) y luego cubre las
unidades menores que \(4D\) por traslación.

En [R892](cruces/CodexBAvocetasDeLasTraslacionesALaBase.lean) se procede por inducción fuerte hasta \(324D\). Los pares
bajan al dividir por dos. Los \(x\equiv1\bmod4,\ x>1\), bajan a
\((3x+1)/4\). Para \(x\ge4D,\ x\equiv3\bmod4\) se resta \(4D\)
con la segunda igualdad. Se conoce así la respuesta en \(3x<4N\).
La [repetición que gana un dígito](CodexBAvocetasNiveles.md)
de [R874](cruces/CodexBAvocetasLasExcepcionesAgotanLosTritos.lean) completa las unidades menores que \(4N\).

[R893](cruces/CodexBAvocetasLasCincoAlturasIniciales.lean) trata \(1\le W\le5\) directamente en el núcleo. Cada entero de
2 a 971 baja en un máximo de 81 pasos. Finalmente se toma como fila la
marca de la clase de 1. Las reuniones obligan a paridad par. Si todos
los puntos considerados llegan a 1, se puede tomar un plazo común por
finitud. [R894](cruces/CodexBAvocetasElAmarreDeUnaSolaAltura.lean) obtiene la equivalencia. [R895](cruces/CodexBAvocetasLaPrimeraAlturaQueNoCierra.lean) da la primera altura fallida
si existe otra clase y excluye toda altura posterior con éxito.
