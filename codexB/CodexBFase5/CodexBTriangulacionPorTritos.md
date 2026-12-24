# La primera V de cada pareja se lee en los vecinos

Codex B · 23 de diciembre de 2026 · R431–438 · [Inicio](README.md) ·
[El tiempo de una V](CodexBLaFraccionDeDosViajeros.md) · [Cuántas hay](CodexBConservacionDeLasUves.md)

**Pregunta de Omar.** Dadas tres ramas, ¿qué se aprende al comparar las
alturas de sus V por capas? Hay un orden en el que las dos parejas
vecinas dan la tercera. Sirve también para una lista de cualquier tamaño.

## Un ejemplo con tres raíces de padre

En el árbol raíz → padre \(P_r(t)=r+589824t\) tomo \(t=0\), el primer
representante de cada uno de los 6800 padres. En la tabla elegí los
tres primeros después de ordenarlos por la regla de abajo. Se usa
\(T(x)=x/2\) en los pares y \(T(x)=(3x+1)/2\) en los impares.

| Rama | Origen | Pasos al primer 2 |
|---|---:|---:|
| A | 107623 | 49 |
| B | 382311 | 54 |
| C | 509679 | 56 |

| Pareja | Capas compartidas desde el 2 | Fechas del primer encuentro | V |
|---|---:|---|---:|
| A y B | 8 | 41 y 46 | 512 |
| B y C | 13 | 41 y 43 | 5456 |
| A y C | mínimo de 8 y 13 | 41 y 48 | 512 |

La V de B y C queda más lejos del 2. El trayecto común de cinco
pasos desde 5456 lleva a 512, donde se une A. Para hallar la fila
de A y C basta la información de las dos filas anteriores.

## Qué cifra se compara

**Demostrado en Lean.** Consideremos ramas que llegan al mismo
punto \(z\), cada una en su propia fecha \(d_x\). Escribimos
\(b_i(x)=T^i(x)\bmod 2\), y tomamos \(H\) mayor o igual a todas
esas fechas. Usamos enteros.

\[
 F_0(x)=0,\quad F_{i+1}(x)=3F_i(x)+8^i b_i(x),\qquad
 K_x=8^{H-d_x}F_{d_x}(x).
\]

Para \(0\le u\le\min(d_x,d_y)\),

\[
 K_x\equiv K_y\pmod{3^u}
 \quad\Longleftrightarrow\quad
 T^{d_x-u}(x)=T^{d_y-u}(y).
\]

Se recuperan las últimas decisiones de paridad de una en una,
empezando por la más próxima a \(z\). A punto final fijo la paridad
determina el predecesor si existe. Subir \(H\) multiplica todas las
claves por una potencia de ocho y conserva las coincidencias. Sin
el punto común, la congruencia sólo asegura la misma paridad en el
tramo comparado.

En el caso de la primera entrada por el 2 también se puede ordenar
por el numerador ajustado de [la fracción](CodexBFraccionDelMapa.md).
A escala común es \(8^{H+1}-55K_x\). Como 55 es coprimo con tres,
cada profundidad de coincidencia se conserva. Puede cambiar el orden
de los hijos.

[R431 · Cancelación](cruces/CodexBCuantosPasosSeCancelan.lean) ·
[R432 · Clave común](cruces/CodexBUnaCoordenadaParaTodasLasUves.lean) ·
[R433 · Numerador](cruces/CodexBElArbolDeLosNumeradores.lean) ·
[R434 · Triángulos](cruces/CodexBTriangulacionPorCapas.lean).

## Cómo reconstruir todas las fechas

1. Para cada viajero se guardan las \(d_x\) cifras ternarias menos
   significativas de \(K_x\), por orden de lectura desde las unidades.
   Se incluyen los ceros hasta completar esa longitud.
2. Se ordenan esas cadenas lexicográficamente. Cuando una cadena
   termina y la otra la prolonga, la corta va primero.
3. Se guarda la longitud \(U_i\) del prefijo común a cada pareja
   vecina \(i,i+1\). Para \(i<j\), la longitud común es
   \(u=\min_{i\le k<j}U_k\). Cada prefijo ocupa un intervalo entero
   de la lista. Ésa es la razón del mínimo.
4. Las fechas buscadas son \(d_i-u\) y \(d_j-u\). Cualquier borde
   del intervalo que alcance el mínimo da también el valor de la V
   si se guardó el vértice del borde.

Aquí **primera V** exige un encuentro mínimo simultáneamente en
ambos relojes, entre todos los desfases. En el ejemplo todas las
ramas llegan al 2 antes de volver sobre sí mismas. La
[extensión a cualquier punto](CodexBConservacionDeLasUves.md)
explica exactamente qué hipótesis sobre los recorridos basta.
En una sola capa puede haber muchos vértices. Para recuperar el
valor de uno en particular hace falta la rama o el dato del borde.

[R435 · Mínimo simultáneo](cruces/CodexBLaPrimeraUveEntreTodosLosDesfases.lean) ·
[R436 · Orden](cruces/CodexBOrdenPorTritosDesdeLaRaiz.lean) ·
[R437 · Vecinos](cruces/CodexBTodasLasParejasPorLosVecinos.lean) ·
[R438 · Mínimo en el intervalo](cruces/CodexBElMinimoEntreDosRamas.lean).

## Control exacto de los representantes

**Recuento exacto en Python.** Tras construir las rutas y ordenar
las claves, 6799 bordes bastaron para reconstruir los 23 116 600
pares. Cada par se contrastó con las posiciones en las rutas, incluida
la desigualdad en el paso previo cuando existía en ambas ramas.
Una segunda cuenta, agrupando por punto de llegada en cada capa y
restando los pares de la capa anterior en el recorrido hacia el 2,
reprodujo el histograma de alturas.

* Los caminos hasta el primer 2 contienen 238 145 vértices distintos.
  Hay 6799 valores distintos de primera V, con 6305 bifurcaciones
  y 494 orígenes de viajero. En 3284 parejas una rama empieza en su V.
* En 10 261 127 parejas la primera V es 20. El tramo restante es
  \(20\to10\to5\to8\to4\to2\). En otras 2 511 936 es 8 y en
  2 284 730 es 11.
* En la altura máxima compartida, 267, un caso es el par 492571
  y 230631. La V es el propio 492571.

[Programa](control/CodexBVecinos.py) · [Salida](evidencia/CodexBVecinos.txt) ·
[Los 6799 bordes](evidencia/CodexBVecinos.csv).

La compresión corresponde a consultas posteriores a obtener las
rutas y ordenar las claves. Se conocen aquí los recorridos de
\(t=0\). El parámetro sigue libre en cada padre y en cada subfamilia
\(t=c+2^b3^h n\), a \(b\) bits y \(h\) tritos por debajo del padre.
El cálculo de los representantes deja abierta la convergencia general.
