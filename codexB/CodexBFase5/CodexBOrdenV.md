# Cuándo reaparece un árbol entero

[Inicio](README.md) · [257 y 258](CodexBPar395.md) · [La poda](CodexBPoda.md) · [El origen fijo](CodexBPerdidasV.md)

## Una prueba en el propio árbol

Para \(P\ge1\), el árbol \(\mathcal T(P)\) incluye P y los enteros positivos
y cuya primera salida por encima de \(P-1\) ocurre en P. Su fecha es i.
Si \(P\equiv2\bmod 3\), el vértice clásico de la V es \(2P\).
El orden natural de los y da la lista física. A cada entrada se le
asigna el precio inverso
\[
 \rho_P(y)=\frac{2^i}{3^{w_i(y)}} .
\]
Diremos que el árbol respeta el orden cuando esta cantidad no baja al
avanzar en la lista. Se permiten empates. Para comprobarlo basta comparar
entradas consecutivas.

**Demostrado en Lean.** Son equivalentes

1. El árbol respeta el orden.
2. Hay árboles a alturas arbitrariamente grandes con una biyección que
   conserva la raíz, las aristas de T, el orden de los enteros y los
   restos módulo seis.

Además, si W acota los pesos del árbol, en el primer caso sirve **cada**
\(P'=P+3^Kt\) con \(K>W\) y t par no negativo. La imagen de y es
\(y+2^i3^{K-w_i(y)}t\). Las entradas mantienen también su fecha y su peso.
Al ser \(\rho_P(P)=1\), cualquier entrada anterior tiene precio inverso
a lo sumo uno. Todos los sufijos que llegan a P son también entradas.
Por tanto todas las ramas sobreviven a la [poda](CodexBPoda.md).
La monotonía de los desplazamientos da el orden y la proyección inversa
descarta entradas extra.

Para la vuelta, sean dos llegadas con fechas \(i,j\le H\), \(H\ge1\).
Si \(P\ge3^H\), ya es imposible una inversión entre esas dos entradas.
La [brecha entera](lean/CodexBBrechaEntera.lean) se obtiene al comparar
\(2^j3^{w_i}\) y \(2^i3^{w_j}\). Si el primero es menor, la diferencia
multiplicada por \(3^H\) es al menos \(3^i3^{w_j}\). Basta para absorber
el término aditivo de la primera entrada. En una copia, fechas y pesos
están fijados por las aristas y las paridades de la original. Una copia
suficientemente alta respeta el orden de todos los pares, luego también
la original.
[Vínculo entre las dos direcciones](lean/CodexBFielCopia.lean).

**Si el orden falla, el fallo acompaña a cada récord físico posterior.**
Si P llega por primera vez a una altura mayor Q sin alcanzarla antes ni
rebasarla, las entradas de P siguen presentes en Q, con sus precios
inversos multiplicados por un mismo factor positivo. La inversión persiste
aunque las dos entradas lleguen a recuperarse después de una poda.
[Herencia y coincidencia de los líderes](lean/CodexBOrdenV.lean).
[Existencia y unicidad de ambos en una V](lean/CodexBEtiquetasV.lean).

## Cuántas alturas permiten una inversión

**Demostrado en Lean.** Para \(k\ge1\) y \(N\ge 2^{33k}\),
\[
 \#\{1\le P\le N:\mathcal T(P)\text{ tiene una inversión}\}
 \ \le\ 5N/2^k .
\]
En particular es un conjunto de densidad cero. La cota incluye las
raíces triviales y ambos tipos de paridad de P.

Sea \(H=20k\). Hay menos de \(3^H\le N/2^k\) alturas por debajo de
\(3^H\). En cada una de las demás con inversión existe un camino de
longitud al menos H. Su tramo final de longitud H parte de un
\(z<P\) y tiene \(2^H\le2\cdot3^{w_H(z)}\). Cada z determina un único
\(P=T^H z\). Para contar los z se da a la palabra de peso w la carga
\(362^w209^{H-w}\). En cada bloque completo de \(2^H\) orígenes la
suma es \(571^H\). Se usan \(362^2=3\cdot209^2+1\) y
\(4\cdot571^{40}\le(8\cdot209^2)^{20}\). Completando el bloque final
se obtiene \(4N/2^k\) para esta parte.
[Carga](lean/CodexBPesoDos.lean) y [cota global](lean/CodexBPocasV.lean).

## Las ocho alturas del control

**Recuento exacto** de todos los P desde 1 hasta 65536. Por un lado se
sigue cada órbita hasta superar el techo general o repetir y se anotan
sus récords. Por otro se calculan los antecesores de cada P sin cruzar
su propio límite. Se exige coincidencia entrada por entrada, incluidos
reloj, peso y supervivencia.

| P | Entradas con raíz | Perdidas | Grupos con mismo reloj y peso, destinos distintos |
|---:|---:|---:|---:|
| 395 | 71 | 5 | 1 |
| 593 | 104 | 8 | 4 |
| 890 | 189 | 9 | 3 |
| 1079 | 245 | 9 | 3 |
| 1619 | 377 | 22 | 5 |
| 2429 | 570 | 32 | 13 |
| 3644 | 901 | 81 | 36 |
| 4616 | 1171 | 41 | 12 |

Son las ocho alturas con inversión. Todas se encuentran siguiendo al
27 y las ocho conservan el 27 como primer nombre en ambos órdenes.
Una sola inversión inicial basta para que cada récord físico posterior
la herede. Que sean las únicas de esta muestra, que en las ocho se
pierdan entradas y que los líderes coincidan son observaciones finitas.
[Programa](control/CodexBOrdenV.py) y [datos](evidencia/CodexBOrdenV.csv).

