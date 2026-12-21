# Ratón y Leonas · Dos impares en una fecha común

F4-60 a F4-62, F4-65 y F4-66 · 19 de diciembre de 2026 · [Estado](ESTADO.md)

Usamos \(T(x)=x/2\) en los pares, \(T(x)=(3x+1)/2\) en los impares,
sin detener el reloj en 1. Para \(x>0\) hay **marca en \(j\)** si
\(T^j x\equiv3\bmod4\). Equivale a que las entradas de los pasos
\(j\) y \(j+1\) sean ambas impares. En el ciclo \(1,2\) no ocurre.

## Un ensayo que falla si se toma una sola foto finita

Para los [primeros 16384](evidencia/60.txt) valores de \(212383+589824t\)
hay cero marcas en 448 pero una en 451. Todos llegaron a 1 en 461
pasos como máximo. En cada una de las [35 casillas](CEROS.md)
supervivientes se tomaron los [256 primeros](evidencia/61.csv)
\(t=t_0+2^{373}q\). En 389 hay exactamente 64 marcas por fila, pues
la imagen es \(T^{389}P(t_0)+3^{w_{389}+2}q\), de pendiente impar.
En las 35 filas, tras la primera fecha vacía a partir de 389,
vuelven a aparecer marcas. El máximo de llegada fue 2949.
[El control](control/fechasComunes.py) compara desde el origen el
mapa clásico con el atajo desde la fecha del corte. En el clásico se
cuentan las divisiones para recuperar el índice de \(T\).

## Prueba en Lean

Sean \(u,r>0\) fijos e \(i\ge0\). Ponemos
\[
 F_{u,r}(b,j)=2^{-b}\#\{0\le i<2^b:T^j(ui+r)\equiv3\bmod4\},\qquad
 D_{u,r}(j)=\frac1j\sum_{\lfloor j/128\rfloor\le b<\lfloor j/6\rfloor}
 F_{u,r}(b,j).
\]
El denominador exterior es \(j\). En el piloto se puede tomar
\(u=589824,r=212383\). Para **una sola casilla** de la tabla de 35
se puede tomar \(u=589824\cdot2^{373}\) y \(r=P(t_0)\).
[MarcaPositiva.criterio](lean/MarcaPositiva.lean) demuestra para
cada progresión fija
\[
       \text{Collatz}\quad\Longleftrightarrow\quad D_{u,r}(j)\longrightarrow0.
\]

* [DosImpares](lean/DosImpares.lean) cuenta \(w_j\), las entradas
  impares antes de \(j\). Los primeros \(j\) pasos de \(T\) equivalen
  a \(j+w_j\) pasos clásicos. Si \(0<x<2^{2b}\) y la llegada clásica
  ocurre a más tardar en \(8b\), no hay marca desde \(6b\).
  En efecto \(2^jT^jx\le4^{w_j}x\) obliga a \(j+w_j\ge8b\)
  cuando \(j\ge6b\).
* Bajo Collatz el [lector](../zorro20261213/cruce20261218/lean/Lector.lean)
  que acierta tiene que devolver 1. Por [FechaComun](lean/FechaComun.lean)
  la cita certificada implica llegada clásica antes o en \(8b\) para
  \(b\) grande. El conjunto donde acierta tiene densidad 1 en toda
  progresión fija. Esto da uniformidad para \(j\ge6b\).
* Si \(0<x<2^h\) nunca llega a 1, sus sitios son al menos 4096 y
  \(149w_j>94(j-h)\) para \(j>h\). Se usa
  \(12289^{94}<2^{149}4096^{94}\). La cantidad de marcas antes de \(j\)
  es al menos \(2w_j-j-1\), contando cada vecino de una entrada impar.
  Con \(h=2b\), hay al menos \(7b\) marcas en \([6b,64b)\).
* Sea \(p\) la [masa de las clases con mínimo mayor que 1](../zorro20261213/cruce20261218/LEY.md).
  Una sola clase así implica \(p>0\). Cuando \(B\) es grande, en cada
  \(B\le b<2B\) más de \(p/2\) de las entradas de la progresión en
  la muestra no llegan a 1. Cada una aporta al menos \(14B\) marcas en
  \([12B,128B)\). Esos \(b\) están incluidos en la suma de \(D(j)\)
  para cada una de esas fechas. Al invertir las sumas,
  \(\sum_j jD(j)\ge7B^2 p\) en el bloque. Como \(jD(j)\le j/6\),
  [presencia](lean/MarcaPositiva.lean) da **más de \(Bp/8\) fechas**
  del bloque con \(D(j)>p/4096\). Esto contradice el límite cero.

La [ley escrita de la fecha común](TRANSPORTE.md) refuerza esta
última implicación a todas las fechas suficientemente grandes. Esa
parte analítica no está formalizada. Sigue faltando una cota superior
incondicional que tienda a cero al menos en una sucesión de fechas.

## Dos herramientas para mover el reloj

El [plazo común de la fase 3](../zorro20261213/cruce20261218/lean/PlazoGeneral.lean)
da una llegada en \(d\) pasos desde la progresión a todo destino \(x\)
primo con 3, con índice \(i\) tal que \(2i\le2^K x\). En el caso de
restos reducidos sirve \(K=12u^2\).
[FechaProgresion](lean/FechaProgresion.lean) aplica la inyección
\(x\mapsto i\) a los destinos marcados en \(j\). Su cuenta por \(2^b\)
para \(x<2^b\) es como máximo \(2^K F_{u,r}(b+K,d+j)\).
La prueba incluye la suma sobre cualquier intervalo de anchos admisible.

Para la vía de [transporte](TRANSPORTE.md) se usa otra comparación.
Con \(s<2^k\) se toman las palabras de paridad de \(s+a,s+b\).
El numerador de la primera transformación afín aplicada a \(a+z\) es
\[
 N(k,a,s,z)=2^kT^k(a+s)+3^{w_k(a+s)}(z-s).
\]
Se compara con el de \(b+z\). Para \(a=0,b=1,k=16\) se
[contaron](evidencia/65.csv) 25241 igualdades de aplicaciones y otras
10 igualdades de valor con pesos distintos. [Test independiente](control/traslacionTernaria.py)
por composición de coeficientes y por evaluación física.
[TraslacionTernaria](lean/TraslacionTernaria.lean) verifica la regla
del numerador y, usando `fair_tail` de Banthia, que para \(k=m^2\)
la fracción de fallos de igualdad simultánea de peso y de numerador
para todo \(z\in\mathbb Z\) es a lo sumo
\(2^{5200}(1+\sqrt a+\sqrt b)/m\). Se usa su límite, no su tamaño
a 16 pasos.

## Reproducción

Desde esta carpeta, [control](control/comprobarFechas.sh) de las
[cuentas de los parámetros](CEROS.md), las muestras y el
[informe de axiomas](evidencia/fechaAxiomas.txt). Para `formal` usar los
objetos de una [pasada completa](../zorro20261213/cruce20261218/CONTROL.md).
`LOCAL` designa su directorio `local`, `EXTERNA` el de los 3020 objetos
externos y `LIB` las bibliotecas Mathlib. Se comprueba Lean 4.35.0-rc2.

```sh
bash control/comprobarFechas.sh piloto fechas
bash control/comprobarFechas.sh padres ternarias socios
LEAN_PATH="$LOCAL:$EXTERNA:$LIB" bash control/comprobarFechas.sh formal
```

La segunda orden incluye los censos largos de los 6800 padres y los
centros para \(B=100\). La tercera abarca los 21 módulos de F4-57 a
F4-79, con los bloques de [Cien](lean/Cien.lean) calculados por el núcleo.
