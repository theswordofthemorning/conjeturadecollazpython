# El 11 se queda fuera del grupo del 8, el 10 y el 12

Codex B · 21 de diciembre de 2026 · [Relaciones](CodexBRelaciones.md) · [Inicio](README.md)

El mapa T divide por dos al par y manda el impar x a \((3x+1)/2\).
Seguimos contando después de llegar al 1. Por eso importan las dos
posiciones del ciclo \(1\to2\to1\).

| Salida | Pasos de T hasta el primer 1 | En el paso 10 |
|---|---:|---:|
| 8 | 3 | 2 |
| 10 | 5 | 2 |
| 12 | 7 | 2 |
| 11 | 10 | 1 |
| 34, su V | 10 | 1 |
| 6 | 6 | 1 |

El 11 y el 34 pasan por 17 al primer paso. Jamás alcanzan al 8, al
10 ni al 12 con un reloj común. Si hubieran coincidido en algún paso,
seguirían juntos para siempre. En cambio, el 6 y el 11 sí se encuentran,
con cuatro entradas impares cada uno hasta el paso 10.
[Ejemplo en Lean, `once`](cruces/CodexBGaoFranja.lean).

En este ejemplo los tres pares son los dobles de 4, 5 y 6. El centro
es 5 y el radio es 1. Se puede pedir cualquier radio fijo.

## El resultado

Para **cada** entero \(R\ge0\) hay un conjunto de centros \(n>R\)
con \(\sum 1/(n+1)=\infty\) y las siguientes propiedades simultáneas.

1. Todos los enteros y entre \(n-R\) y \(n+R\) llegan al 1 y se
   sincronizan entre sí en T. Sus dobles, a su vez, se sincronizan
   entre sí. Una lista finita permite tomar la última fecha de reunión
   con el centro y conservar las reuniones anteriores.
2. Para **todo** y de esa franja y **todo** \(d\ge0\),
   \[
       T^d(2n+1)\ne T^d(2y),\qquad T^d(6n+4)\ne T^d(2y).
   \]
   En particular, \(T^{d+1}(2n+1)\ne T^d(y)\). Se deja correr el
   reloj sin plazo y se permite cualquier número de entradas impares.
3. Se puede exigir al mismo tiempo que haya, más lejos, tantos
   compañeros consecutivos como se quiera para ese mismo \(2n+1\),
   sincronizados incluso con el mismo número de entradas impares.
   La longitud se fija antes de elegir los centros.

[1 y 2 en Lean, `inevitable` y `completa`](cruces/CodexBDesfaseFranja.lean)
· [3, `simultanea` y `distancia_real`](cruces/CodexBVentanaMitad.lean).
Son resultados incondicionales. Si el impar llega al 1, lo hace en
la otra fase que los dobles. El ejemplo demuestra que el desfase es
compatible con la llegada de todos al 1.

## El radio que necesita un mismo viajero

Escribimos \(x=2n+1\). Para cualquier \(M>0\) y \(L\ge0\) fijos se
puede exigir la tercera propiedad con un \(t>0\) tal que todos los

\[
  y=r+M(t+i),\qquad 0\le r<M,\quad 0\le i\le L,
\]
cumplen
\[
 R<|y-n|\le\lfloor\log_2 x\rfloor^{1008000},
 \qquad T^{D-1}y=T^D x,\qquad w_{D-1}(y)=w_D(x).
\]

Aquí \(D=1008000\lfloor\log_2\lfloor\log_2 x\rfloor\rfloor\) y
\(w_d\) cuenta las entradas impares hasta completar d pasos. Basta
descartar de los centros anteriores un conjunto de suma armónica
finita mediante [R15](CodexBMitades.md). El paso inicial de \(2y\)
es par, por lo que el encuentro vale también en el paso D para
\(2y\) y x, con el mismo peso. Para cada radio fijo se mantiene la
suma divergente de centros aun tras ese descarte.

Con \(M=589824\) se incluyen los 6800 padres en las mismas filas.
En el árbol de R15, la condición de aceptación del origen x se
lee en sus D bits inferiores. Dentro de un padre eso fija D−16 bits
de su parámetro, sin añadir tritos. El desfase definitivo exige
información sobre el destino. No se ha asignado a una subfamilia
completa de profundidad finita.

El exponente es una cota suficiente. Sigue abierto cuánto se puede
reducir y a qué velocidad debe crecer un radio que deje sólo un
conjunto de fallos de suma armónica finita.

## Qué añade a Gao

El [artículo I](../../papers/articulo_I_gao.tex) estudia a los vecinos
que coinciden bajo el mapa clásico C, con igual número de divisiones
y sin pasar por 1. Para radio 1, los dos vecinos inmediatos del
impar fallan incluso permitiendo pasar por 1 y sin límite de tiempo,
si se sigue exigiendo igual número de divisiones.

Sean \(h_x(k)\) las divisiones en los primeros k pasos de C. La fórmula
\[
       T^{h_x(k)+1}x=T(C^k x)
\]
vale aunque el último paso fuese impar. Dos caminos que lleguen
al mismo sitio con igual número de divisiones se sincronizan en T.
[Prueba en Lean, `divide`, `igual` y `vecinos`](cruces/CodexBGaoFranja.lean).
La condición de igual número de divisiones es importante. Este
argumento deja abierta una coincidencia en C a pesos distintos.

Una excepción puede tener densidad natural cero y suma de recíprocos
infinita. Así encajan el resultado de Gao y este límite. La pregunta
también se distingue de [la cola estudiada por Cigarras](../../depuracion/revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md).
Una pareja lenta para un corte finito aún podría coincidir después.

## Por qué funciona

Esta prueba combina el reloj de T con la variación binaria de Victus,
la densidad de las clases de encuentro y las filas de Garner.

**Una señal que se observa en el 1.** Damos valor \(s(x)=1\) si x
se sincroniza con 1, \(-1\) si se sincroniza con 2 y 0 fuera de la
clase del 1. Las dos sincronizaciones son incompatibles y
\(s(Tx)=-s(x)\). En particular
\[
       s(2n)=-s(n),\qquad s(3n+2)=-s(2n+1).
\]
[Definición y prueba](cruces/CodexBFaseRaiz.lean).

**Si todos llegaran al 1.** Supongamos que los cambios entre vecinos
tuvieran suma armónica finita. Se podrían desplazar un número fijo de
sitios los índices en cualquier progresión, pagando una diferencia
de suma armónica finita. Por tanto \(s(3n)\) coincidiría con \(s(n)\)
salvo ese coste y \(s(4n)=s(n)\) es exacto. Para la media \(A(N)\) de
los N primeros valores se obtiene
\[
       A(aN)-A(N)\to0,\qquad A(2bN)+A(N)\to0
\]
cuando a y b son productos de potencias de 3 y de 4. Se eligen de modo
que \(a/(2b)\) esté tan cerca de 1 como se quiera. La diferencia
entre las medias de listas casi iguales en longitud queda acotada por
el doble de la longitud añadida dividida por la longitud menor. Esto
obliga a \(A(N)\to0\).

[Escalas](cruces/CodexBEscalasProximas.lean) ·
[Promedios por columnas](cruces/CodexBPromedioSigno.lean) ·
[Límite](cruces/CodexBAlternancia.lean).

**Contradicción en el árbol binario.** Para \(x>0\) corregimos el signo
en generaciones alternas, \(g(x)=(-1)^{\lfloor\log_2 x\rfloor}s(x)\).
Ahora \(g(2n)=g(n)\) y las diferencias de \(g(2n+1)\) con \(g(n)\)
costarían en total una suma armónica finita. En cada bloque de
descendientes de un b positivo fijo, \([b2^k,(b+1)2^k)\), el factor de
signo es constante. La media de g en el bloque tendería a cero, aunque
\(|g(b)|=1\). En las K ramas con \(K\le b<2K\) esto exige, al pasar
al límite, al menos \(K/(2K)\) de variación armónica por encima de
\(2K\), para todo K. Una serie convergente no puede tener esa cola.
[Prueba en Lean](cruces/CodexBGeneracionSigno.lean).

**Cómo quitar la hipótesis y pasar a franjas.** Sea G el conjunto de
centros con radio \(2R+2\) donde la señal es constante y distinta de
cero. Si los desfases buscados tuvieran suma finita, los n de G que
pierden la propiedad al pasar a \(2n\) o \(2n+1\) también tendrían suma
finita. En efecto, un fallo en la nueva franja debe venir de un impar
\(2t+1\) con \(|t-n|\le R+1\). Todos los pares ya tienen el signo
correcto. La franja de radio R de t cabe en la original.

El [balance del árbol](cruces/CodexBPerdida.lean) implica entonces que
los cambios entre vecinos del indicador de G tendrían suma finita.
Pero en una progresión completa construida con las filas de Garner,
todos los viajeros de la franja se sincronizan de antemano. En esa
progresión G equivale exactamente a pertenecer a la clase del 1.
Si hubiera otra clase, [R7](cruces/CodexBFronteraProgresion.lean)
lo impediría por la [densidad de Banthia](puente/CodexBClaseComun.lean).
Si sólo hubiera una, G contendría toda la progresión. Los desplazamientos
fijos propagarían G a todos los enteros salvo un conjunto de suma
finita y tendríamos el caso de cambios de signo que acabamos de excluir.
[Prueba de la franja](cruces/CodexBFranjaFase.lean) ·
[Localización del impar](cruces/CodexBDesfaseFranja.lean).

