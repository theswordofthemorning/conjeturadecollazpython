# Leonas y Vicuñas · La primera reunión en intervalos de enteros

[Estado](ESTADO.md) · [Primer hueco](SALDO_MINIMOS.md) ·
[Espera libre](ESPERA_LIBRE.md) · [Fechas exactas](ATOMOS.md) ·
[Árbol común](ARBOL_COMUN.md) · [Controles](control/comprobarNatural.sh)

Sea \(T(x)=x/2\) en un par, \(T(x)=(3x+1)/2\) en un impar, aun
después de 1. Se cuenta el peso \(w_i(x)\) de las paridades en
las fechas \(0,\ldots,i-1\). Escribimos
\[
 H(x)=\min\{j\ge0:\ \exists\,0<y<x,\ \exists d\ge0,\ T^d y=T^j x\},
\]
con mínimo vacío infinito y con todos los índices y sitios enteros.
Por prolongación, \(H(x)>n\) equivale a la ausencia de visita de
cualquier menor positivo a \(T^n x\), con el reloj \(d\) **libre**.

## Resultado

Sea \(X\ge1\) entero. Usaremos
\[
 \begin{split}
 L&=\lfloor\log_2 X\rfloor,\qquad 0\le n\le L,\qquad b=L-n,\\
 \alpha&=\log_3 2,\quad \beta=H_2(\alpha)=0{,}949955527\ldots,\quad
 R=2^\beta,\quad N_j=R^j/(1+j)^{3/2},\quad F(j)=2^{-j}N_j .
 \end{split}
\]
\(H_2\) es la entropía binaria en bits. Para cualquier entero
\(m\ge1\) y **cualquier unión** \(E\) de residuos módulo \(m2^n\),
existe la densidad natural absoluta \(\rho_n(E)\) de los enteros de
\(E\) con \(H>n\). En todo intervalo entero \(I\subseteq[X,2X)\),
\[
 \left|\#\{x\in E\cap I:H(x)>n\}-|I|\rho_n(E)\right|
       \ \le\ C m(1+b)\, X F(L).                                \tag{1}
\]
La constante \(C\) es absoluta. La elección de los residuos puede
depender de \(X,n\). El error en unidades de \(XF(n)\) es a lo sumo
\[
 C m(1+b)\,2^{-(1-\beta)b}\big((n+1)/(L+1)\big)^{3/2}.
\]
Tiende a cero para \(m\) fijo en cuanto \(L-n\to\infty\), por
despacio que crezca la diferencia. Para \(n=L\) es sólo una cota.

**Consecuencia por padre.** En cada \(P_r(t)=r+589824t,\ t\ge0\),
para todo \(n\) grande ya hay \(\gg N_n\) enteros con **primera
reunión exactamente en \(n\)** dentro de
\([K2^n,2K2^n)\), donde \(K\) es una constante común a los 6800.
También los hay con \(H>n\). En particular el mínimo \(x>1\) con
\(H(x)>n\) en cada padre es \(O(2^n)\). No se ha evaluado \(K\).
Más abajo se precisan las versiones simultáneas y para subclases.
Estas afirmaciones sobre enteros de espera grande permiten que todos
acaben teniendo un socio. Ninguna prueba un caso \(H(x)=\infty\)
con \(x>1\).

## F4-283. El ensayo de precio

Poner \(W=w_n(x)\), \(Z=T^n x\), \(u\ge0\), \(M=2^n3^u\).
Sea \(A_{n,u}\) la condición

1. \(3^{w_i(x)}\ge 2^i\) para \(0\le i\le n\).
2. No hay [pase directo](lean/PrecioLibre.lean) a \(Z\). Un pase
   usa \(y\ge0\), \(T^d y=Z\), \(p=w_d(y)\le W+u\) y
   \(2^d3^W\le2^n3^p\). En caso de igualdad se exige \(y<x\).

Para \(Z>0\) el cero nunca da un pase. Si \(u\) aumenta, la
condición \(A\) se hace más restrictiva. Todos los \(M<2^{16}\)
de esa forma dan [94 ensayos](evidencia/natural/precio.csv).
Se usó \(k=\lceil\log_2 M\rceil\) y un período desde \(M(k+1)\).
Entre 932049 consultas hubo 203139 palabras con altura suficiente,
104242 en \(A\), ninguna de éstas con visita hasta \(k\), 1426
con primera visita a \(Z\) en \(d=k+1\), 2850 después y 99966
sin visita a \(Z\). Se cuentan consultas, con posibles repeticiones
de un entero al cambiar de fecha o precisión.

[Un programa](control/precioNatural.py) invierte las dos ramas
y compara los representantes bajo y alto. [El otro](control/contrastarNatural.cpp)
recorre menores hacia adelante y conserva por separado el menor
reloj y el menor peso de llegada a cada sitio. En esta prueba
\(W+u\le k\). Si llega un menor con peso permitido, se puede
tomar el más breve con ese presupuesto. La separación de F4-284
le da precio, pues sólo necesita que el peso no supere \(k\).
Los recorridos de menores se detienen por dominancia o al caer
bajo un origen ya tratado, con el ciclo de 1 tratado también.
Un tope de seguridad agotado abortaría los cálculos.

## F4-284. Un período con decisión exacta

En [PrecioNatural](lean/PrecioNatural.lean) se prueba que \(A_{n,u}\)
tiene período \(M\), por transporte del término constante, del
peso y del precio. Si
\[
 n\le k,\qquad 2^k<2M,\qquad M<2^{k+1},\qquad M(k+1)\le x ,
\]
entonces \(A_{n,u}\) equivale a que ningún \(0<y<x\) visite \(Z\)
hasta \(d=k\). Se puede usar tanto el piso como el techo de
\(\log_2 M\). Un pase siempre tiene \(2^d\le M\).

En efecto, sobre toda palabra de longitud \(j\) se tiene
\[
 T^j v=3^{w_j}2^{-j}(v+c_j),\qquad
 c_j=\tfrac13\sum_{0\le i<j,\ T^i v\ {\rm impar}} 2^i3^{-w_i}.
                                                                    \tag{2}
\]
Mientras los prefijos propios mantengan la altura, \(c_j\le j/3\).
El primer fallo de altura da descenso por la separación mínima
\(2^{-j}\) y, por tanto, un visitante. Con altura en todo el tramo,
\(Z\ge x\). Para una llegada se tiene
\[
 y+c_d(y)=\lambda(x+c_n(x)),\qquad
 \lambda=2^{d-n}3^{W-p}.
\]
Con peso permitido, \(\lambda\) es múltiplo de \(1/M\).
La separación del precio estricto absorbe \(c_n(x)\), y el empate
trae el orden incorporado. En la otra dirección tomar una llegada
mínima desde \(0<y<x\). Por [F4-250](INTERVALO_VISITA.md),
\(2x\le3y+1\), \(1/3\le c_d(y)\le p/3\). De aquí
\(2x/3\le\lambda(x+c_n)\). Como \(2^k(x+n)<2Mx\), resulta
\(p\le W+u\). Si \(\lambda>1\), la misma separación, ahora contra
\(p/3\), contradice \(y<x\). El argumento de la separación se da
en enteros en Lean, incluyendo \(n=0\) y \(M=1\).

## F4-285 y F4-286. Las últimas posiciones antes de una caída

Sea \(U\) una lista finita de sitios \(\ge X\). Seguir desde cada
uno hasta justo antes de la primera caída por debajo de \(X\),
sin límite de altura. Si no cae se admite toda la trayectoria.
En un conjunto finito de destinos distintos así recorridos,
como máximo \(q|U|\) fallan el requisito de mantenerse \(\ge X\)
desde ahora hasta la fecha \(q\) inclusive. Para cada sitio inicial
que sí cae son las \(q\) últimas posiciones como mucho. Sirve
también para \(q=0\).

[UltimosAltos](lean/UltimosAltos.lean) acredita esta cota y la
siguiente. Para \(0<z\le C_0 X\), \(C_0\) entero positivo,
si \(T^i z\ge X\) para \(1\le i\le j\le X\), se cumple
\[
           2^i\le 2 C_0\,3^{w_i(z)}\qquad (0\le i\le j).          \tag{3}
\]
Se mantiene por inducción
\(2^i T^i z\le3^{w_i}(z+C_0 i)\), usando el piso \(X\) en los
sitios posteriores al inicial.

Se contrastaron [38 ventanas](evidencia/natural/ultimos.csv),
\(L=0,\ldots,18\) y \(X=2^L,2^{L+1}-1\), con \(q=L\).
Se parte de las imágenes en \(L\) de todos los \(1\le y<2X\)
que han permanecido sobre el piso \(X\) tras el inicio. Se cuentan
destinos distintos en \([X,CX)\), con \(C=2,3\) respectivamente,
aunque el recorrido salga por arriba. [El primer cálculo](control/ultimosAltos.py)
marca la unión de trayectorias y examina el futuro desde cada sitio.
[El segundo](control/contrastarUltimos.cpp) clasifica por distancia
a la salida en cada trayectoria. También se comparan en \(n=L\)
los relojes hasta \(L\) y sin cota. En este control, entre 30854
consultas sin visita corta, 14878 siguen sin visita. Las otras
15976 se dividen en 166 destinos largos, 1291 últimos y 14519
fuera por arriba. Las ventanas se superponen.

## F4-287. Reunir las dos cotas

En \(X=2^L,\ 0\le n\le L\le16\), elegir el mayor \(u\) con
\(M\le X\), \(k=\lfloor\log_2 M\rfloor\) y **\(q=L-n\)**.
[Los 153 cruces](evidencia/natural/relojes.csv) dan 201584 consultas
en \(A\) y 190282 con \(H>n\). No aparecieron diferencias entre
\(A\) y el orden hasta \(k\). De las 11302 visitas adicionales,
2378 tienen \(k<d\le L\). De las posteriores a \(L\), 3347 caen
bajo \(X\) en los \(q\) pasos siguientes y 5577 se mantienen.
Se comparan la [inversión en el propio entero](control/relojesNaturales.py)
y la [decisión en un período alto](control/contrastarRelojes.cpp).
La prueba admite que para otros tamaños sí haya diferencias con
el orden hasta \(k\).

## F4-288. Demostración de (1)

### Recuento inclinado con un término marcado

Si \(j\le L\), los enteros \(0<v<2X\) que mantienen \(T^i v\ge X\)
en \(1\le i\le j\) son \(O(XF(j))\). Los que además tienen
\(c_j(v)\ge t>0\) son \(O(XF(j)/t)\). Las constantes son absolutas.

Por (3), para esos enteros la altura
\(h_i=w_i-\alpha i+\log_3 4\) permanece no negativa. Poner
probabilidad \(\alpha\) al bit uno, con independencia en el paseo
auxiliar. La [cota de tres tramos](ESPERA_LIBRE.md#2-un-conjunto-de-palabras-finales-y-dos-controles)
para ir de \(a\ge0\) a un \(b'\ge0\) dado sin salir es
\(O((1+a)(1+b')(1+j)^{-3/2})\). Una palabra con extremo \(h_j\)
tiene probabilidad
\[
 R^{-j}(\alpha/(1-\alpha))^{h_j-\log_3 4}.
\]
Para contar se divide por ella. La suma sobre \(h_j\), espaciados
por uno, converge por la geométrica. Para incorporar \(c_j\),
cortar en cada posible fecha \(i\) de un sumando de (2), como
en [F4-166](ATOMOS.md#f4-166-un-control-uniforme-al-cambiar-el-sitio-de-lectura).
La suma sobre \(h_i\) tiene factor \((1+h_i)^2 3^{-h_i}\).
La convolución de las dos cotas de tiempo es
\(O((1+j)^{-3/2})\), separando \(i\le j/2\) y su complemento.
Por tanto la suma de \(1+c_j\) sobre esas palabras es \(O(N_j)\).
Cada una fija un resto binario y en \(0<v<2X\) aparece
\(O(X/2^j)\) veces. Esto prueba ambas cotas, incluso para inicios
que están por debajo del piso. En particular la densidad de la
primera condición de \(A\) es \(O(F(n))\).

### Coste de introducir los tritos uno a uno

Escribir \(M_u=2^n3^u,\ k_u=\lfloor\log_2 M_u\rfloor\) y
\(a_u(E)=\operatorname{dens}(A_{n,u}\cap E)\). Por periodicidad
esta cantidad existe. Se tiene, uniformemente,
\[
 0\le a_u(E)-a_{u+1}(E)\ll F(k_u).                              \tag{4}
\]
En efecto, mantener aquí \(n,u\) fijos y enviar el tamaño de la
ventana al infinito. Por F4-284, en cada retirada la primera
llegada a \(Z\) de un menor positivo usa \(k_u<d\le k_{u+1}\).
Todos los sitios de ese visitante desde la primera entrada hasta
\(d\) son \(\ge x\), pues cortar en uno menor daría un reloj más
corto. Los \(Z\) de los orígenes retirados son distintos. Si
coincidiesen dos, el menor sería una visita de reloj \(n\le k_u\)
para el mayor. Basta pues contar todos los posibles visitantes
en cada una de las a lo sumo dos fechas. Se aplica el recuento
anterior y se pasa al límite. No se divide por la proporción de \(E\).

Sea \(\rho=\lim_u a_u(E)\). En el intervalo de (1) tomar ahora
\(U\) máximo con \(M_U\le 2^L\). Así \(L-2\le k_U\le L\).
De (4) y el decaimiento geométrico,
\(a_U(E)-\rho=O(F(L))\). Para comparar \(A_{n,U}\cap E\) con
su densidad, empezar en \(A_{n,0}\cap E\) y descontar las
retiradas sucesivas. El error de contar una condición periódica
de densidad \(\delta\) y período \(P\) en un intervalo es a lo
sumo \(P\delta\), por el único tramo incompleto. Se pueden usar
los períodos \(m M_0\) y \(m M_{u+1}\). El error total es
\[
  O\left(m 2^n F(n)+m\sum_{u<U} M_{u+1}F(k_u)\right)
      = O(m X F(L)).                                            \tag{5}
\]
En efecto \(M_{u+1}<6\cdot 2^{k_u}\), los \(k_u\) crecen al
menos de uno en uno y \(\sum_{j\le L} 2^j F(j)\ll 2^L F(L)\).
Para la última desigualdad basta sumar
\(R^{j-L}(1+L-j)^{3/2}\). Aplicar el error de período sólo al
último nivel perdería este control.

### Separar el precio y el orden real en la misma ventana

En esta parte \(u=U,\ M=M_U,\ k=k_U\). Los lemas exactos están
en [MargenNatural](lean/MargenNatural.lean).

**Si \(H(x)>n\) y falla \(A_{n,U}\)**, se tiene
\(c_n(x)\ge2^{L-n}\). Todos los sitios hasta \(n\) valen al
menos \(x\). En un fallo de altura en \(i\), el factor de (2)
es a lo sumo \(1-2^{-i}\), luego \(c_n\ge c_i\ge x/2^i\).
Si se mantuvo la altura y hubo pase, su origen \(y\) es positivo
y \(\ge x\), luego \(\lambda<1\) y \(x\le\lambda(x+c_n)\).
Para \(p\le W\) la separación de 1 es al menos \(2^{-n}\).
Para \(p>W\) es al menos \(3^{-(p-W)}\) si \(d\ge n\),
y al menos \(1/2\) si \(d<n\). En ese segundo caso \(p>W\)
ya implica \(u\ge1\). En ambos la separación es al menos
\(3^{-u}\). Resultaría \(c_n\ge x/3^u\ge2^n\), imposible pues
\(c_n\le n/3\) en palabras altas. Aplicando el momento, el coste
es \(O(X F(n)2^{n-L})=O(XF(L))\).

**Si \(x\) está en \(A_{n,U}\) y \(H(x)\le n\)**, tomar la visita
de menor reloj \(d\) a \(Z\). Considerar primero \(d\le k\).
Como \(2^d\le M\) y \(n<x\), el argumento de F4-284 con
\(2^d(x+n)<2Mx\) da \(p\le W+u\). Luego \(\lambda>1\).
Si \(p\le W,\ d\le n\), la separación es al menos \(2^{d-n}\).
Si \(p\le W,\ d>n\), es al menos 1. En ambos casos
\(c_d(y)\ge(\lambda-1)x\ge2^d\), imposible por la ventana
\(c_d(y)\le p/3\). Por tanto \(p>W,\ d>n\) y
\[
        c_d(y)\ge x/3^{p-W}\ge 2^{L-d}.                         \tag{6}
\]
Esto prueba en particular que **no hay visita hasta \(n\)**
para ningún origen en \(A_{n,U}\). La misma comparación de dos
orígenes que en (4) da inyectividad de \(x\mapsto Z\) en todo
el conjunto actual, sin la hipótesis \(x\ge M(k+1)\).

Por cada \(d\le k\), los visitantes de (6) se cuentan con el
momento, pues desde el primer paso mantienen el piso \(X\).
La inyección permite sumar por visitantes y relojes, con coste
\(O(X\sum_{d\le k}F(d)2^{d-L})=O(XF(L))\). Para \(k<d\le L\)
basta el primer recuento, de coste \(O(XF(L))\).

### Visitas de reloj arbitrariamente grande

Queda \(d>L\). Sea \(U'\) el conjunto de imágenes por \(T^L\)
de los posibles visitantes \(0<y<2X\) que mantienen el piso
\(X\) desde el paso 1 hasta \(L\). Tiene \(O(XF(L))\) elementos.
Cada \(Z\) restante aparece en la trayectoria de uno de ellos
antes de la primera caída. Con \(q=L-n\), a lo sumo \(q|U'|\)
destinos fallan la supervivencia futura de \(q\) pasos, por
F4-286. Cada destino que la cumple prolonga la supervivencia
de **su propio origen** hasta \(L\), pues \(A\) ya la garantiza
hasta \(n\). Estos últimos orígenes son \(O(XF(L))\).
La inyectividad da en total \(O((1+L-n)XF(L))\) orígenes.
No se ha limitado la excursión ni la fecha \(d\) del visitante.

Junto con (5) queda (1) con \(\rho\). Para \(n,E\) fijos se obtiene
la densidad natural por suma en intervalos diádicos, usando el
resultado para intervalos parciales en el extremo superior y
despreciando un tramo inicial fijo. En efecto el error relativo
por octava tiende a cero. Esto identifica \(\rho=\rho_n(E)\)
sin intercambio supuesto de límites.

### Consecuencias para los 6800 padres

En cada padre la densidad absoluta con \(H>n\) es
\(\asymp F(n)\) por [F4-131](ESPERA_LIBRE.md), multiplicando la
densidad relativa por el inverso del módulo. También la de \(H=n\)
es de ese orden para toda fecha grande por [F4-169](ATOMOS.md).
Para transferir esta última, restar en (1) las cuentas con
\(H>n-1\) y \(H>n\). Se puede usar \(2m\) en la primera si el
filtro todavía depende del bit número \(n\). Fijar \(m=589824\)
y \(X=2^{a+n}\). Como \((a+2)2^{-(1-\beta)a}\to0\), se puede
elegir una sola vez \(a\) tan grande que los errores sumados
cuesten menos de la mitad de cada cota inferior. Así se obtiene
lo anunciado con \(K=2^a\), tomando el mínimo de las constantes
positivas de los 6800 padres. Para la cota del menor con \(H>n\)
las fechas pequeñas se absorben por monotonía.

También se conservan las condiciones adicionales de F4-169.
Para \(A>1,\ 0<\xi<1\) fijos, usar como \(E\) sólo la unión de
sus palabras elegidas a fecha \(n\), incluyendo la congruencia
ternaria fija. El filtro tiene período \(2^n3^B\). En esas
palabras, \(V=T^{n-1}x\) es par y tiene pendiente
\(2A<G_x\le C_K<2\xi(3/2)^k\) con las constantes de esa ficha.
La clase de \(V/2\) permite invertir \(k\) unos. Las palabras
anteriores a \(n\) conservan altura por la densidad positiva
de \(H>n-1\) en cada una. Así \(V\le C_K(x+n/3)\), el visitante
\(y=(2/3)^k(V/2+1)-1\) es positivo y menor que \(\xi x\)
uniformemente en nuestra ventana para \(n\) grande, y
\(T^n x>Ax\). El mismo extremo inferior para la primera reunión
es válido con esas condiciones y sin descenso previo.

### Simultaneidad con el mismo cociente

Fijar \(0<\epsilon<1\). Se pueden elegir constantes \(B,Q\),
independientes de \(n\), y para cada \(n\) grande un conjunto
\(\mathcal W_n\) de \(\gg N_n\) palabras de \(n-16\) paridades
comunes después de 16. Para una fracción al menos \(1-\epsilon\)
de los pares
\[
       (\omega,q)\in \mathcal W_n\times[Q,2Q)
\]
se cumple \(H(x_r)>n\) **a la vez para los 6800**
\[
 x_r=a_r+2^{16}3^B(v_{r,\omega}+2^{n-16}q),
 \qquad 0\le v_{r,\omega}<2^{n-16}.
\]
Aquí \(a_r\) son [los representantes](evidencia/118.csv) y el
resto \(v_{r,\omega}\) se elige para realizar \(\omega\) en
la fila \(r\). El cociente es común y los restos pueden cambiar.

En efecto, tomar [F4-265](ARBOL_COMUN.md) con error
\(\eta<\epsilon/(2\cdot6800)\), \(B\) suficientemente grande
para \(a_r<2^{16}3^B\), y todas las palabras de ese árbol a la
longitud indicada. Son \(\asymp N_n\). En cada palabra, los tritos
admitidos de \(v\) tienen medida al menos \(1-\eta\). El cambio de
coordenada entre \(v\) y \(q\) conserva la medida ternaria.
En cada precisión finita no hay pase directo en esos tritos.
Tampoco falla altura, pues un fallo produciría el pase de reloj
cero en esa fecha, que persistiría. Por el límite de (4), en la
progresión de cada palabra la densidad relativa con \(H>n\) es al
menos \(1-\eta\).

Poner \(D=3^B\) y aplicar (1) por padre con \(m=D\) a la unión de
sus palabras, sobre \(X=QD2^n\). Cada palabra aporta exactamente
\(Q\) enteros candidatos. La pérdida adicional en unidades de
\(Q|\mathcal W_n|\) es
\(O_D((1+\lfloor\log_2(QD)\rfloor)2^{-(1-\beta)\lfloor\log_2(QD)\rfloor})\).
Fijar \(Q\) grande para que sea menor que \(\eta\). Sumar las
pérdidas en las 6800 filas sobre el **mismo conjunto de pares**.

### Una subclase con bandas libres

Más generalmente, fijar \(J\ge16\), \(P=\{x=A+2^J3^B v\}\)
sobre enteros positivos con \(3^{w_J}>2^J\). Si en una fracción
ternaria positiva de \(v\) se cumple \(S\) de [F4-265](ARBOL_COMUN.md)
a toda precisión, el mismo argumento da
\(\rho_n(P)\asymp_P F(n)\) para \(n\) grande. Basta escoger en
su lema de prolongación común un error menor que la mitad de
esa fracción y usar las \(\gg N_{n-J}\) palabras prolongadas
con \(S\), conservando la parte de medida positiva. Para el
extremo superior basta el conteo de palabras altas. Por (1)
el mínimo \(x>1\) de \(P\) con \(H>n\) es \(O_P(2^n)\).
También sirve una subprogresión con esa propiedad. Aquí sí hace
falta controlar todas las precisiones, pues un visitante puede
usar más tritos que los de la casilla original.

### Alcance y reproducción

La demostración asintótica, el recuento inclinado y las
aplicaciones a los padres son escritos. Se reutilizan las pruebas
y controles de representantes de las fichas enlazadas. El núcleo
verifica las afirmaciones finitas indicadas en
[PrecioNatural](lean/PrecioNatural.lean), [UltimosAltos](lean/UltimosAltos.lean)
y [MargenNatural](lean/MargenNatural.lean), con
[consulta de axiomas y reproducción](evidencia/natural/axiomas.txt).
Los tres cruces numéricos son externos. No se han añadido casillas
cubiertas en el corte fijo de 373 bits.

```bash
bash control/comprobarNatural.sh datos
bash control/comprobarNatural.sh formal
```
