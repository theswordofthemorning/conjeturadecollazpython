# Perdices · Cuántas veces se puede regresar bajo un techo

F4-52 a F4-56 · 19 de diciembre de 2026 · [Estado](ESTADO.md)

**Se pueden contar también las visitas separadas por excursiones.**
Para el atajo \(T(x)=x/2\) en pares y \((3x+1)/2\) en impares, incluido
el paso desde 1, sean
\[
 M(h,k)=\#T^k([0,2^h)\cap\mathbb N),\qquad
 p=\log_3 2,\qquad \beta=H_2(p)=0{,}94995552718\ldots .
\]
Aquí \(H_2\) es la entropía binaria en bits. Existe un reloj común
\(K_H=O(H\log(H+2))\) tal que, para todo \(k\ge K_H\),
\[
 M(H,k)\ \ll\ \frac{2^{\beta H}}{(1+H)^{3/2}}.                    \tag{1}
\]
La constante es absoluta. La regla finita está probada en Lean. El paso
asintótico de (1) es una **demostración escrita**. Los dos recuentos
externos dan, por ejemplo, \(K_{512}=6369\) y un techo inferior a
\(2^{485}\), a lo sumo 5306 imágenes por cada \(10^{12}\) entradas.

## A qué conjuntos se aplica

Si hasta ese reloj se distinguen las imágenes de los miembros de un
conjunto, su número bajo el techo no supera (1). En una órbita inyectiva
sumar \(k\) a dos fechas distintas conserva la distinción. Se pueden
escoger **todas** las fechas bajo el techo, incluso si se salió de él
entre visitas. También se puede tomar la unión de todos los puntos
periódicos y una trayectoria inyectiva por cada clase sin repetición.
Sobre los ciclos el mapa es una permutación y clases diferentes nunca
se reúnen. Para una colección infinita basta restringirla al intervalo
finito antes de comparar.

En cualquier conjunto positivo \(E\) cuyas parejas distintas nunca se
reúnen a reloj igual,
\[
 \sum_{x\in E}x^{-\beta}\ll1,\qquad
 \sum_{\substack{x\in E\\ x\ge X}}\frac1x
 \ll\frac{X^{\beta-1}}{(1+\log X)^{3/2}}\quad(X\ge1).
\]
Sumar (1) en \([2^i,2^{i+1})\) da una serie en \((1+i)^{-3/2}\)
en la primera suma y un factor geométrico adicional en la segunda.
En particular si \(m\) es el mínimo de una clase sin repetición y \(v\)
su [permanente](../zorro20261213/victus3_20261218/PERMANENCIA.md),
\[
 0\le v-m\ll m^\beta/(1+\log m)^{3/2}.
\]
En efecto, en un encuentro el precio de \(v\) es al menos el de \(m\).
Dividir la altura común por el precio de \(m\) da un valor al menos
\(v\) y a lo sumo \(m\exp(\sum_x 1/(3x))\), sumando sobre la ruta de
\(m\) antes de la cita. Cada paso impar añade un factor \(1+1/(3x)\).
Son valores distintos y todos son al menos \(m\). Se aplica la segunda
suma y \(e^u-1\ll u\) para \(u\) acotado y no negativo.

El control [F4-52](evidencia/52.txt) recuerda por qué importa qué se
conserva al dar un paso. Visitar 11 distingue 11 de 17 aunque se
reúnen. Véase [Bloques](../zorro20261213/cruce20261218/BLOQUES.md).
Aquí se usa inyectividad al reloj de observación. Un prefijo que de
momento tenga valores distintos puede perderla. [Longitud de
prefijos](../zorro20261213/LONGITUD_PREFIJOS.md) trata tramos
consecutivos distintos, incluso de una ruta que terminará repitiendo.
[Colisiones](../perdices20261007/COLISIONES.md) da otra cota para
trayectorias inyectivas. (1) permite infinitos términos muy separados.
Siguen abiertas la fuga, los ciclos ajenos y las 6800 casas.

## La regla finita

Para un ancho inicial \(H\) construir filas de \(h=0\) a \(H\). Poner
\[
 b_h=4+\lfloor(H-h)/4\rfloor,\qquad
 a_j=b_h+2\lfloor\log_2(1+\min(j,h-j))\rfloor\quad(0\le j\le h).
\]
En cada fila \(a_j\) se fija antes de mirar palabras. Sea \(w_j\)
el número de entradas impares en los primeros \(j\) pasos. Detener
una palabra en el primer \(j\) con \(3^{w_j}2^{a_j}\le 2^j\).
Sean \(B_j\) los números de palabras de longitud \(j\) aún vivas
en esa fila, \(B_0=1\), \(J_h=\{1\le j\le h:B_j<2B_{j-1}\}\).
Definir \(C_0=1,\ K_0=0\) y para \(h>0\)
\[
 C_h=\min\left(2^h,B_h+\sum_{j\in J_h}C_{h-a_j}\right),\qquad
 K_h=h+K_{\max(0,h-b_h)}.                                        \tag{2}
\]

Los \(2^h\) orígenes dan todas las palabras de longitud \(h\) una vez.
Si hay un primer corte en \(j\), entonces \(a_j\le j\) y para \(x<2^h\)
se cumple \(T^j x<3^{w_j}2^{h-j}\le2^{h-a_j}\). Se pagan juntas
todas las imágenes de esa fecha con el presupuesto del ancho menor.
El reloj sigue hasta \(k\) para todos. Los \(K_h\) crecen porque
\(b_h\) no crece, así que \(j+K_{h-a_j}\le K_h\).
Por inducción, \(M(h,k)\le C_h\) para \(k\ge K_h\).
Al retroceder en la fórmula de \(K\), cada paso antes del último
aumenta \(D=H-h\) en al menos \((D+13)/4\). Por tanto
\(K_H\le H(1+\log_{5/4}(1+H/13))\).

* [Regresos](lean/Regresos.lean) prueba la inclusión por fechas.
  [PalabrasBarrera](lean/PalabrasBarrera.lean) cuenta palabras.
  [PrimerCruce](lean/PrimerCruce.lean) prueba `exactas`, `presupuesto`,
  `sitios` y `orbita` para tablas que cumplen las desigualdades finitas.
  [Axiomas](evidencia/axiomas.txt).
* [Ensayo con base fija](evidencia/53.txt). En (2), [propagar las
  palabras vivas](control/regresos.py) y [restar descendientes de
  los primeros cortes](control/barrera.py) dan las mismas filas.
  [Tabla](evidencia/55.csv) y [redondeos hacia arriba](evidencia/55.txt).
  Se comparan además los valores físicos hasta ancho 16.

## Demostración de la estimación

**Permanencia con borde logarítmico.** Para contar palabras usar bits
independientes con probabilidad \(p\) de uno. Es una ley auxiliar de
conteo. Sea \(S_i=w_i-pi\), \(Z=S\) o \(-S\). Para \(A,c\ge0\)
\[
 \Pr(Z_i>-A-c\log_2(1+i),\ 1\le i\le n)
 \ll_c (1+A)/\sqrt n\qquad(n\ge1).                              \tag{3}
\]
Sea \(\tau\) la primera fecha que viola la condición, infinita si
no existe. La [cota de borde constante](../zorro20261213/LONGITUD_PREFIJOS.md)
aplicada hasta \(i\) con altura \(A+c\log_2(1+i)\) da
\(\Pr(\tau>i)\ll_c(1+A+\log(1+i))/\sqrt{1+i}\).
Sumar contra los incrementos de \(\log_2(1+i)\), de orden
\(1/(1+i)\), da \(E\log_2(1+\min(\tau,n))\ll_c1+A\).

Basta \(A\le\sqrt n\). Parar en \(\sigma\), la primera entre \(\tau\),
el alcance de \(+\sqrt n\) y \(n\). Los incrementos son centrados,
independientes y de módulo a lo sumo uno. Por la expansión de las
sumas detenidas \(E Z_\sigma=0\) y
\(E Z_\sigma^2=p(1-p)E\sigma\). La parte negativa de \(Z_\sigma\)
no excede \(A+1+c\log_2(1+\min(\tau,n))\). Su esperanza y la de la
parte positiva son \(O_c(1+A)\). Como \(|Z_\sigma|\ll_c\sqrt n\),
resulta \(E\sigma\ll_c\sqrt n(1+A)\). Para sobrevivir hasta \(n\)
hay que tocar arriba o parar en \(n\). Las probabilidades quedan
acotadas por \(E(Z_\sigma)_+/\sqrt n\) y \(E\sigma/n\), lo que da (3).

**Palabras vivas.** Escribir \(\kappa=p\log_2(p/(1-p))\).
Para una superviviente se tiene \(S_i>-p a_i\). Agrupar por
\(S_h\in[-p b_h+m,-p b_h+m+1)\), \(m\ge0\) entero.
En el primer tercio se cumple
\(S_i>-p b_h-2p\log_2(1+i)\). En el último, leído al revés,
\(S_{h-i}-S_h>-m-1-2p\log_2(1+i)\). Cada extremo tiene
\(\lfloor h/3\rfloor\) pasos. Son independientes. Dados ambos extremos,
en el centro cabe a lo sumo un peso. Su probabilidad es \(O(h^{-1/2})\)
por el máximo de la binomial con \(p\) fijo, usando Stirling.
Con (3) la probabilidad del grupo es
\(O((1+b_h)(2+m)/(1+h)^{3/2})\), ampliando la constante para \(h<3\).

Cada palabra de peso \(w\) tiene probabilidad
\(2^{-\beta h}(p/(1-p))^{w-ph}\). Al pasar a cantidad de palabras
aparece el factor superior
\(2^{\beta h+\kappa b_h}((1-p)/p)^m\).
Sumando la serie geométrica con el factor \(2+m\),
\[
 B_h\ll(1+b_h)2^{\beta h+\kappa b_h}/(1+h)^{3/2}.                 \tag{4}
\]

**Inducción en el ancho.** Poner \(\lambda=3/16\) y
\(F_h=2^{\beta h+\lambda(H-h)}/(1+h)^{3/2}\).
Se usa \(\beta>0{,}94\), \(\kappa<1/2\). Se comprueban con
\(1/2<p<631/1000\), monotonicidad de la entropía en ese intervalo y
las comparaciones enteras
\(2^{1000}<3^{631}\),
\(2^{940}631^{631}369^{369}<1000^{1000}\) y
\(631^{631}<2^{500}369^{631}\).
Por (4), \(B_h/F_h\) queda uniformemente acotado ya que
\(\kappa/4<\lambda\).
El coste relativo de los hijos de (2) es
\[
 \sum_{j\in J_h}2^{-(\beta-\lambda)a_j}
       \left(\frac{h+1}{h-a_j+1}\right)^{3/2}.
\]
Cuando \(a_j>\sqrt h\), la suma parcial está acotada por
\(h(h+1)^{3/2}2^{-3\sqrt h/4}=o(1)\).
En los demás términos el paréntesis elevado vale \(1+o(1)\) de
manera uniforme. Para \(a_j=b_h+2r\) hay a lo sumo \(2\cdot2^r\)
fechas. Como \(b_h\ge4\) y \(\beta-\lambda>3/4\), el límite superior
de la suma completa es a lo sumo
\[
  \frac{2\cdot2^{-3}}{1-2^{-1/2}}<1.
\]
Desde un ancho fijo los hijos consumen entonces a lo sumo una
fracción \(\rho<1\) de \(F_h\). Tomar una constante \(L\) que domine
\(B_h/((1-\rho)F_h)\) allí y \(2^h/F_h\) para los anchos pequeños.
La inducción en (2) da \(C_h\le L F_h\) para todo \(h\le H\).
La fila \(h=H\) prueba (1).
