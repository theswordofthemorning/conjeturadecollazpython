# Vicuñas y Ratón · Las dos paridades antes de leer el bit

[Final desde el 2](FINAL_DOS.md) · [Primera fecha](ATOMOS.md) ·
[El corte de 373 bits](CORTE_197.md)

Para el atajo \(T\) se divide por dos en el par y se aplica
\((3n+1)/2\) en el impar. En el auxiliar \(F\) se cambia el signo
del 1. Trabajamos con enteros positivos, continuando después de 1,
y usamos \(T(-n)=-F(n)\) en los cálculos intermedios.
Los relojes parten de cero. \(H(x)\) es la primera fecha de \(T^i x\)
alcanzable por un menor positivo en cualquier plazo, \(D(x)\) la
primera caída estricta por debajo de \(x\). Un mínimo vacío vale infinito.

## F4-170. El otro visitante

Si \(V+2=3^{3h+1}u,\ h,u\ge1\), entonces
\[
 b=2^{3h}u-1,\qquad c=2^{3h}3^{h+2}u-5
\]
son positivos, \(b<c\), y
\[
 T^{3h}b=(V-1)/3,\qquad T^{3h}c=3V+1 .
\]
El primero sigue una racha de unos. Para el otro se usa el ciclo
\(5,7,10,5\) de \(F\) de peso dos. En \(3h\) pasos, la suma
con el recorrido de 5 pasa de \(8^h3^{h+2}u\) a
\(9^h3^{h+2}u=3(V+2)\). La divisibilidad inicial por \(2^{3h}\)
fuerza la igualdad de paridades en toda la suma. Es la regla de
[traslado](HUELLAS.md).

* Si \(V\) es par, \((V-1)/3\) es impar y llega a \(V/2\).
* Si \(V\) es impar, \(3V+1\) es par y llega a \((3V+1)/2\).

En los dos casos tenemos un visitante de \(TV\) de reloj \(3h+1\).
[AmbasDos](lean/AmbasDos.lean) incluye el paso a la primera cita
si en \(V\) aún no se tenía ninguna y \(c<x\).

## F4-171. Menos cifras y una sola pendiente

Basta en realidad
\[
        V+2=3^{2h-1}u,\qquad h\ge2,\quad u\ge1.
\]
Ahora sirven
\[
                  b=8^h u-2^{h+2},\qquad c=8^h u-5 .             \tag{1}
\]
Los dos resultados en fecha \(3h\) se conservan. Para \(c\),
la suma con el ciclo llega a \(9^hu=3(V+2)\). Para \(b\),
el auxiliar \(2^{h+2}\) entra en 1 en \(h+2\) pasos y permanece
allí \(2h-2\) más, cada uno impar. La suma llega a \(3^{2h-2}u\).
Por tanto, tomando \(y=b\) si \(V\) es par e \(y=c\) si es impar,
\[
       T^{3h+1}y=TV,\qquad 0<y\le c<3(8/9)^h(V+2).             \tag{2}
\]
La condición exacta en el borde \(h=1\) es \(u>1\) para que
\(b>0\). Si \(u=1\) se obtiene cero. [DobleDos](lean/DobleDos.lean)
usa el índice \(h-1\) y da la prueba universal, también de la
comparación \(y d<x\) si \(V+2\le Cx,\ 8^hCd\le3^{2h-1}\) con
\(d\ge1\) entero. El coste de \(2h-1\) cifras viene de los dos
impares por vuelta del ciclo de 5.

## F4-172. Casillas enteras y primeras citas en ambas mitades

Fijar \(A>1,\ 0<\xi,\varepsilon<1\). En cada uno de los 6800
padres \(x=P_r(t)=r+589824t,\ t\ge0\), para cada \(j\)
suficientemente grande hay \(\gg N_j\) clases **enteras** de
\(t\bmod2^{j-17}\) con las propiedades siguientes. Aquí
\[
 \alpha=\log_3 2,\quad p=1-\alpha,\quad
 R=\alpha^{-\alpha}p^{-p},\qquad N_j=R^j/(j+1)^{3/2}.
\]

1. Todos sus miembros tienen \(H(x)\le j,\ D(x)>j\) y
   \(T^j x>Ax\). Hay un mismo plazo \(3h+1\) tal que en
   esa fecha llega un visitante \(0<y<\xi x\) con ese plazo.
   No hace falta fijar cifras ternarias de \(t\).
2. En cada una de sus dos mitades binarias, al fijar además
   \(t\equiv t_0\bmod3^{B-2}\) de [F4-168](ATOMOS.md), la
   densidad natural relativa de \(H(x)=j\) es al menos
   \(1-\varepsilon\). Así, incluso sin esa última condición
   ternaria la densidad dentro de **cada mitad** es al menos
   \(3^{2-B}(1-\varepsilon)\).

\(B,h\) pueden elegirse comunes a las 6800 filas y a todas las
fechas grandes. El \(t_0\) depende del padre.

**Prueba.** Elegir \(B,J,J'\) como en F4-168, aumentando el mínimo
de \(K=J+1+J'\) para que \(G_x>\max(2A,D_0)\), y tomar \(J\ge2\).
En todas las palabras
\(P\omega\sigma\) retenidas el sitio \(V=T^{j-1}x=G_xx+b_x\)
satisface
\[
                       V+2\le C_K x                              \tag{3}
\]
con \(C_K\) independiente de \(k,m\). En efecto \(G_x\) está
acotado superiormente, el término normalizado anterior a
\(\omega\sigma\) es menor que \(2^{17-W}\) y el sumando final
\(b_{\omega\sigma}\) está acotado por F4-167. Son propiedades de
la palabra, válidas en toda la clase binaria, desde su primer miembro
positivo.

Los primeros 16 prefijos tienen ganancia \(>1\) en los 6800 padres
[según las comprobaciones del corte](CORTE_197.md). También se
deduce de F4-131, pues una ganancia menor que 1 daría una caída
salvo finitos casos y la igualdad no es posible a tiempo positivo.
En \(P\) se conserva la cota por \(J\ge2\). En \(\omega\sigma\)
cualquier sufijo tiene ganancia \(\le D_0\), incluida la palabra
vacía. Así la ganancia del prefijo complementario desde \(x\)
es \(\ge G_x/D_0>1\). En el paso siguiente \(TV\ge V/2>Ax\).
Esto garantiza la ausencia de caída en toda la clase.

Elegir \(h\) grande con \(3(8/9)^h C_K<\xi\) y tomar \(k=2h-1\)
en la construcción de \(\sigma\). Para todo \(x\) en la clase
se cumple \(3^k\mid V+2\). La fórmula (2) da el encuentro tanto
si \(V\) es par como si es impar. La cuenta de F4-168 con
\(m=j-17-K-L\) da \(\gg N_m\gg_{K,L}N_j\) clases de \(v\).
Cada una fija un resto distinto de \(t\) porque
\(t=t_0+3^{B-2}v\). Las dos mitades corresponden a las dos
paridades de \(V\), por la pendiente impar al levantar un período.
La libertad de fijar bits adicionales en (6) de [Átomos](ATOMOS.md)
prueba el segundo punto. El paso de «sin cita hasta \(j-1\)» a
«primera cita en \(j\)» usa el primer punto.

## F4-173. Cuántas casillas pierden las dos mitades

Sea \(S_j(r)\) el número de clases de \(t\bmod 2^{j-16}\) en
las que **algún** \(x=P_r(t)\) tiene \(H(x)>j\). Un solo entero
basta para contarlas. Para cada padre, al tender \(j\) a infinito,
\[
           S_j(r)\asymp N_j,\qquad 2S_{j-1}(r)-S_j(r)\asymp N_j.
\]
También es de orden \(N_j\) el número de clases contadas en
\(S_{j-1}\) que pierden **los dos** hijos en el paso siguiente.
En efecto F4-172 da esa cota inferior y al aplicarlo una fecha
después da la de \(S_j\). Toda prolongación viva viene de una
clase viva, por la monotonía de la falta de cita en el plazo.
Sólo hace falta probar \(S_j\ll N_j\).

Hay a lo sumo \(j\) clases cuyo único testimonio disponible es
menor que \(j\). Si el testimonio \(x\ge j\) no tiene cita hasta
\(j\), entonces para \(i\le j\)
\[
  x\le T^i x=\frac{3^{w_i}}{2^i}x
       \prod_{\substack{0\le t<i\\ T^t x\ {\rm impar}}}
               (1+1/(3T^t x))
       \le \frac{3^{w_i}}{2^i}x\exp(1/3).
\]
De aquí \(w_i-\alpha i\ge-1/(3\log 3)>-1\) con logaritmo natural.
Por la [cota de paseo detenido](ATOMOS.md), partiendo una unidad
más arriba, el número de palabras con ese suelo es \(O(N_j)\).
En detalle, al terminar en \(w_j=\lfloor\alpha j\rfloor+d\) con
\(d\ge0\), se tiene probabilidad \(O((1+d)(j+1)^{-3/2})\),
y el recíproco de la masa por palabra es
\(O(R^j(p/\alpha)^d)\). Se suma en \(d\). Palabras iguales dan
el mismo resto de \(x\bmod2^j\), y en el padre el mismo resto
de \(t\bmod2^{j-16}\).

Aquí se cuenta con un **plazo para el origen**. La cuenta de
[F4-162](PENDIENTE.md) admite pruebas que dan citas posteriores
a ese plazo. Una clase con \(H>j\) todavía puede estar cubierta
por una de esas pruebas. La diferencia tampoco da la distribución
de \(H\) en densidad natural. Para esa distribución véase F4-169.

## F4-174. Hacer pequeño el visitante al crecer la fecha

En F4-172 se puede dejar \(h\) variable si se conserva \(m\)
suficientemente grande. En efecto \(d_k\le6k\) y para compensar
\(\eta=3^k/2^{d_k}\) bastan \(8k\) impares, ya que
\(3^9>2^{14}\). Luego \(L\le14k\). Los números de clases y las
proporciones se controlan con constantes independientes de \(h\)
al usar \(N_m\) en vez de \(N_j\). Para \(h=h(j)\) grande y
\(j-17-K-14(2h-1)\) suficientemente grande, en cada padre
\[
 \Pr\!\left(\begin{array}{c}
 H(x)=j,\quad D(x)>j,\quad T^jx>Ax,\\
 \exists\,0<y<3C_K(8/9)^h x,\quad T^{3h+1}y=T^jx
 \end{array}\right)
   \gg \frac{N_j}{2^j}R^{-28h}.
\]
En efecto \(N_m/N_j\ge R^{-17-K-L}\). La densidad existe porque
con \(j,h\) fijos los requisitos adicionales son comparaciones
afines y congruencias en un número finito de palabras. Por ejemplo,
si \(h\to\infty,\ h=o(j)\), se puede hacer tender la razón
\(y/x\) a cero sin cambiar la tasa exponencial en \(j\).
También se puede requerir \(D(x)>j+b\) para cualquier \(b\)
fijo, tomando \(A>2^b\).

**Alcance.** Las tasas son pruebas escritas con las premisas
y controles de [Átomos](ATOMOS.md). Lean certifica las identidades
puntuales y las implicaciones con sus hipótesis. Esta cuenta
produce clases distintas a cada profundidad. No excluye que
un entero fijo pueda tener \(H(x)=\infty\).
