# Aportes de los ciclos y las clases sin repetición

F4-106 a F4-108. Pruebas escritas, salvo los ingredientes de
[Inversa](INVERSA.md) que allí se especifican. Se usa \(T\) sobre
positivos, con \(T(2x)=x,\ T(2x+1)=3x+2\) y \(T(1)=2\).
Una clase de reunión permite relojes independientes desde cero.
Cada clase desemboca en un solo ciclo o contiene sólo trayectorias
inyectivas. En el segundo caso se llama aquí clase de fuga. La órbita
sale de cualquier intervalo finito de forma definitiva.

Con \(M_d\) y \(W_d\) de [Inversa](INVERSA.md), sea
\[
 g(x)=\begin{cases}\log(1+1/(3x)),&x\text{ impar},\\0,&x\text{ par},\end{cases}
 \quad B_d(y)=\log\frac{2^d y}{M_d(y)},\quad
 \delta_d(y)=B_{d+1}(y)-B_d(y)=\log(1+W_d(y)).
\]
Todos los logaritmos sin base son naturales. \(B_d(y)\) es el máximo
de \(G_i(x)=\sum_{j<i}g(T^jx)\) para \(T^i x=y,\ i\le d\).
La fecha exacta \(d\) sirve por extensión con pares. En una clase de
fuga \(C\) definir
\[
 L_C=\sup_{x\in C}\sum_{j\ge0}g(T^j x).
\]
Esa suma y el supremo son finitos por la cota de
[ColaTreinta.total](lean/ColaTreinta.lean) con \(n=0\), aplicada
a cada prefijo, y \(0\le g(x)\le1/(3x)\).

[Banthia, diciembre de 2026](https://github.com/anotb/collatz-density/blob/d104e8cc9b8bd33614faaa736a50347ec5e76ca7/cycles/README.md)
acota la razón de divisiones a impares en cualquier vuelta ajena,
con hipótesis de verificación finita. En [F4-206 a F4-212](CICLOS_Y_ENCUENTROS.md)
se usa su función de coste, que resta una tarifa por impar al total
de los \(g\). Aquí cada periodo aporta su suma completa de \(g\).

## Un producto que distingue los dos obstáculos

Existe el límite
\[
 \boxed{\displaystyle
 \lim_{d\to\infty}\sum_{1\le y\le2^d}\delta_d(y)
    =\sum_{\text{ciclos }P}\log\frac{2^{|P|}}{3^{w(P)}}
      +\sum_{\text{clases de fuga }C} L_C .}                     \tag{1}
\]
Ambas series convergen. En \(w(P)\) se cuentan los impares de una
vuelta. Un ciclo da un sumando positivo, pues contiene un impar.
Toda fuga también, pues un entero positivo no puede dividirse por
dos para siempre. El ciclo \(1,2\) da \(\log(4/3)\).
Por tanto Collatz equivale a
\[
              \lim_{d\to\infty}\prod_{1\le y\le2^d}
                      \frac{2M_d(y)}{M_{d+1}(y)}=\frac43 .
\]
El producto de los dos factores en 1 y 2 ya vale \(4/3\) para todo
\(d\). En dos pasos el mayor producto posible es \(4/3\).
Si se sale de 1, sólo uno de los dos pasos aporta, y fuera de 1
el producto es a lo sumo \((10/9)^2\). La llegada a 1 termina en par.
Así los máximos a 1 y 2 se alcanzan recorriendo el ciclo y tienen
respectivamente \(\lfloor d/2\rfloor\) y \(\lceil d/2\rceil\) pagos.
La ventana completa de (1) no tiene por qué ser monótona.

### A. Recortar los orígenes

Poner \(f_d(x)=[G_{d+1}(x)-B_d(T^{d+1}x)]_+\).
Por usar el sufijo desde \(Tx\), \(0\le f_d(x)\le g(x)\).
Prolongar por el mismo último paso el camino que realiza \(B_d\)
muestra \(f_{d+1}(x)\le f_d(x)\). Además
\[
                  \delta_d(y)=\max_{T^{d+1}x=y} f_d(x).
\]
Si sólo se toman \(1\le x<2^r\), sumando los máximos por destino
se obtiene \(S_d(r)\). Se usa cero ante el conjunto vacío.
Es no creciente en \(d\), ya que las coincidencias de destinos se
conservan y los pagos individuales no aumentan. Para \(r\) fijo
todos esos destinos están en la ventana de (1) desde cierta fecha,
por \(T^{d+1}x+1\le(3/2)^{d+1}(x+1)\).

En el exceso sobre \(S_d(r)\), elegir por destino un solo ganador
\(x\ge2^r\). Como \(T^{d+1}x\le2^d\), se tiene \(x\le2^{2d+1}\).
Para \(2^h\le x<2^{h+1}\), poner \(k=\lceil(h+1)/2\rceil\le d+1\).
Las imágenes por \(T^k\) de los elegidos son distintas.
Con \(w=w_k(x)\le3k/5\), la imagen es inferior a
\(3^w2^{h+1-k}\), de modo que hay a lo sumo
\(2^{h+1}(27/32)^{k/5}\) posibilidades.
Para los otros, usar la suma de [CuentaTreinta](lean/CuentaTreinta.lean)
sobre \(2^{h+1-k}\) periodos de paridades. La carga de cada uno es
\(3^w2^{k-w}\ge108^{k/5}\), de modo que su cantidad es a lo sumo
\(2^{h+1}(3125/3456)^{k/5}\).
Ambas bases son inferiores a \((99/100)^{10}\).
El pago por sitio es a lo sumo \(1/(3\cdot2^h)\).
Para cada \(r\) y todos los \(d\) suficientemente grandes,
\[
 0\le\sum_{y\le2^d,\ y>0}\delta_d(y)-S_d(r)
        \le\tfrac{400}3 (99/100)^r .                            \tag{2}
\]
Con esto se puede tomar primero \(d\to\infty\) en cada conjunto
finito y luego \(r\to\infty\). La cota es uniforme para las
contribuciones omitidas y prueba que el límite es finito.

### B. Cada clase por separado

En el límite de un conjunto finito de orígenes, agruparlos por reunión
**a reloj igual**. Si alguna vez se reúnen así, coinciden para todo
reloj posterior. Las demás parejas nunca coinciden. Por ello, el límite
del recorte es la suma de los máximos de \(f_\infty(x)=\lim_d f_d(x)\)
por esos grupos. Al crecer \(r\) se obtiene la suma de los supremos
de todos los grupos, pues los pagos son no negativos.

Para una clase con ciclo, cada grupo a reloj igual tiene exactamente
un punto de ese ciclo. En cada destino cíclico, para \(d\) grande,
el último paso de un camino óptimo tiene que venir del ciclo. Un
predecesor fuera del ciclo sólo admite llegadas con entradas distintas,
cuyo \(B_d\) está uniformemente acotado. En el ciclo \(B_d\) tiende
a infinito por repetición. Por consiguiente, en el ciclo
\(B_{d+1}(Ty)=B_d(y)+g(y)\) desde alguna fecha común, y la suma
de los incrementos es entonces el logaritmo de una vuelta.

Para ver que esa suma es precisamente la de los grupos recortados,
fijar primero un recorte. Todas sus llegadas de esa clase están en
el ciclo para \(d\) grande, lo que da la desigualdad superior.
Para la inferior, en el ciclo hay a lo sumo \(|P|\) ganadores omitidos
y cada uno aporta a lo sumo \(1/(3\cdot2^r)\). Dejar crecer \(r\).

En una clase de fuga, fijar \(m\in C\). A \(x\in C\) asignar la
coordenada \(t(x)=a-b\) si \(T^b x=T^a m\).
Es única por inyectividad, crece en uno al aplicar \(T\) y toma
todos los enteros por duplicación hacia atrás. Los grupos a reloj
igual son exactamente los niveles de \(t\). Poner
\[
 U_l=\sup_{t(z)\ge l}G_\infty(z),\qquad G_\infty(z)=\sum_{i\ge0}g(T^i z).
\]
Para \(t(x)=l\), \(B_d(T^{d+1}x)\to U_{l+1}\).
Toda llegada permitida parte de nivel al menos \(l+1\).
Recíprocamente, cualquier \(z\) de esos niveles alcanza el destino
desde alguna fecha en adelante, con el número de pasos desde \(z\)
tendiendo a infinito y sin exceder \(d\). Se puede completar con pares.
Así, el supremo de \(f_\infty\) en el nivel \(l\) es \(U_l-U_{l+1}\).
Cuando \(l\to-\infty\), \(U_l\to L_C\).
Cuando \(l\to+\infty\), \(U_l\to0\), pues todos los enteros menores
que un techo fijo tienen coordenadas acotadas en la clase y
[ColaTreinta.total](lean/ColaTreinta.lean) hace arbitrariamente
pequeño el coste de una trayectoria que evita ese techo.
La suma telescópica da \(L_C\) y concluye (1).

## Contar destinos a un umbral fijo

Considerar \(A_d(y)=1-e^{-B_d(y)}=C_d(y)/(2^dy)\) y
\[
             N_d(t)=\#\{y\ge1:A_d(y)>t\},\qquad 0<t<1 .
\]
Cada \(N_d(t)\) es finito, por ejemplo porque \(C_d(y)\le3^d-2^d\).
También se puede
calcular la versión \(J_d(t)\) que sólo admite caminos que visitan
su destino **por primera vez**. Con \(s=-\log(1-t)\), se exige
\(G_i(x)>s,\ i\le d,\ T^ix=y\) y \(T^j x\ne y\) para \(j<i\).
Para cada \(t\) fijo existen enteros \(a_t,b_t\) tales que, desde
alguna fecha en adelante,
\[
 J_d(t)=a_t d+b_t,\qquad
 a_t=\#\{C\text{ de fuga}:1-\exp(-L_C)>t\}.                      \tag{3}
\]
La desigualdad del umbral es estricta, incluso cuando el supremo
coincide con el umbral.

**Prueba.** Toda primera llegada tiene entradas distintas.
Por [ColaTreinta](lean/ColaTreinta.lean) un camino que aporta más de
\(s\) debe tocar una entrada de un conjunto finito común \([1,R)\).
Los destinos periódicos que cuentan en \(J_d(t)\) están, por tanto,
en una lista finita de ciclos y su recuento termina por ser constante.
Para los destinos no periódicos todas las llegadas son primeras.

Los destinos no periódicos contados pertenecen a las órbitas futuras
de los menores que \(R\), una unión finita. En una clase de fuga,
todas esas órbitas se reúnen tras segmentos iniciales finitos.
Si \(L_C>s\), añadir una trayectoria que ya haya acumulado ese coste
y tomar una cola común \(y_i=T^i y_0\) en la que todos los destinos
superen el umbral con suficiente reloj. Si \(L_C\le s\), no hay
ningún destino de la clase que contar.

Sea \(\tau(y_i)\) la menor longitud que supera el umbral. Se cumple
\(\tau(y_{i+1})\le\tau(y_i)+1\), puesto que el siguiente paso
no quita coste. Además \(\tau(y_i)-i\) tiene cota inferior. En efecto,
todo testigo visita algún \(z<R\) y requiere desde allí exactamente
\(t(y_0)+i-t(z)\) pasos. La sucesión entera no creciente
\(\tau(y_i)-i\) termina por ser constante. Cada cola que cruza añade
por tanto un destino por unidad de reloj desde cierto momento.
Los segmentos iniciales y los tramos antes de los ciclos sólo cambian
la constante. Esto da el recuento indicado.

**Separación puntual.** [Producto](PRODUCTO.md) permite reconocer
los destinos periódicos por
\[
               y\text{ periódico}\quad\Longleftrightarrow\quad
                    \exists d,\ A_d(y)>2/7 .
\]
Para un \(y\) no periódico, cualquier camino que llegue a él carece
de repetición y de entradas iguales a 1. Así \(P<7/5\).
Para un punto periódico se pueden completar tantas vueltas como haga
falta. Si hubiera infinitos ciclos, (1) todavía controla el crecimiento
de la contribución periódica a \(N_d(t)\), que permite repeticiones. En concreto, si el destino
es periódico y alcanza \(s\), el coste obtenido antes de entrar por
primera vez en el ciclo o bien supera \(s/2\), y entonces parte de
una de las clases de un conjunto finito de orígenes, o bien la parte
cíclica cuesta más de \(s/2\). En cada ciclo, sumando sobre todos
sus destinos, el coste de los últimos \(d\) pasos dentro del ciclo es
\(d\) veces el logaritmo de una vuelta. Por (1) la suma de estos
logaritmos fuera de una lista finita se hace arbitrariamente pequeña.
Las clases de la lista sólo tienen un número finito de puntos periódicos.
De ahí
\[
           \lim_{d\to\infty}N_d(t)/d=a_t
\]
sin ninguna hipótesis sobre el número de ciclos.

## Contraste con un mapa de control

[contrasteFlujo](control/contrasteFlujo.py) permite inicios de longitud
cero y hace un máximo sobre caminos de longitud a lo sumo \(d\).
En este ejemplo artificial se asigna a cada paso un multiplicador
\(e^{g(x)}\). Hay ciclos \(1,2\) y \(3,4,5\) con productos \(4/3\) y
\(21/16\). Las entradas 6 y 7 desembocan en el segundo.
Desde \(x\ge10\), el paso es \(x\mapsto x+2\) con multiplicador
\((x+2)^2/(x(x+4))\), de producto infinito \((x+2)/x\).
Se añaden \(8\to10\) con factor \(5/4\) y \(9\to12\) con \(7/5\).
En la clase par gana la ruta desde 9 con \(49/30\), por encima del
\(3/2\) desde 8. En la impar gana el \(13/11\) desde 11.

Con ventana \(1\le y\le4d+13\), para \(d\ge6\) el producto de
incrementos se comprueba también por telescopaje como
\[
 \frac43\frac{21}{16}\frac{49}{30}\frac{13}{11}
            \frac{2d+12}{2d+14}\frac{2d+13}{2d+15}.
\]
El límite es \(4459/1320\). Para \(t=1/10,2/13,1/5,1/2\)
los incrementos del recuento acaban siendo \(2,1,1,0\).
En \(2/13\) el límite de la rama impar coincide con el umbral,
sin superarlo. En \(1/10\), la entrada 17 empieza a superar el corte
cuando \(17+2(d+1)>340\), lo que explica un salto extra al pasar
de 161 a 162 pasos. [Tabla de control](evidencia/106.csv).

```sh
cd depuracion/fase4_20261218
bash control/comprobarInversa.sh modelo
```

El modelo permite revisar la fórmula y las condiciones de borde.
Sus valores no se transfieren a la dinámica de Collatz.
