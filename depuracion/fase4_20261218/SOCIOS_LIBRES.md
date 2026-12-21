# Vicuñas y Camaleonas · Toda la espera del socio

F4-78 a F4-81 · 19 de diciembre de 2026 · [Estado](ESTADO.md) ·
[De dónde sale el entero auxiliar](RELOJ_SOCIO.md)

## Situación y alcance

Usamos \(T(x)=x/2\) en el par y \((3x+1)/2\) en el impar positivo.
El tiempo cero es el origen y el reloj sigue tras 1. Escribimos \(w_j\)
para el peso en los primeros \(j\) pasos. Fijar \(B,H\ge1\). En
\[
 x=3^B X>0,\qquad 2^H\mid x+1,
\]
sea \(p_{B,H}\) la densidad natural relativa de los \(x\) que admiten
\[
 0<m<x,\qquad D\ge0,\qquad T^D m=T^H x.
\]
Se permite al socio **cualquier reloj**. La cita puede ser en cualquier
fecha del origen entre 0 y \(H\), pues se puede seguir con ambos hasta
\(H\). Para \(B\ge2,\ H\ge16\) la progresión pertenece al padre 262143.
Para \(H=389\) pasa la criba de bits. El reloj del origen aquí sigue
restringido a esa racha. Llegar a 1 más tarde es compatible con carecer
de socio que alcance esos sitios.

Se demuestra por escrito lo siguiente.

1. Existe \(p_{B,H}\). Es creciente en sentido amplio en \(H\) y se
   puede calcular respecto a una sola ley uniforme en las cifras de
   base tres. Sea \(p_B^*=\sup_H p_{B,H}\).
2. Si \(L_B\) es la mínima longitud de un centro de (2) en
   [Reloj del socio](RELOJ_SOCIO.md), permitiendo todo \(H\), y
   \(\lambda_B=2^{L_B}/3^B\), entonces
   \[
     3^{-\lfloor\log_{3/2}\lambda_B\rfloor-1}
       \ \le\ p_B^*\ \le\
       \frac1{\lambda_B}+\frac{2}{3\lambda_B^2}.                 \tag{1}
   \]
   Un centro siempre existe, por ejemplo \(L=2(B+1),r=s=1\).
3. Para todo intervalo \(I\) de \(N\ge2\) exponentes positivos
   consecutivos,
   \[
       \frac1N\sum_{B\in I}p_B^*\ll\frac1{\log(2N)}.             \tag{2}
   \]
   La constante es independiente del primer exponente. Con el
   [teorema 2.1 de Fan, H. Queffélec y M. Queffélec](https://ems.press/content/serial-article-files/47663#page=11)
   se obtiene \(O(N^{-\gamma})\), con
   \(\gamma=(1+4{,}117\,\log_{3/2}3)^{-1}>0{,}082\).
4. Se da una equivalencia exacta para el posible fallo de \(p_B^*\to0\).
   Tal fallo exigiría una trayectoria inyectiva con infinitas visitas
   a un conjunto explícito y disperso. La prueba no excluye visitas
   infinitas de frecuencia cero.

Los argumentos de distribución de esta página son pruebas escritas.
[El criterio finito de existencia](lean/FechaSocio.lean) separa el
cálculo de los centros de la toma de densidades.

## 1. Una cota uniforme para las llegadas muy tardías

Esta sección da una prueba elemental. Se relaciona con el
[presupuesto de las primeras antepasadas](../revision20261210/PRESUPUESTO_DE_LAS_ANTEPASADAS.md)
y con [Regresos](REGRESOS.md).

Las palabras de paridades de longitud \(k\) aparecen una vez cada una
bajo \(2^k\). En efecto, al sumar \(2^j\) se preservan los primeros
\(j\) bits físicos y se cambia el siguiente. La fracción de palabras
con peso al menos \(3k/5\) está acotada por
\[
  (5/4)^k(3/2)^{-3k/5}<2^{-k/36}\quad(k>0).
\]
Se suman los pesos \((3/2)^{w_k}\) y se usa
\(((5/4)^5/(3/2)^3)^{36}2^5<1\). Si \(x<2^k b\), entonces
\(T^k x<3^{w_k(x)}b\) por inducción. Al tomar
\(k=\lceil\log_2(Y+1)\rceil\) se deduce
\[
 \#T^l([1,Y]\cap\mathbb N)\ll Y^{35/36}\quad(l\ge k).             \tag{3}
\]
Las palabras de peso bajo tienen destino menor que \(3^{3k/5}\),
con \(3^{108}<2^{175}\), y los pasos extra sólo pueden disminuir
la cantidad de destinos diferentes.

En la octava \(2^n\le x<2^{n+1}\), supongamos \(2^H3^B\le 2^{n/100}\).
Sea \(Y=2^{n+1}(3/2)^H\). La aplicación \(x\mapsto y=T^H x\) es
inyectiva en esta familia, con \(2^n\le y\le Y\).

* Para \(21\le D\le n+1\) y \(m<x\), un destino \(T^D m\ge2^n\)
  exige \(3^{w_D(m)}>2^{D-1}\), luego \(w_D(m)>3D/5\), usando
  \(3^{63}<2^{100}\). Hay a lo sumo \(2^{n+1-D/36}\) destinos,
  contando orígenes en intervalos completos de \(2^D\).
* Para todos los \(D\ge n+1\) juntos, las rutas proceden del conjunto
  \(A=T^{n+1}([1,2^{n+1}))\) de tamaño \(O(2^{35n/36})\). Sea \(E\)
  la unión de sus recorridos restringida a \([1,Y]\). Tomar
  \(l=\lceil\log_2(Y+1)\rceil\). Entonces
  \[
      \#E\le\#T^l([1,Y])+l\,\#A .
  \]
  Para verlo, tomar \(R\) finito tan grande que \(E\subset
  U=\bigcup_{0\le i\le R}T^i A\). Al aplicar \(T^l\), \(U\)
  pierde a lo sumo \(l\,\#A\) elementos en cardinalidad, pues
  \(T^l U\) contiene los niveles de \(l\) a \(R\). En un subconjunto
  de \(U\) la pérdida en cardinalidad sólo puede ser menor o igual.
  Aplicar (3) y \(Y\le 2^{1+1{,}01n}\).

La octava contiene \(2^n/(2^H3^B)+O(1)\) orígenes de la progresión.
Sumando desde \(D\ge\lfloor n/2\rfloor\) y dividiendo, ambos costes
juntos son \(O(2^{-n/300})\) de esa población, uniformemente en
\(B,H\) bajo la condición indicada. Para \(B,H\) fijos se puede empezar
en \(D\ge J\ge21\). La densidad relativa superior de la cola es
\(O_{B,H}(2^{-J/36})\). Las mismas cotas absolutas de cada octava
sirven en una octava incompleta al contar acumulados hasta un límite
arbitrario. Esto permite pasar de plazos finitos a ilimitados.

## 2. La ley exacta y una suma mayorante

Considerar \(X\) uniforme en \(\mathbb Z_3\), es decir, cada residuo
módulo \(3^a\) tiene masa \(3^{-a}\) para todo \(a\). Para un destino
\(y\), una palabra inversa de longitud \(t\) aplica operaciones
\(y\mapsto2y\) o \(y\mapsto(2y-1)/3\). La segunda exige \(y\equiv2\)
módulo 3. Una palabra con \(v\) operaciones de esta segunda clase
tiene ganancia directa \(G=3^v/2^t\) y legalidad de masa \(3^{-v}\).
La congruencia es única módulo \(3^v\) al despejar el origen en la
identidad afín, y garantiza la integridad de los pasos intermedios.
Sea \(\mathcal G(y)\) el supremo de las ganancias legales, incluida
la identidad.

Usar **el mismo \(X\)** para todos los centros \((L,r,s)\) de (2)
de [Reloj del socio](RELOJ_SOCIO.md), con \(B,H\) fijos. La ley es
\[
 p_{B,H}=\Pr_X\big(\exists (L,r,s),\ r\ {\rm impar},\
          \mathcal G(2^L X+r)>2^L/3^B\big).                   \tag{4}
\]
Para un encuentro a plazo fijo, cortar exactamente en el primero
de los últimos \(B+s\) impares de la parte inicial del socio.
Así \(r\) es impar y se llega desde \(m\) hasta \(2^L X+r\) en
\(t=D-H-L\) pasos. A la inversa, cualquier llegada allí permite
terminar el recorrido del socio. Sólo queda comparar \(m\) y \(x\).
En una palabra fija el coeficiente de \(X\) en \(m\) es \(2^L/G\).
La igualdad con \(3^B\) es imposible, pues \(2^{t+L}\ne3^{B+v}\).
Por tanto \(0<m<x\) para \(X\) grande en esa congruencia exactamente
cuando \(G>2^L/3^B\). La progresión que exige \(2^H\mid3^B X+1\)
es uniforme en cada módulo ternario fijo. Con \(D\) acotado sólo
se usan un número finito de palabras y centros. Hacer crecer el
plazo mediante la sección 1 prueba existencia y (4).
Al alargar \(H\), los centros presentes permanecen por \(F(1)=1\).
Así la probabilidad crece y su supremo se obtiene sobre la unión de
todos los centros.

Para \(K\ge1\), las primeras palabras inversas que superan \(K\)
tienen masa total de legalidad a lo sumo \(K^{-2}\). En efecto,
\(G^2 3^{-v}=(3/4)^v(1/4)^{t-v}\) y ninguna es prefijo de otra.
La suma de estos últimos pesos es a lo sumo uno. Se usa sólo la
cota de unión, sin postular independencia de las palabras. Véase
también [Ganancia inversa](../revision20261210/COLA_EXACTA_GANANCIA.md).

Sean \(c_B(L)\) los centros con \(r\) impar a esa longitud, contando
una vez cada \(r\) al permitir cualquier \(H\). El valor de \(s\)
queda fijado por \(w_L(r)-B\). Como \(2^L X+r\) es uniforme en cada
módulo de tres, queda
\[
 p_B^*\le U_B:=\sum_{L\ge L_B}c_B(L)(3^B/2^L)^2 .              \tag{5}
\]
La cota \(r<2^L/3^B\) da \(c_B(L)\le(2^L/3^B+1)/2\).
Sumar las dos geométricas da el lado derecho de (1). El izquierdo
usa una sola palabra inicial de impares en el centro más corto,
tal como en [la construcción](lean/ConstruyeSocio.lean).

La cota superior por \(U_B\) vale incluso con \(B,H\) variables bajo
la condición de la sección 1, con error \(O(2^{-n/300})\) en la octava.
En efecto, para \(D<\lfloor n/2\rfloor\) se tiene \(X>3^t\) y
\(2^t T^t m\le 3^v m+3^t-2^t\). Si \(2^{t+L}>3^{B+v}\), la
igualdad \(T^t m=2^L X+r\) exigiría \(X<3^t\). Así el test de
ganancia se cumple en cada encuentro corto, aun sin pasar al límite.
El conjunto de palabras cortas se comprueba en un solo módulo
\(3^{\lfloor n/2\rfloor}\), con un error de muestreo de a lo sumo
ese módulo dividido por el tamaño de la progresión en la octava.
Es \(O(2^{-n/300})\). El resto de los relojes ya está cubierto.

## 3. Media uniforme en bloques de exponentes

Fijar \(r>0\). Escribir \(z_i=T^i r\) y
\(R_i=2^i z_i/3^{w_i(r)}\). Es creciente en sentido amplio. El
cociente \(R_{i+1}/R_i\) vale 1 en el par y \(1+1/(3z_i)\) en
el impar. En todo centro, con \(\lambda=2^L/3^B\),
\[
  R_L=\lambda(1-M/3^s),\qquad
  \lambda/3\le R_L<\lambda,\qquad M\le2^s.                     \tag{6}
\]

En (5) separar \(\lambda\in[R,2R)\) con \(R=1,2,4,\ldots\).
Fijar una banda y un \(r<2R\). Para cada \(B\) hay a lo sumo un
\(L\) en la banda. Ordenar por \(B\) creciente los centros sobre el
intervalo \(I\) de longitud \(N\). Los \(L\) crecen estrictamente.
Entre el primer índice \(L\) y el último la suma de \(1/z_i\) está
acotada por una constante absoluta. En efecto \(R_i\) está entre
\(R/3\) y \(2R\). En los impares, salvo a lo sumo el último índice,
usar \(\log(1+1/(3z_i))\ge1/(4z_i)\) y telescopar. Cada tramo de
pares previo a un impar añade menos que el recíproco de ese impar.
El posible tramo final de pares suma a lo sumo 1. Así los centros
con \(s\le S\) son \(O(3^S)\), pues \(z_L<3^s\). Esta cuenta incluye
las repeticiones en un ciclo.

Para el resto, elegir un entero \(K\ge1\) y una separación
\(0<\Delta\le1\) con
\[
 |2^a/3^b-1|\ge\Delta\qquad (1\le b\le K,\quad 1\le a\le2K).
\]
Tomar \(S\) mínimo positivo con \((2/3)^S\le\Delta/8\). Dos centros
sucesivos de los restantes con \(b=B'-B\le K\) satisfacen
\(1\le a=L'-L\le2K\) porque \(\lambda'/\lambda\in(1/2,2)\).
La distancia de las dos \(\lambda\) es al menos \(R\Delta\).
Por (6), cada \(R_L\) difiere de su \(\lambda\) en a lo sumo
\(R\Delta/4\). Puesto que \(R_i\) no disminuye, entre esos dos
índices gana al menos \(R\Delta/2\). Esto sólo puede ocurrir
\(O(\Delta^{-1})\) veces. Los huecos mayores que \(K\) contribuyen
a lo sumo \(N/K\). Para ese \(r\) y esa banda el total está acotado por
\[
 O(3^S+1/\Delta+N/K)=O(\Delta^{-\theta}+N/K),\qquad
 \theta=\log_{3/2}3.
\]
En la suma (5) cada término tiene peso a lo sumo \(R^{-2}\).
Hay menos de \(2R\) valores de \(r\) y \(\sum_{R=2^j}1/R=2\)
para \(j\ge0\). Queda
\[
 \frac1N\sum_{B\in I} U_B\ll \Delta^{-\theta}/N+1/K.            \tag{7}
\]

Por integridad y coprimalidad se puede tomar \(\Delta=3^{-K}\).
Con \(K=\max(1,\lfloor(\log_3 N)/5\rfloor)\) se obtiene (2).
La mejora externa usa
\(\|a\log_3 2\|\gg a^{-4{,}117}\), con el convenio de distancia
al entero más próximo de [Fan, H. Queffélec y M. Queffélec,
pp. 70–71, teorema 2.1](https://ems.press/content/serial-article-files/47663#page=10).
Aplicarlo a \(a\log_3 2-b\), y comparar la diferencia de logaritmos
con la razón cerca de uno, permite tomar \(\Delta=cK^{-4{,}117}\)
con \(c>0\) suficientemente pequeño. En (7) elegir \(K\) de orden
\(N^\gamma\). Sólo esta tasa de potencia usa esa estimación externa.

## 4. Qué exigiría una excepción que no se apagase

Sea el conjunto de enteros
\[
 \mathcal A=\{3^s-M>0:\ s,M\ge1,\ F^{4s}M=1,\
                         w^-_{4s}(M)=3s\}.
\]
Está contenido en la unión de los intervalos
\([3^s-2^s,3^s)\). Cada valor determina su \(s\). Se cumple
\[
 \limsup_{B\to\infty} p_B^*>0
 \quad\Longleftrightarrow\quad
 \exists r\ge1,\quad \#\big(\{T^i r:i\ge0\}\cap\mathcal A\big)=\infty.
                                                                    \tag{8}
\]

Si el límite superior es positivo, por (1) hay una sucesión de \(B\)
crecientes con \(\lambda_B\) acotado. Por ejemplo \(p_B^*\ge\eta>0\)
implica \(\lambda_B<2/\eta\). Elegir un mismo \(r<2/\eta\) para una
subsucesión infinita de centros mínimos. Sus \(L\) tienden a infinito
y \(R_L\) está acotado, luego toda la sucesión \(R_i\) está acotada.
Si la ruta repitiera un sitio, recorrería un ciclo con al menos un
impar y el producto de los factores de crecimiento de \(R_i\) en
cada vuelta sería mayor que 1. Por ello la ruta es inyectiva.
Las ecuaciones (2) de [la reducción](RELOJ_SOCIO.md) y el recorte
a \(4s\) dan sitios distintos de \(\mathcal A\).

Recíprocamente, visitar infinitos valores distintos exige una ruta
inyectiva. En ella \(\sum_i1/z_i<\infty\) por (3), pues sumar \(l\)
a dos tiempos diferentes conserva la distinción. Contar los sitios
por octavas y sumar una serie geométrica basta. En particular
\(R_i\le r\exp(\sum_j1/(3z_j))\). Para cada visita \(z_L=3^s-M\)
definir \(B=w_L(r)-s\), de momento entero con signo. Por (6) se
tiene \(2^L/3^B\le3R_L\). Por tanto \(B\) tiende a infinito y
es positivo salvo al principio. Los datos satisfacen (2) con
\(H=4s\). La cota inferior de (1) aplicada a esos \(B\) prueba (8).

Incluso a lo largo de una órbita inyectiva, las visitas a los intervalos
\([3^s-2^s,3^s)\) pueden controlarse **sin** pedir la condición sobre
\(F\). En \(N\) fechas consecutivas se cuentan \(O(N/\log(2N))\)
visitas para \(N\ge2\). Con la misma premisa externa de la sección 3
se obtiene \(O(N^{1-\gamma'})\) con
\(\gamma'=(1+4{,}117\,\log_{3/2}2)^{-1}>0{,}124\).
En efecto, (3) acota \(\sum_i1/z_i\) por una constante absoluta,
uniforme en la ruta inyectiva. Así \(r\le R_i\le C r\).
Ahora \(B=w_L-s\) puede tener signo y no se ordena por él.
Para \(s\le S\) hay a lo sumo \(\sum_{s\le S}2^s\) visitas por
inyectividad. Para los demás \(s\) usar fechas ordenadas por \(L\).
Dos fechas separadas por \(1\le a\le K\) tienen
\(\lambda'/\lambda=2^a/3^b\) para algún entero \(b\).
Si \(b\le0\) o \(b>2K\), la separación de 1 es absoluta. En el
resto sirve la misma estimación, con \(\Delta=3^{-2K}\) o
\(cK^{-4{,}117}\). Tomar \((2/3)^S\le\Delta/(12C)\).
La monotonía y el aumento de \(R_i\) dan otra vez
\(O(\Delta^{-1}+N/K)\) visitas. Al optimizar, el término \(2^S\)
da la tasa escrita.

Estos argumentos permiten visitas infinitas muy espaciadas. Una
órbita inyectiva que evite \(\mathcal A\) a partir de cierta fecha
tampoco queda excluida. Los ciclos positivos ajenos a 1 quedan fuera
de la detección en (8).

## 5. Qué cantidad queda cubierta con cien factores de tres

En esta sección \(B=100\) y \(H\) es cualquier entero positivo fijo.
[CompruebaCentro](lean/CompruebaCentro.lean) y
[Cien](lean/Cien.lean) certifican \(L_{100}=174\) y el siguiente
enunciado para cada \(H\). Se puede realizar el desfase \(P=D-H\)
en algún miembro de la progresión si y sólo si \(P\ge201\).
En \(L=174\) sirve \(r=13255,\ s=1\), con \(t=27\).
El mínimo de longitud con \(H\) libre ya permite usar (1) y obtener
\(p_{100}^*<21{,}524/10^6\). Esta primera cota depende del argumento
escrito de densidad y del mínimo formal, sin la cuenta siguiente.

Conservar los términos de (5) hasta \(j\) y sumar la cota geométrica
sólo en los demás da
\[
  p_{100,H}\le p_{100}^*\le U_{100}\le
    \sum_{L=174}^j c_{100}(L)\frac{3^{200}}{4^L}
     +b+\frac23 b^2,\qquad b=\frac{3^{100}}{2^{j+1}}.
\]
Se recorren los impares desde 1 hasta
\(\lfloor2^{188}/3^{100}\rfloor=761226174\).
[El control C++](control/masaCentros.cpp) usa saltos de 16 hasta
la fecha 144, luego todos los pasos hasta 188. Comprueba \(F\) paso
por paso, recortando por el máximo posible según las entradas pares
restantes. Las operaciones de 128 bits tienen guardas antes de los
productos. Para \(s>80\), el mínimo \(3^s-2^s\) ya supera \(2^{121}\),
techo de los valores que se comparan. El [control Python](control/masaCentros.py)
usa enteros sin tope, salta de 15 en 15 antes de la primera fecha
posible para cada \(r\) y agrupa las rachas impares de \(F\) mediante
la valoración de \(M-1\). En efecto \(F(M)-1=3(M-1)/2\) en el impar,
y después de la primera llegada a 1 ya no aparecen pares.
El criterio exacto es llegar con \(s\) pares. El corte \(4s\) está
justificado en [Reloj del socio](RELOJ_SOCIO.md).


Coinciden [las cuentas de C++](evidencia/80.csv) y
[las fracciones de Python](evidencia/80.txt) en cada longitud,
con 380613087 impares de entrada y 4977236 pares \((L,r)\)
aceptados. En \(L=174\) hay 2. Para \(j=188\), la suma parcial
de (5) es \(7{,}106900857\ldots\cdot10^{-9}\).
Incluida la cola y comparando por productos cruzados se obtiene
\[
       p_{100,H}\le p_{100}^*<\frac{7764}{10^{12}}.
\]
Es una **cota superior**. Las condiciones de los centros pueden
solaparse y la probabilidad de una ganancia se ha mayorado.
Por ejemplo, a \(H=389\) la inmensa mayoría de **esta progresión
especial** no tiene un menor que alcance esos primeros 389 pasos.
Esto es compatible con que todos lleguen a 1 más tarde. En el
denominador no están todos los orígenes de los 6800 padres.

Desde esta carpeta, `bash control/comprobarFechas.sh socios` repite
los dos censos. El [generador de Cien](control/emiteCien.py)
se coteja en `fechas`. El modo `formal` y sus requisitos aparecen en
[Reproducción](FECHA_COMUN.md#reproducción).
