# Ratón y Vicuñas · La primera reunión en cada fecha grande

[Final desde el 2](FINAL_DOS.md) · [Espera libre](ESPERA_LIBRE.md) ·
[Dos salidas](DOS.md) · [Ventajas](VENTAJAS.md) ·
[Ambas paridades](AMBAS.md) · [Fecha 389](LIBRE_197.md)

Se usa el atajo \(T\) sobre enteros positivos, división por dos
en los pares y \((3x+1)/2\) en los impares, incluso después de 1.
La entrada inicial tiene fecha cero. Definir
\[
 \begin{split}
 H(x)&=\min\{i\ge0:\exists\,0<y<x,\ l\ge0,\quad T^l y=T^i x\},\\
 D(x)&=\min\{i\ge1:T^i x<x\}.
 \end{split}
\]
El mínimo vacío es infinito. Los dos relojes de \(H\) son libres.
Usamos
\[
 \alpha=\log_3 2,\quad p=1-\alpha,\quad \lambda=\log_2 3,\quad
 R=\alpha^{-\alpha}p^{-p},\quad N_j=R^j/(j+1)^{3/2}.
\]

## Resultado puntual

Para cada uno de los 6800 padres \(P_r(t)=r+2^{16}9t,\ t\ge0\),
la densidad natural relativa en \(t\) cumple
\[
                  \Pr_t(H(P_r(t))=j)\ \asymp\ N_j/2^j .          \tag{1}
\]
Esto vale para todo \(j\) suficientemente grande. La densidad se
toma primero con \(j\) fijo. La prueba siguiente es escrita y usa
las comprobaciones de representantes de [F4-118 y F4-125](REPRESENTANTES.md).

Se puede pedir más en el extremo inferior. Fijar \(A>1,\ 0<\xi<1\).
Existe un entero \(k\ge1\), el mismo para todos los padres y fechas
grandes, tal que conserva el orden (1) exigir además
\[
      j<D(x),\qquad T^j x>A x,\qquad
      T^k y=T^j x,\quad 0<y<\xi x,\quad 2^k\mid y+1 .            \tag{2}
\]
Así el encuentro se puede producir a gran altura con un socio
pequeño. El coste en la constante de (1) puede depender de \(A,\xi\).

[F4-149](DOS.md) da una fecha de validez para la positividad.
Aquí el umbral del orden asintótico queda implícito. La cota puntual inferior es del mismo orden que
la **cola completa** \(\Pr_t(H>j-1)\). Una diferencia de dos
estimaciones de orden para la cola, por sí sola, no da esta cota.

### Fuentes y organización de la prueba

El argumento de caminos inversos de ganancia acotada de
[Weaver, *Ternary harmonic moments and Collatz orbit occupation*, sección 5.4](https://rstation.ai/problems/collatz/papers/176/v1)
y su aplicación global en
[*The first meeting with a smaller Collatz orbit*, sección 3](https://rstation.ai/problems/collatz/papers/178/v1)
son referencias para el recuento. A continuación se demuestra la
versión que se necesita, incluida la uniformidad al cambiar el
resto por una función afín invertible. Se usa después
[el control dentro de un padre](ESPERA_LIBRE.md), precisando qué
cambia cuando se añade un final con muchas palabras competidoras.

## F4-166. Un control uniforme al cambiar el sitio de lectura

Cada palabra de \(m\) bits lleva el peso \(w_i\) acumulado antes de
\(i\), y la altura \(S_i=\lambda w_i-i\). Escribir
\(s=\lceil\alpha m\rceil\), \(d_0=\lambda s-m\in[0,\lambda)\).
Trabajar con las palabras de peso \(s\), \(S_i\ge0\) en todo
prefijo y con término normalizado \(c\le C_0\) en
\(T^m z=G(z+c)=Gz+b\). Se usará su resto terminal \(v_\omega\)
módulo \(3^s\). Para \(C_0\) absoluto suficientemente grande hay
al menos \(c_0 N_m\) palabras así, con \(c_0>0\).

**Recuento básico.** Se pone probabilidad \(\alpha\) al bit uno.
Todas las palabras de ese peso tienen la misma probabilidad
\(\alpha^s p^{m-s}\asymp R^{-m}\). Una rotación tras un mínimo
da una palabra no negativa en cada órbita por rotaciones. Por la
cota binomial central quedan al menos \(c(m+1)^{-3/2}\) en
probabilidad. Para acotar la pérdida por \(c\) grande, se usa la
[cota de paseo detenido (4)](ESPERA_LIBRE.md#2-un-conjunto-de-palabras-finales-y-dos-controles).
En unidades de \(S\), la probabilidad de ir de una altura \(a\ge0\)
a una altura fijada \(b\ge0\) en \(n\) pasos sin bajar de cero
está acotada por
\[
                 C(1+a)(1+b)(n+1)^{-3/2}.                       \tag{3}
\]
Sirve en ambos sentidos de los incrementos centrados.
El término \(c\) es la suma de \(2^{-S_i}/3\) sobre entradas
impares. Aplicar (3) antes y después de cada \(i\), sumar las
alturas posibles contra \(2^{-S_i}(1+S_i)^2\) y usar
\[
 \sum_{i=0}^n(1+i)^{-3/2}(1+n-i)^{-3/2}\ll(1+n)^{-3/2}.
\]
Esto da \(O((m+1)^{-3/2})\) para la integral de \(c\) restringida a
las palabras no negativas de ese peso. Fijar ahora \(C_0\) grande.
Como \(c\le C_0\), cada resto terminal se usa a lo sumo
\(\lfloor C_0\rfloor+1\) veces. En efecto al fijar un levantamiento
las entradas enteras están en un intervalo de longitud \(C_0\).

**Control tras una permutación.** Sea \(\phi(v)=a v+b\) con
\(a,b\) enteros, \(3\nmid a\). Para \(h\ge0\), la cantidad de
palabras anteriores para las cuales, desde \(\phi(v_\omega)\),
algún camino inverso de hasta \(s\) impares tiene ganancia
mayor que \(2^h\), es
\[
                        O((1+h)p^h N_m).                         \tag{4}
\]
La constante es independiente de \(h,\phi,m\).

Detener cada camino en su primer cruce de \(h\) por el logaritmo
binario de la ganancia. Termina en impar. Para \(i\) impares
y longitud \(l'\),
\[
                h<\lambda i-l'\le h+\lambda-1 .
\]
Elegir una palabra por cada resto módulo \(3^i\) que admite ese
cruce con \(i\) impares. La suma de sus probabilidades binarias
es \(O((1+h)(1+i)^{-3/2})\), por (3) para el paseo reflejado
que parte de \(h\) y llega en el penúltimo paso a altura entre
0 y \(\lambda-1\). Hay un número acotado de longitudes y
\(l'\ge i\). Se absorbe el caso de un solo paso.

En la palabra real \(\omega\), leer desde el final hasta el
impar número \(i\) inclusive, usando \(l\) pasos. En la posición
del corte la altura era
\[
                    w=\lambda(s-i)-(m-l)=d_0+l-\lambda i\ge0.
\]
La palabra elegida para el cruce determina un solo resto de
\(v_\omega\bmod3^i\), pues \(\phi\) es invertible a ese nivel.
Para \(l\) fijo, los términos normalizados de los sufijos reales
son a lo sumo \(C_0 2^w\). Al fijar un levantamiento del destino
se obtienen por tanto \(O(2^w)\) posibles sufijos. La razón de
sus probabilidades individuales a la del cruce es \(p^{l-l'}\),
a lo sumo \(p^{w+h-d_0}\). Antes de cada sufijo se usa (3)
hasta la altura \(w\).

Al sumar sobre los cortes restantes se tiene
\[
 \sum_{l:\, w\ge0,\ 0\le l\le m}
        \frac{(1+w)(2p)^w}{(1+m-l)^{3/2}}
          \ll (1+s-i)^{-3/2}.
\]
En la mitad con \(m-l\ge\lambda(s-i)/2\) se suma la geométrica
con su factor lineal. En la otra \(w\) es al menos
\(\lambda(s-i)/2\) y \(2p<1\). Sumando ahora en \(i\) por la
misma convolución de exponentes \(3/2\) se obtiene (4).

## F4-167. Añadir un final sin perder la cuenta

Tomar el final \(\sigma\) de [F4-163](FINAL_DOS.md) para \(k\)
suficientemente grande. Usar \(L,u,g\) para su longitud, peso y
ganancia. La palabra compuesta
\[
             \Omega=\omega\sigma,\quad M=m+L,\quad r'=s+u
\]
tiene ganancia entre 1 y \(9/2\) y sumando \(b_\Omega=O(1)\).
La longitud \(L\) puede crecer sin que cambien las constantes.

**Ganancia de todo competidor corto en impares.** Existe un
\(D_0>1\) independiente de \(k,m\) tal que quedan
\(\ge c_* N_m\) palabras \(\omega\), con \(c_*>0\) independiente
de ambos, para las que toda ruta inversa desde el destino de
\(\Omega\) con hasta \(r'\) impares tiene ganancia \(\le D_0\).
En efecto para los primeros \(u\) impares se aplica F4-164.
Para continuar, deshacer hasta el impar \(u\) inclusive. Cada
una de las \(O(2^q)\) rutas de longitud \(L+q,\ q\ge0\), termina
en un sitio de la forma (4) de [Final desde el 2](FINAL_DOS.md).
La ruta siguiente usa a lo sumo \(s\) impares. Para superar
\((3/2)2^h\) en total, necesita ganancia \(>2^{h+q}\).
Por (4) de esta página las pérdidas se acotan por
\[
          C N_m\sum_{q\ge0}2^q(1+h+q)p^{h+q}
                      \ll N_m(1+h)p^h .
\]
Se fija \(h\) suficientemente grande. Las constantes no dependen
de \(k\) porque \(2p<1\). Ésta es la razón de compensar con
impares la palabra que viene del mapa \(F\).

**Llegar al último impar del presupuesto.** Para las palabras
conservadas, contar las rutas que se detienen exactamente al
deshacer el impar número \(r'\). Si la longitud es \(M+j\),
la ganancia es \(G_\Omega 2^{-j}\) y por tanto \(j\ge-j_0\)
para una constante absoluta. Llamar \(M_j(\Omega)\) a su número.
Entonces
\[
       \sum_{\omega} M_j(\Omega)
                   \ll (1+j_+)p^{-j}N_m .                        \tag{5}
\]
Además, para cada intervalo finito fijo de \(j\), la suma de los
términos aditivos \(b\) de todas esas rutas, incluidas todas las
palabras conservadas, es \(O_{\rm intervalo}(N_m)\).
También aquí las constantes son independientes de \(k\).

Para comprobarlo, fijar una de las rutas iniciales de \(L+q\)
pasos, con ganancia \(\eta'=g2^{-q}\). Los pasos restantes son
\[
        l=m+j-q\ge s,\qquad \text{con }s\text{ impares}.
\]
Cada palabra inversa restante fija el resto de su destino módulo
\(3^s\). Por la permutación afín fija el de \(\omega\) y así
interviene para \(O(1)\) palabras reales. Su paseo reflejado
comienza en la altura
\(a=\log_2(D_0/\eta')=O(1+q)\) y sigue no negativo por la cota de
ganancia. Termina en
\[
       b_* = a+l-\lambda s=\log_2(D_0/g)+j-d_0=O(1+j_+).
\]
En (3) se puede usar \(l\ge s\asymp m\). Al dividir por el
peso de cada palabra \(\alpha^s p^{l-s}\asymp R^{-m}p^{j-q}\)
se obtienen a lo sumo
\[
        C(1+q)(1+j_+)p^{q-j}N_m
\]
posibilidades por ruta inicial. Multiplicar por \(O(2^q)\)
y sumar prueba (5).

Para los sumandos, la parte inicial contribuye \(O(1)\).
La palabra restante aporta un tercio de la suma de las ganancias
de los prefijos inversos que acaban con un paso impar, multiplicada
por \(\eta'\). Si a ese paso la altura reflejada es \(z\ge0\),
la ganancia ya multiplicada vale \(D_0 2^{-z}\). Aplicar (3)
a los dos tramos en esa posición, sumar contra \(2^{-z}(1+z)^2\)
y usar la convolución anterior. Se obtiene la misma cota, con
un factor absoluto más. Por ello, en un intervalo fijo de \(j\),
se puede excluir menos de \(c_*N_m/4\) palabras para que todos
los términos \(b\) restantes estén acotados por un número fijo.

## F4-168. Ausencia de citas hasta el penúltimo sitio

Fijar \(0<\varepsilon<1\). Usar \(a_0=r+589824t_0\) de
[Representantes](REPRESENTANTES.md), \(W=w_{16}(a_0)\).
Se construye en
\[
 x=a_0+2^{16}3^B v,\qquad
 \text{palabra desde 16}\quad P\,\omega\,\sigma,\qquad
              P=1^J0\,1^{J'},\quad K=J+1+J'
\]
un conjunto de \(\gg N_m\) clases de \(v\bmod2^{K+M}\)
en cada una de las cuales
\[
          \Pr(H(x)>16+K+M)\ge1-\varepsilon.                     \tag{6}
\]
Se puede imponer cualquier mínimo para \(J,J'\). Las elecciones
de \(B,J,J'\) no dependen de \(k\) ni de \(m\). La probabilidad
es densidad natural en la clase indicada.

Detallamos la aplicación de [Espera libre, secciones 3 a 7](ESPERA_LIBRE.md#3-elegir-la-reserva-ternaria).
La cuenta de referencia es \(N_m\), **aunque la longitud real
del final sea \(M\)**. Se usa una sola reserva \(B\) con coste
de centros menor que \(\varepsilon/3\) en todos los padres,
según (7) de esa nota. La ganancia del origen en
\(V=T^{16+K+M}x\) vale
\[
       G_x=\frac{3^W}{2^{16}}\frac{(3/2)^K}{3}G_\Omega .
\]
Se exige \(G_x>D_0\) aumentando el mínimo de \(K\). Toda ruta
que pueda quitar masa en densidad usa más de \(r'\) impares,
por F4-167 y la comparación de ganancias. Se admiten precios
iguales sólo con un inicio estrictamente menor.

Poner \(S=W+K-1\). Detener al competidor al consumir \(r'+S+B\)
impares inversos, o al agotar la ruta si ésta usa menos. El
corte tiene longitud \(K+M+\nu\), peso \(r'+S+c\), \(c\le B\),
y necesita una ganancia adicional de al menos
\[
                  \Lambda=2^{\nu-16}3^{-c}.
\]
Para \(c<B\) hace falta \(\Lambda\le1\). Para \(c=B\) el sitio
alcanzado es uniforme en las cifras ternarias libres, de modo
que el coste de continuación se acota por \(\Lambda^{-2}\).
La parte entre el impar inverso número \(r'\) y el corte usa
\[
                   e=\nu-j-W+1-c\ge0
\]
pares. Como en [la cuenta de cortes largos](ESPERA_LIBRE.md#5-control-de-todos-los-cortes-largos),
para \(\nu>V_0>16+B\log_2 3\) solamente cabe \(c=B\).
(5), la cota de \(2^e\) continuaciones y el coste anterior
dan a lo sumo
\[
 C_{B,W} N_m\sum_{j\ge-j_0}(1+j_+)(4p)^{-j}
     \sum_{e\ge0:\ j+W-1+B+e>V_0}2^{-e}.
\]
Como \(4p>1\), fijar \(V_0\) de modo que se pierdan menos de
\(c_* N_m/4\) palabras al exigir coste a lo sumo
\(\varepsilon/3\) para estos cortes.

En \(\nu\le V_0\) la [reducción a lista finita](ESPERA_LIBRE.md#6-los-cortes-restantes-se-reducen-a-una-lista-finita)
sigue con los mismos índices. Para \(c<B\) se usa
\(c\ge\alpha(\nu-16)\) y para \(c=B\) el valor fijo de \(c\).
La igualdad de \(e\) y \(j\ge-j_0\) acotan entonces
\(\nu,c,j,e\) en intervalos fijos. Se descarta menos de
\(c_* N_m/4\) por los términos aditivos de F4-167.
La entrada del corte tiene la forma
\[
                  z+2^\nu3^{B-c}v .
\]
El término \(z\) pertenece a una lista finita independiente de
\(K,k,m\). En efecto el origen tiene \(17-W\) pares antes de
\(\Omega\), el competidor \(e\) pares antes de su tramo final de
\(M+j\) pasos, y los sumandos finales están acotados por F4-167.
La fórmula (11) de la reducción anterior acota \(z\) y
\(2^{\max(0,-\nu)}z\) es entero.

Los estados no preparables se excluyen por la propiedad de reserva
o son centros ya pagados con \(\varepsilon/3\). En los otros
se aplica [la preparación de ventajas](VENTAJAS.md), incluso en
\(\nu<0\) tras retrasar el inicio según esa reducción. Se dejan
ventajas de al menos un entero \(G>0\) al terminar \(P\).

Hay un punto nuevo al aplicar la inyección. **El empate se ha de
buscar antes de acabar \(\omega\)**, incluyendo su último sitio.
Se alinean los dos caminos por la distancia al destino \(V\).
La ventaja es cero al final. Durante los últimos \(L\) pasos
el origen usa \(u\) impares. El competidor usa a lo sumo \(u\),
ya que para deshacer \(u\) necesita al menos \(L\) pasos por
F4-164. Por eso, al entrar en \(\sigma\), la ventaja del origen
es no positiva. Al pasar de la ventaja positiva que dejó \(P\)
a ese valor se tuvo que pasar por cero. Los bits de los dos
caminos están relacionados por una permutación de prefijos en
\(\omega\), por la misma alineación de pendientes que en
[Espera libre](ESPERA_LIBRE.md#el-empate-obligatorio).
La [inyección de F4-120](VENTAJAS.md) y la cota (5) de esa
nota de espera limitan la pérdida por estado a
\[
                   C(1+G)(p/\alpha)^G N_m .
\]
Elegir \(G\) suficientemente grande para toda la lista y luego
\(J,J'\) comunes. La pérdida adicional es menor que
\(c_*N_m/4\). Quedan al menos \(c_*N_m/4\) palabras que cumplen
(6). El paso de plazos finitos a todos los relojes se hace en
cada progresión fija según [la sección 1 de Espera libre](ESPERA_LIBRE.md#1-palabras-y-paso-a-densidad).
En particular (6) sigue valiendo al fijar cualquier número finito
de bits posteriores.

## F4-169. Fijar la primera fecha

En F4-168 exigir además \(G_x>2A\) al elegir los mínimos de
\(J,J'\). Tras fijarlos tenemos \(G_x\le C_K\) para una constante
independiente de \(k,m\) y del padre. Elegir ahora y **una sola
vez** \(k\) suficientemente grande con
\[
                   C_K<2\xi(3/2)^k .
\]
Quedan fijos \(L,u\). Para cada fecha \(j\) grande tomar
\(m=j-17-K-L\). Así \(V\) es el sitio en \(j-1\). De las dos
prolongaciones de cada palabra retenida elegir la que tiene \(V\)
par. Es una de las dos porque al subir el parámetro por un período
la imagen cambia en un número impar. La estimación (6) se mantiene.

Por (5) de [Final desde el 2](FINAL_DOS.md), para todos los
miembros suficientemente grandes de esa clase de \(v\) hay
un visitante \(y<\xi x\) en \(k\) pasos a \(V/2\), y \(V/2>A x\).
Por tanto en cada una de las clases la densidad de la **primera**
cita en \(j\), con las propiedades (2), es al menos
\(1-\varepsilon\). En efecto \(H\ge j\) impide cualquier
descenso anterior a \(j\) y la última altura impide el de \(j\).

El número de clases de \(v\bmod2^{j-16}\) obtenidas es
\(\gg N_m\gg_{K,L} N_j\). Son clases diferentes de \(t\)
módulo \(2^{j-16}\) porque \(t=t_0+3^{B-2}v\). Cada una de las
progresiones construidas representa una fracción
\(3^{2-B}2^{16-j}\) del padre. Sumarlas da el extremo inferior
de (1), por ejemplo tomando \(\varepsilon=1/2\).
Para el extremo superior basta
\(\{H=j\}\subseteq\{H>j-1\}\) y [F4-131](ESPERA_LIBRE.md).
La densidad existe por diferencia. Para (2) se combina esa misma
prueba de densidad por cada palabra fija con la congruencia
y la comparación afín del visitante de \(k\) impares, que es
único dado el destino y \(k\).

**Consecuencias.**

* Para cada padre y todo \(j\) suficientemente grande, una
  proporción separada de cero de los que aún esperan en \(j-1\)
  tiene su primera cita en el paso siguiente. Otra proporción
  separada de cero sigue esperando. La segunda se obtiene con
  (1) en \(j+1\).
* Para todo entero \(h\ge0\) se puede añadir \(D(x)>j+h\)
  al extremo inferior. Basta tomar \(A>2^h\) y usar
  \(T^{j+i}x\ge T^j x/2^i\) para \(0\le i\le h\).
* También se puede pedir un número fijo \(b\) de visitantes
  diferentes, todos menores que \(\xi x\), con sus respectivas
  palabras formadas sólo por unos. Se elige \(k\ge b\) con
  \(C_K<2\xi(3/2)^{k-b+1}\) y se usan en (5) las longitudes
  \(k-b+1,\ldots,k\). Todos comparten la primera cita del origen.
  Sus visitas son a relojes distintos.

**Límite.** Las constantes de comparación y la fecha umbral no se
han hecho efectivas. Los ejemplos se eligen por separado para cada
\(j\). Se conserva la diferencia entre tener encuentros tardíos
en todos los padres y excluir \(H(x)=\infty\) para un entero fijo.
La prueba del orden puntual es escrita y no está formalizada en Lean.
