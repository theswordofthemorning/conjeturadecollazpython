# Vicuñas · La primera cita en una racha impar

[Salto](SALTO.md) · [Reserva](RESERVA.md) · [Dos salidas](DOS.md) ·
[Distribución en cinco padres](CINCO.md)

Trabajamos en los enteros positivos. En una entrada par los dos
mapas \(T,F\) dividen por 2. En una impar aplican
\((3x+1)/2\) y \((3x-1)/2\) respectivamente. Los relojes empiezan
en cero y continúan después de 1. Escribimos
\[
 C_b(X,i)\iff \exists\,0<y<b,\ \exists D\ge0,\quad T^D y=T^i X .
\]
La primera fecha en que vale \(C_x(x,i)\) es \(H(x)\), infinito
si nunca vale. Se conserva \(b\) aunque se cambie el objetivo.

## F4-143. Una descripción exacta sin cota sobre el visitante

Llamaremos marca a un impar \(m>0\) que llega a 1 por \(F\).
Hasta su **primera** llegada cuenta \(e(m)\) entradas pares y
\(j(m)\) impares. En particular \(m=1\) tiene \(e=j=0\). No se
supone que otros impares lleguen. Siempre \(m\le2^{e(m)}\),
pues los pasos impares anteriores a 1 aumentan el valor.

Sean \(0<b\le X,\ 2^s\mid X+1,\ s\ge0\). Entonces
\[
 C_b(X,s)\iff
 \exists m\text{ marca},\ j(m)\le s,\quad
 \exists\,0<y<b,\ t\ge0,\qquad T^t y=2^{e(m)}(X+1)-m.        \tag{1}
\]
El **primer** \(i\le s\) que permite cita es el menor \(j(m)\)
de las marcas accesibles en (1). Para \(b=x,\ X=T^d x\ge x\),
el índice local cero recoge todas las reuniones del origen hasta
\(d\). Si el primer índice local es positivo, \(H(x)=d+i\).

### Prueba

Escribir \(X+1=2^s u\). Se tiene \(T^s X+1=3^s u\). Si hay cita,
el visitante ha usado más de \(s\) impares. Es el
[lema de barrera](lean/ImparesSocio.lean) con reserva cero.
En breve, se necesitan más de \(s\) pasos, por crecimiento máximo.
Separar \(D=k+s\), \(Z=T^k y\), \(h=s-w_s(Z)\), donde \(w\)
cuenta entradas impares del mapa \(T\). El intervalo de
[Reserva](RESERVA.md) da \(3^hX\le Z<3^h(X+1)\).
Si \(w_k(y)\le h\), poner \(a=3^{h-w_k(y)}X\).
La cota de bloque exige \(y\ge 2^k a\), incompatible con \(y<X\).

Cortar ahora un sufijo del visitante con exactamente \(s\) impares.
Escribir \(D=t+s+e,\ Z=T^t y\). De
\[
 3^s Z\le2^{s+e}T^{s+e} Z,\qquad
 2^{s+e}(T^{s+e}Z+1)\le3^s(Z+2^e)
\]
sale \(Z+m=2^e(X+1)\) para \(1\le m\le2^e\).
La suma es divisible por \(2^{s+e}\). Al aplicar \(T\) a \(Z\)
y \(F\) a \(m\), comparten paridad, la suma se divide por dos
y se triplica si la entrada era impar. Se conserva así la paridad
común paso por paso hasta consumir el bloque. Al final la suma es
\(3^s u\). Por tanto \(F^{s+e}m=1\).

Si \(m\) es par, avanzar ambos un paso, aumentar \(t\) en uno y
reducir \(e\) en uno. Una vez impar, cortar la trayectoria auxiliar
en la primera llegada a 1. Los pasos descartados son impares porque
\(F(1)=1\). Quedan \(e\) pares y \(j\le s\) impares. A la inversa,
la misma identidad de suma, aplicada durante \(j+e\) pasos, da
\(T^{t+j+e}y=T^j X\). Continuar ambos hasta la fecha \(s\).
Aplicar las dos direcciones en cada fecha da el mínimo declarado.

[HuellaPar](lean/HuellaPar.lean) y [InicioHuella](lean/InicioHuella.lean)
descargan ambas direcciones y la igualdad de los primeros índices.
Por ejemplo, la marca \(m=3\) recorre \(3,4,2,1\), tiene
\((e,j)=(2,1)\) y pide una llegada a \(4X+1\).

## F4-144. La ley al añadir impares

Sea \(x\) uniforme en el sentido de densidad natural, condicionado
a \(\nu_2(x+1)=s\), y sea \(p_s=\Pr(H(x)\le s)\). Se puede fijar
además \(x\bmod 3^a\), con \(a\ge0\). La ley es la de una sola
variable uniforme en las cifras ternarias libres para **todos** los
\(s\). Por (1) sólo se añaden marcas cuando crece \(s\).
En particular \(p_s\) crece en sentido amplio y tiene límite
\(p_\infty\).

En detalle, con cada \(s\) fijo se aplica [el paso a densidad](ESPERA_LIBRE.md#1-palabras-y-paso-a-densidad)
a \(T^s x\). Para un plazo del visitante acotado la prueba usa una
unión finita de palabras inversas y sólo quedan, salvo casos finitos,
condiciones de congruencia y ganancia. Al quitar el tope, se obtiene
la probabilidad de la unión numerable en cifras ternarias por
[la cota de llegadas tardías](SOCIOS_LIBRES.md#1-una-cota-uniforme-para-las-llegadas-muy-tardías).
El corte de (1) y su vuelta traducen esas palabras finitas en
palabras que alcanzan \(2^e(x+1)-m\). La traducción en una cita de
plazo fijo usa sólo su paridad, el corte elegido y la longitud de la
racha. El desplazamiento \(m\) queda fijado por la palabra, porque
en \(1\le m\le2^e\) ya lo determina su resto módulo \(2^{s+e}\).
Así se pueden tomar las uniones en cualquiera de las dos descripciones.

Para una palabra de longitud \(l\) con \(q\) impares su ganancia es
\(3^q/2^l\). Para que el visitante sea menor en parámetros grandes
se requiere ganancia mayor que \(2^e\). La única posible igualdad
es la palabra vacía en \(e=0\), que daría el propio origen.
La legalidad al invertir depende de una clase módulo \(3^q\).
El destino \(2^e(x+1)-m\) es uniforme en cifras ternarias antes de
fijar la clase ternaria. Parando cada ruta en el primer cruce de
la ganancia, el argumento de [Reserva](RESERVA.md) acota el coste
por \(4^{-e}\) antes de condicionar, y por \(3^a4^{-e}\)
después. Las condiciones binarias de salida no cambian la ley.

Las marcas con \(j\) impares son las únicas que pueden aumentar
\(p_{j-1}\) al pasar a \(p_j\). Antes de 1 cada paso impar aumenta
el valor al menos por \(4/3\), así que \(2^e\ge (4/3)^j m\).
Se deduce
\[
 \sum_{j\ge1}(16/9)^j(p_j-p_{j-1})
  \le3^a\sum_{m\ge3\ {\rm impar}}\frac1{m^2}<3^a/4.            \tag{2}
\]
La última suma se acota telescopando \(1/(m^2-1)\).
El coste conjunto de las marcas con \(e\ge E\ge1\) es a lo sumo
\(3^a2^{-E}\), pues por cada \(e\) caben a lo sumo \(2^{e-1}\)
impares. Ningún cálculo supone independencia entre marcas.

## F4-145. El factor crítico de la racha

De hecho para \(a\) fijo se tiene
\[
 \sum_{j\ge1}(9/4)^j(p_j-p_{j-1})<\infty,\qquad
             p_\infty-p_s=o((4/9)^s).                          \tag{3}
\]
Para verlo, en la trayectoria de \(m\) hasta la primera llegada
a 1, sea \(P\) el producto de \(1-1/(3u)\) sobre los sitios impares
anteriores. Se cumple
\[
                  2^e=(3/2)^j m P.
\]
Vamos a acotar \(P\) por abajo uniformemente en la marca.

En la octava \([2^k,2^{k+1})\) separar las entradas a distancia
menor que \(k+1\) de la llegada final. Son a lo sumo \(k+1\).
En las demás, las imágenes por \(F^{k+1}\) son distintas porque
tienen tiempos restantes distintos hasta la primera llegada. La
[cota de imágenes (3)](SOCIOS_LIBRES.md#1-una-cota-uniforme-para-las-llegadas-muy-tardías)
vale también para \(F\) y da \(O(2^{35(k+1)/36})\) imágenes.
En efecto, cambiar el signo del sumando deja la biyección de
paridades módulo \(2^{k+1}\) y sólo reduce la cota superior
\(F^l u\le3^{w_l^F(u)}u/2^l\). Para peso menor que \(3l/5\)
hay menos de \(3^{3l/5}\) destinos bajo \(2^l\) y para el resto
hay a lo sumo \(2^{35l/36}\) palabras.

Dividiendo las cantidades de cada octava por \(2^k\) y sumando,
\(\sum 1/u\) queda uniformemente acotada. Como \(u\ge3\) en los
factores del producto, también lo está \(-\log P\). Por tanto
\((9/4)^j4^{-e}\ll m^{-2}\). Se suma como en (2) y la cola de la
serie convergente prueba la segunda afirmación de (3).

Para un prefijo fijo de longitud \(d\) y peso \(W\) con
\(X=T^d x\ge x,\ Q=3^W/2^d>1\), se puede trabajar con \(b=x\)
y \(X\) en (1). En \(x=a_0+2^d3^B v\), \(X\) fija \(W+B\)
cifras ternarias y la ganancia necesaria es al menos \(2^e Q\).
En caso de igualdad se comprueba también el término constante.
El coste se multiplica a lo sumo por \(3^{W+B}/Q^2\) respecto de
\(4^{-e}\). Con ese factor siguen valiendo las dos estimaciones
para la ley de \(H(x)\le d+s\) al fijar \(\nu_2(X+1)=s\).
Las afirmaciones de densidad y momentos son pruebas escritas.
