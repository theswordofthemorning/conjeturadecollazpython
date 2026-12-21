# Ratón y Vicuñas · La primera reunión dentro de cada padre

[Fase 4](ESTADO.md) · [Representantes](REPRESENTANTES.md) ·
[Ventajas y empates](VENTAJAS.md) · [Reservas](RESERVA.md)

**Alcance.** Prueba escrita con un lema externo de selección de
palabras y con controles enteros locales de los representantes. Las
partes formalizadas se indican en las notas enlazadas. Se permite
cualquier socio menor positivo con cualquier reloj. El paso del
origen sí tiene un corte. Este orden de cuantificadores es esencial.

## Qué se mide

Escribimos \(T x=x/2\) si \(x\) es par y \(T x=(3x+1)/2\) si es
impar, también después de 1. Sea \(w_i(x)\) el número de impares
en las primeras \(i\) entradas desde \(x\), incluida la entrada
inicial si \(i>0\). Ponemos
\[
 H(x)=\min\{j\ge0:\ \exists y\in[1,x)\cap\mathbb N,\
       \exists D\ge0,\quad T^D y=T^j x\},
\]
con mínimo infinito si el conjunto es vacío. Por prolongación
simultánea, \(H(x)>h\) equivale a que ningún menor alcance el sitio
\(T^h x\). Definimos
\[
 \alpha=\log_3 2,\quad R=\alpha^{-\alpha}(1-\alpha)^{-(1-\alpha)},
 \quad F(n)=(R/2)^n(n+1)^{-3/2}.
\]

En el conjunto de todos los enteros positivos el orden \(F(n)\)
para la densidad de \(H(x)>n\) está en [Weaver, *The first meeting
with a smaller Collatz orbit*, teorema 1](https://rstation.ai/problems/collatz/papers/178/v1).
Una cota inferior global puede concentrarse en parte de los residuos.
Aquí se fija **uno cualquiera** de los 6800 padres
\(x=r+589824t\), \(t\ge0\), y se obtiene el mismo orden dentro de él.

### Resultado por padre

Para cada \(n\) la densidad natural relativa se toma en \(t\) y
después se estudia su orden al crecer \(n\). Se tiene
\[
 \operatorname{dens}_t\{H(r+589824t)>16+n\}\asymp F(n).       \tag{1}
\]
Más aún, fijar \(0<\varepsilon<1\). Para cada padre se eligen
\(a=r+589824t_0\) según la tabla de [F4-118](evidencia/118.csv) y
**una** reserva \(B\ge2\), independiente de \(n\). Para todo \(n\)
suficientemente grande hay
\[
 \gg_{\varepsilon,r} R^n(n+1)^{-3/2}                          \tag{2}
\]
clases de \(v\bmod 2^n\) en
\(x=a+2^{16}3^B v\) en **cada una** de las cuales la densidad de
\(H(x)>16+n\) es al menos \(1-\varepsilon\). Como
\(t=t_0+3^{B-2}v\), son otras tantas casillas distintas de \(t\).
La misma \(B\) se puede usar en los 6800 padres de manera simultánea.

Así, ni siquiera agotando todos los relojes del socio se cubre
cada padre entero con una fecha finita del origen. Al mismo tiempo,
(1) tiende a cero. Ninguna de estas conclusiones decide si hay
**un entero fijo** \(x>1\) con \(H(x)=\infty\).

## 1. Palabras y paso a densidad

Una palabra directa de longitud \(d\) y peso \(u\) determina una
clase binaria y la aplicación afín
\[
  Z=G(y+c)=Gy+b,\qquad G=3^u/2^d,\qquad
  c=\sum_{0\le i<d,\ i\text{ impar en la palabra}}
        2^i/3^{w_i+1}.                                      \tag{3}
\]
La suma recorre las posiciones cuyo **bit** vale 1. Si hay
\(e=d-u\) ceros, \(0\le c<2^e\), sumando la geométrica
\(\sum_{p=0}^{u-1}(2/3)^p/3\). En sentido inverso cada palabra es
legal en una clase de \(Z\bmod 3^u\). Basta la integridad de la
expresión inversa, pues al deshacer cada paso la divisibilidad por
tres está forzada por la integridad final y la coprimalidad de 2 y
3. Las paridades también quedan forzadas. En particular, para un
\(Z\) fijo hay a lo sumo \(2^e\) palabras legales con esos \(d,u\).
En efecto sus orígenes enteros están en un intervalo semiabierto
de longitud \(2^e\) y cada entero da una sola palabra directa.
Para aplicar el argumento a residuos se elige un levantamiento
positivo suficientemente grande.

Fijada una progresión con una palabra del origen hasta \(h\), el
objetivo \(T^h x\) crece afínmente. Para cada plazo finito del
visitante, la existencia de un menor equivale, salvo un conjunto
finito, a una unión de condiciones de legalidad y precio. Hay que
tener \(G_y>G_x\) o bien \(G_y=G_x\) con origen estrictamente menor
por el término constante. Para reunir en \(h\) se deben considerar
todos los plazos. Se puede pasar al límite por la [cota de las
llegadas tardías](SOCIOS_LIBRES.md#1-una-cota-uniforme-para-las-llegadas-muy-tardías).
En efecto, si algún prefijo tiene ganancia menor que 1, se desciende
para todo \(x\) suficientemente grande. En el caso restante
\(x\le T^h x\le(3/2)^h(x+1)\), la imagen es inyectiva en la
progresión y la prueba por octavas allí dada sólo usa estos hechos
y una proporción positiva fija de entradas. El factor al dividir por
esa proporción puede depender de la progresión y de \(h\).
Se hace este paso **con cada \(h\) fijo**. La densidad coincide
por ello con la probabilidad de la unión numerable de las pruebas
afines en el parámetro uniforme en las cifras ternarias.

En particular (1) por arriba se sigue del resultado global y del
índice fijo \(589824\). También resulta contando caminos binarios
con \(w_i\ge\alpha i\) hasta el corte por la cota de la sección 2.

## 2. Un conjunto de palabras finales y dos controles

Escribiremos \(m\) para la longitud de la parte final de la palabra
y \(s=\lceil\alpha m\rceil\), \(N_m=R^m/(m+1)^{3/2}\).
Se usa el siguiente resultado externo específico de [Weaver,
*Ternary harmonic moments and Collatz orbit occupation*, sección 5.4,
«Bounded inverse gains at zero allowance»](https://rstation.ai/problems/collatz/papers/176/v1),
utilizado también en la [sección 3 del artículo 178](https://rstation.ai/problems/collatz/papers/178/v1).

Hay constantes \(C_0,D_0\) y \(\gg N_m\) palabras \(\omega\) de
longitud \(m\) y peso \(s\), tales que sus pesos parciales satisfacen
\(w_i\ge\alpha i\), su \(c\) en (3) no excede \(C_0\) y sobre su
clase terminal módulo \(3^s\) toda ruta inversa legal que usa hasta
\(s\) impares tiene ganancia a lo sumo \(D_0\). La clase terminal es
la de todos los destinos de esa palabra. Se puede guardar una
palabra por clase, pues por (3) se pierden a lo sumo
\(\lfloor C_0\rfloor+1\) por cada una. Llamaremos \(\mathcal W_m\)
a la selección y \(c_*>0\) a una constante tal que
\(\#\mathcal W_m\ge c_*N_m\) para \(m\) grande.

Damos los controles de conteo que se usarán sobre esas clases.
Para una moneda de parámetro \(p\) fijo entre 0 y 1, el paseo de
incrementos bit menos \(p\) desde altura \(a\ge0\), obligado a
permanecer no negativo, termina en un punto fijo \(b\ge0\) a
tiempo \(l\) con probabilidad a lo sumo
\[
 C_p(a+1)(b+1)/(l+1)^{3/2}.                                   \tag{4}
\]
Vale también al cambiar el signo de los incrementos. Una prueba
elemental consiste en usar tres tramos de longitudes comparables.
La supervivencia del primero cuesta \(O_p((a+1)/\sqrt{l+1})\).
En efecto, detener la suma centrada en la primera salida de
\([-a,\sqrt l]\) o en el plazo del tramo. La suma detenida \(S\)
satisface \(-A\le S\le U\) con \(A=a+1,\ U=\sqrt l+1\).
Por independencia de los incrementos futuros,
\(E S=0,\ E S^2=p(1-p)E\tau\). De
\((S+A)(U-S)\ge0\) sale \(E\tau\le AU/(p(1-p))\).
Usar esta media para el coste de agotar el tramo y \(E S=0\)
para la probabilidad de salida alta. Leer el último tramo al
revés desde \(b\) con signo cambiado. Fijados los dos extremos,
en el medio queda una masa binomial puntual \(O_p(1/\sqrt{l+1})\).
Los tramos cortos se absorben en la constante.

Con \(p=\alpha\) resulta de (4) que el número de palabras que
mantienen \(w_i\ge\alpha i\) y terminan con peso al menos \(s+G\)
para \(G\ge0\) entero es
\[
 \ll (1+G)\big((1-\alpha)/\alpha\big)^G N_m.                    \tag{5}
\]
Se divide cada probabilidad por la de una palabra de ese peso
y se suma la geométrica con el factor lineal.

Ahora se lee en orden inverso hasta acabar de usar el impar número
\(s\). Escribimos la longitud como \(m+j\). Entonces
\(j\ge-j_0\) para una constante \(j_0\) por la cota \(D_0\).
Denotemos por \(M_j(\omega)\) el número de rutas de esa longitud
que se detienen así sobre la clase de \(\omega\). Cada ruta
determina una sola clase módulo \(3^s\). Por tanto
\[
 \sum_{\omega\in\mathcal W_m} M_j(\omega)
 \ll (1+j_+)(1-\alpha)^{-j} N_m.                               \tag{6}
\]
En efecto, el paseo inverso con altura
\(\log_3 D_0+\alpha i-w_i\) no baja de cero y termina a altura
\(\log_3 D_0+\alpha(m+j)-s\). Aplicar (4), dividir entre
\(\alpha^s(1-\alpha)^{m+j-s}\) y usar \(m+j\ge m-j_0\).


Para todo intervalo fijo y finito de \(j\) se pueden descartar
menos de \(c_*N_m/4\) clases de manera que en las demás el término
**aditivo** \(b\) de (3) de **cada** una de las rutas de ese
intervalo sea menor que una constante \(Q\). En efecto,
\(b\) es un tercio de la suma de las ganancias de prefijo inverso
en las posiciones impares, contando el paso impar. A altura \(z\)
del paseo anterior la ganancia es \(D_0 3^{-z}\). En cada posición
\(i\), acotar por (4) los dos tramos a ambos lados de esa posición.
Los posibles \(z\) están separados por una unidad, así que al sumar
contra \(3^{-z}\) el factor \((1+z)^2\) cuesta una constante.
Para \(l=m+j\) se usa
\[
 \sum_{i=0}^l (1+i)^{-3/2}(1+l-i)^{-3/2}\ll (1+l)^{-3/2}.
\]
Se sigue que la suma de los \(b\) sobre las rutas y clases del
intervalo es \(O_{\text{intervalo}}(N_m)\). Basta elegir \(Q\)
grande. El índice \(j\) siempre se refiere a la longitud de esta
ruta inversa final y puede ser negativo.

## 3. Elegir la reserva ternaria

Sea \(Y=T^{16}a,\ W=w_{16}(a)\ge11\), y
\(A=2^{16}(Y+1)/3^W\). Se emplea la propiedad
[`reserva`](lean/ReservaPar.lean) comprobada para los representantes
en [F4-118 y F4-125](RESERVA.md). Para
\[
 I_h=[3^h(Y+1)-2^h,\ 3^h(Y+1)),\qquad h\ge0,
\]
si \(z>0\) entero y \(T^\nu z\in I_h\), entonces \(z\ge a\).
Si además \(z<A\), se cumple
\(2^{16}3^{w_\nu(z)}\le2^\nu3^{W+h}\).

Llamaremos centro para \(B\) a un par \((\nu,z)\) de enteros con
\(\nu\ge0,\ z>0\), tal que, para algún \(h\ge0\),
\[
 w_\nu(z)=W+B+h,\qquad T^\nu z\in I_h.
\]
Pongamos \(\lambda_\nu=2^{\nu-16}/3^B\). Por (3) se tiene
\(z<A\lambda_\nu\). En particular \(\lambda_\nu\ge1\) por la
propiedad anterior. Esta es la cuenta de [CostoPar](lean/CostoPar.lean).

**Para todo \(M>1\) existen \(B\) arbitrariamente grandes sin
centros con \(\lambda_\nu\le M\).** De hecho, los \(B\) que admiten
uno de esos centros tienen densidad cero. Para probarlo hay sólo
finitos \(z<AM\) que considerar. Con \(z\) fijo, la sucesión
\[
 P_i=2^i T^i z / 3^{w_i(z)}
\]
es no decreciente. En un centro,
\[
  P_\nu=A\lambda_\nu
        \left(1-\frac{c}{3^h(Y+1)}\right),\qquad 1\le c\le2^h.
\]
Si hay centros con \(\lambda_\nu\le M\) para infinitos \(B\),
sus \(\nu\) tienden a infinito y \(P_i\) tiene límite positivo
finito. La órbita no puede repetirse, ya que en un ciclo positivo
el cociente \(P_i\) se multiplica en cada vuelta por un factor
estrictamente mayor que 1. Por eso \(h\) tiende a infinito a lo
largo de tales centros. Entonces \(\lambda_\nu\) converge a una
constante positiva para ese \(z\). La parte fraccionaria de
\(B\log_2 3\) queda a distancia tendiente a cero de un punto fijo
del círculo. Esto sólo puede ocurrir en una sucesión de densidad
cero. Por ejemplo, fijar \(k\) y tomar un arco tan corto que no
contenga dos de \(k\) rotaciones consecutivas de ángulo
\(\log_2 3\), que es irracional. La densidad superior es a lo sumo
\(1/k\) para todo \(k\). La unión sigue siendo finita al variar \(z\)
y los 6800 padres.

Elegimos \(M\) con \(2A/M<\varepsilon/3\) y fijamos uno de esos
\(B\ge2\). Usaremos
\[
 \sum_{\text{centros }(\nu,z)}\lambda_\nu^{-2}
 \ \le\sum_{\lambda_\nu>M} A/\lambda_\nu \ \le 2A/M .            \tag{7}
\]
Cada \(z,\nu\) fija \(h\). No se ha elegido todavía la longitud
del prefijo que va a seguir al corte 16.

## 4. Corte de cualquier visitante

Después de los 16 bits de \(a\) se imponen las paridades
\[
 P=1^J\,0\,1^L,\quad K=J+1+L,\quad \omega\in\mathcal W_m.
\]
El tamaño de \(J,L\) se fijará en la sección 6. Cada palabra
\(P\omega\) se realiza en una sola clase de \(v\bmod2^{K+m}\)
en \(x=a+2^{16}3^Bv\). Se debe a que \(T^{16}x=Y+3^{W+B}v\)
tiene pendiente impar. Escribimos \(v=v_*+2^{K+m}q\),
\(S=W+K-1\), \(N=S+B\). El destino de fecha \(16+K+m\)
tiene paso \(3^{N+s}\) en \(q\) y la ganancia del origen es
\[
 G_x=3^{S+s}/2^{16+K+m}\ \ge\ (3^W/2^{16})(3/2)^K/3 .
\]
Tomamos siempre \(K\) tan grande que \(G_x>D_0\).
La clase del destino módulo \(3^s\) es la de \(\omega\) en la
sección 2. Todo competidor de ganancia al menos \(G_x\) usa
más de \(s\) impares.

Desde el destino se sigue la ruta inversa del competidor. Si
alcanza \(s+N\) impares, se corta en el primero de esos momentos.
Si usa menos, se toma la ruta completa. Escribamos
\[
 \begin{array}{ll}
 \text{pasos hasta el corte}&D'=K+m+\nu,\\
 \text{impares hasta el corte}&u'=S+s+k,\qquad k\le B,\\
 \text{cociente de ganancias}&\lambda=G_x/G_{\rm corte}
                           =2^{\nu-16}3^{-k}.
 \end{array}                                                   \tag{8}
\]
En una ruta completa con \(k<B\) se necesita \(\lambda\le1\),
con un origen estrictamente menor si vale la igualdad.

En el caso \(k=B\), el antepasado del corte es uniforme en las
cifras ternarias de \(q\), pues su paso es \(2^{D'}\).
Para completarse, una ruta con \(\lambda>1\) necesita otra ganancia
al menos \(\lambda\). Su probabilidad condicional es a lo sumo
\(\lambda^{-2}\). En efecto, parar las palabras inversas cuando
su ganancia \(G\) alcanza por primera vez \(\lambda\). Para cada
una, con \(v'\) impares en \(l\) pasos, la probabilidad de legalidad
es \(3^{-v'}\). Al multiplicarla por \(G^2\) se obtiene
\((3/4)^{v'}(1/4)^{l-v'}\). Esas palabras no se prolongan unas
a otras, así que la suma de los pesos es a lo sumo 1. Las clases
ternarias sí pueden solaparse. La cota de unión basta.

## 5. Control de todos los cortes largos

Hasta el impar inverso \(s\) se usaron \(m+j\) pasos. Entre ese
punto y el corte (8) quedan \(K+\nu-j\) pasos, de ellos
\(W+K-1+k\) impares, de modo que el número de pares es
\[
 e=\nu-j-W+1-k\ge0.                                            \tag{9}
\]
Elegir \(V>16+B\log_2 3\). Para \(\nu>V\) necesariamente \(k=B\).
Fijada la ruta hasta \(s\) y fijado \(e\), hay a lo sumo \(2^e\)
continuaciones al corte, por (3). Desde allí la cota de la sección 4
se aplica a cada una. Así, sumada sobre \(\omega\in\mathcal W_m\),
la probabilidad de todos los cortes con \(\nu>V\) es a lo sumo
\[
 C_{B,W}N_m\sum_{j\ge-j_0}
 (1+j_+)\,[4(1-\alpha)]^{-j}
 \sum_{\substack{e\ge0\\j+W-1+B+e>V}}2^{-e}.                  \tag{10}
\]
Aquí se usó (6) y
\(2^e\lambda^{-2}=2^{32}3^{2B}4^{-(j+W-1+B)}2^{-e}\).
Como \(4(1-\alpha)>1\), la suma sin \(N_m\) tiende a cero al
crecer \(V\). Fijamos \(V\) de modo que se pierdan a lo sumo
\(c_*N_m/4\) palabras al descartar aquellas para las que la
probabilidad supera \(\varepsilon/3\). Esta elección no depende
de \(K,m\).


## 6. Los cortes restantes se reducen a una lista finita

En \(\nu\le V\) los índices \(\nu,k,j,e\) toman sólo una cantidad
finita de valores, independiente de \(K,m\). En efecto \(j\ge-j_0\).
Si \(k=B\), usar (9). Si \(k<B\), de \(\lambda\le1\) se obtiene
\(k\ge\alpha(\nu-16)\), y por (9)
\[
  (1-\alpha)\nu\ge j+W-1-16\alpha.
\]
Esto da las dos cotas para \(\nu\), luego para \(k\) y por fin
para \(j,e\). Sobre este intervalo finito de \(j\) usamos la
restricción de término aditivo \(Q\) de la sección 2.

Llamemos \(y'\) al sitio del corte (8). Como función del parámetro
original \(v\) tiene la forma
\[
 y'=z+2^\nu3^{B-k}v,\qquad
 z=\lambda(a+c_x)-c_{y'},                                    \tag{11}
\]
donde \(c_x,c_{y'}\) son los términos normalizados de (3).
Hay una cantidad **finita** de posibles \(z\), también independiente
de \(K,m\). Para verlo, el prefijo de \(x\) antes de \(\omega\)
tiene \(17-W\) pares. Su término normalizado es menor que
\(2^{17-W}\) y la parte restante aporta a lo sumo \(3C_0/G_x\)
porque \(3^s/2^m<3\). Para \(y'\), el prefijo anterior a los
últimos \(m+j\) pasos tiene \(e\) pares y la parte restante aporta
a lo sumo \(Q/G_{\rm corte}\). Por (8) y la finitud de los índices
ambos términos quedan acotados. Además \(y'\) es entero para cada
levantamiento positivo suficientemente grande, ya que la legalidad
hasta el corte depende de una clase fijada. De (11) se deduce
\(2^{\max(0,-\nu)}z\in\mathbb Z\). Se incluyen valores nulos y
negativos, que no se pueden excluir por un supuesto sobre el socio
en el punto de referencia.

### Desfase no negativo

Si \(\nu\ge0\), las primeras \(\nu\) paridades de \(y'\)
son las de \(z\), extendiendo \(T\) a los enteros con las mismas
reglas. En el corte 16 del origen y \(\nu\) del visitante se tiene
\[
 X=Y+3^{W+B}v,\quad
 Z=T^\nu z+3^{w_\nu(z)+B-k}v,\quad
 g=W+k-w_\nu(z).
\]
El estado de [Ventajas](VENTAJAS.md) es
\((g,d)\) con \(d=3^{g_+}(Z+1)-3^{(-g)_+}(X+1)\).
La variable \(v\) se cancela. Se cumple la condición de preparación
salvo que \(g=-h\le0\) y \(T^\nu z\in I_h\). En ese caso
\(T^\nu z>0\) implica \(z>0\), y \(z\ge a\) por la sección 3.
Si \(k<B\) y \(\lambda=1\), (11) no da un menor. Con
\(\lambda<1\), (3) implica \(z<A\lambda<A\) y la propiedad de
reserva da \(\lambda\ge1\), imposible. Si \(k=B\), tenemos
precisamente un centro de (7).

Para una \(\omega\) fija cada centro determina a lo sumo una
ruta al corte. En efecto \(\nu,z\) fijan \(D'\) e \(y'\) en (11)
y una entrada concreta determina sus paridades. Sus posibles
continuaciones cuestan en total menos de \(\varepsilon/3\) en
probabilidad por (7). Esto vale para cada \(\omega\), antes de
hacer promedios.

### Desfase negativo

Si \(\nu=-p<0\), elegir \(J\ge p\). Se alinea el visitante en
el paso cero con el origen en el paso \(16+p\). Ahora
\[
 X+1=(3/2)^p(Y+1+3^{W+B}v),\qquad Z=y',\qquad
 g=W+p+k.
\]
También aquí \(\lambda\le1\), pues para \(k=B\) se tiene
\(\lambda<1\). Luego
\[
 g\ge W-16\alpha+(1-\alpha)p>0 .
\]
El entero \(d=3^g(Z+1)-(X+1)\) vuelve a ser independiente de
\(v\). Si el valor calculado a partir de los datos fuese
fraccionario, ya no representaría una pareja física. Esta alineación
evita atribuir paridades enteras a un \(z\) fraccionario.

### El empate obligatorio

En ambos casos, desde la alineación hasta el destino se compara
paso por paso y se suma al \(g\) de entrada el bit del origen
menos el del visitante. Por (8), **toda** ruta al corte debe
terminar con \(g=0\). Queda una lista finita de estados preparables
independiente de \(K,m\), con un retraso fijo \(p\) en el segundo
caso y \(p=0\) en el primero. Para cualquier \(G>0\) se pueden
elegir \(J,L\) comunes tan grandes que \(1^{J-p}0\,1^L\)
deje a cada uno con ventaja al menos \(G\), según
[la prueba de preparación](VENTAJAS.md). En concreto, para cada
estado basta que \(J-p\) sea suficientemente grande, tras lo cual
se fija \(L\) para la lista.

A partir de ese punto cada bit del origen determina el bit del
visitante por un cambio invertible que depende sólo del estado
previo. También se ve físicamente al variar \(v\) en la clase de
\(P\). Después de \(16+K\) y \(K+\nu\) pasos respectivamente
ambas pendientes en el nuevo parámetro son impares, pues
\(K+\nu\ge0\) y los factores binarios de (11) se cancelan justo
en esos plazos. Si una clase no realiza el estado, no hay ruta que
contar. Por [la inyección de los empates](VENTAJAS.md), para cada
estado el número de palabras de peso \(s\) perdidas está acotado por
el de las palabras que mantienen el mismo suelo y terminan con peso
al menos \(s+G\). En (5) elegir \(G\) tan grande que la suma sobre
toda la lista sea menor que \(c_*N_m/4\). Sólo entonces se fija el
prefijo común.

## 7. Cierre del recuento

Se partió de al menos \(c_*N_m\) palabras. Se han descontado, a
lo sumo, tres cuartas partes de ese mínimo por el término aditivo,
los cortes largos y los empates de la lista. En cada una de las
restantes, la probabilidad de reunión está acotada por la suma de
los costes de centros y de cortes largos, menor que \(\varepsilon\).
Por la sección 1 esto vale en densidad natural, con los dos relojes
tal como se indicaron. Para \(n=K+m\), el prefijo fijo altera
\(N_n\) sólo por un factor constante al pasar de \(m\) a \(n\).
Resulta (2). Cada clase cuesta la proporción
\(1/(3^{B-2}2^n)\) en su padre, y de ahí (1).

En el orden de elección, primero se fijan los datos del padre,
\(\varepsilon\) y las constantes de las palabras finales. Después
se fijan \(M,B,V,Q\), la lista, \(G,J,L\). Se deja libre la longitud
\(m\) y, para cada una, se cuentan enteros hasta un límite que tiende
a infinito. La afirmación no prescribe una altura de muestra común
para todos los cortes. Tampoco da valores numéricos adecuados de
\(J,L\) para el caso \(n=373\). Para ese caso sí hay
[ejemplos y plazos explícitos](RESERVA.md).
