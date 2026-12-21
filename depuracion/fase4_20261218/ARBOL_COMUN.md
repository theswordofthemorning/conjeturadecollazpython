# Leonas y Vicuñas · Un árbol común para todos los relojes

[Estado](ESTADO.md) · [Espera libre](ESPERA_LIBRE.md) ·
[Ventajas](VENTAJAS.md) · [Bandas](CEROS_AISLADOS.md) ·
[Control del cálculo](control/comprobarComun.sh)

Para \(T(x)=x/2\) en el par y \(T(x)=(3x+1)/2\) en el impar,
contar los impares **antes** de \(J\) mediante \(W=w_J(x)\).
Se sigue tras 1. En cada uno de los 6800 padres \(x=r+589824t\),
\(t\ge0\), elegir el [representante](evidencia/118.csv)
\(a_r=r+589824t_0\). Sean
\[
 L=\log_2 3,\quad \alpha=1/L,\quad p=1-\alpha,\quad
 \beta=-\alpha\log_2\alpha-p\log_2 p=0{,}949955527\ldots,\qquad
 N_m=\frac{2^{\beta m}}{(m+1)^{3/2}}.
\]

## Qué se consigue

Para todo \(\epsilon>0\) se pueden elegir un solo \(B\ge2\),
un conjunto de tritos \(C\subset\mathbb Z_3\) de medida de Haar
al menos \(1-\epsilon\) y un árbol binario de paridades después de
16. Se aplica a las 6800 progresiones
\[
                       x=a_r+2^{16}3^B v.                       \tag{1}
\]
Cada prefijo del árbol, con **cualquier** \(v\in C\) en las cifras
ternarias, sigue sin [cierre por las tres filas](FIN_DE_RACHA.md)
a toda precisión y con cualquier reloj del visitante. El mismo
árbol y el mismo \(C\) sirven a la vez en todas las fechas y filas.
Los bits de \(v\) que realizan el prefijo pueden diferir entre filas.

* Desde cualquier nodo quedan \(\asymp N_m\) continuaciones de
  longitud \(m\), con constantes por nodo. Todas admiten ramas
  con infinitos unos y ceros. En cualquier subárbol de descendientes
  hay bloques completos con las \(2^b\) opciones para todo \(b\)
  tras algún prefijo adicional.
* En la distancia \(2^{-i}\) al diferir por primera vez después
  de \(i\) paridades, la dimensión de Hausdorff de las ramas es
  \(\beta\) y su medida en esa dimensión es cero, incluso dentro de
  cada nodo. El orden del recuento es el máximo que permite la
  ausencia del pase directo.
* Es posible tomar **\(B=373\)** con medida **mayor que 0,9976**.
  Aquí se fijan 371 tritos de \(t\) en (1). La medida se refiere
  a los tritos posteriores. En otra versión, con **precisión fija**
  \(u\ge2\), se toma \(B=u\) y se obtiene un árbol así para
  la columna completa, sin excluir tritos. En esta versión se
  mantiene el límite de peso del visitante fijado por \(u\).

Cada par de prefijos finitos de paridades y de tritos se realiza
en una progresión de enteros. Ningún árbol finito que decida adaptando
bits o tritos puede agotar por estos pases la progresión de un nodo
con los tritos de (1) en la primera versión. Una sucesión infinita de
esos prefijos compatibles puede carecer de representante natural.
Por tanto esto tampoco determina la existencia de un natural sin socio.
Las constantes asintóticas quedan implícitas. Para recuentos en
373 bits y hasta 14 tritos véase [F4-262](CEROS_AISLADOS.md).

## F4-263. El término aditivo que se necesita controlar

Una ruta de longitud \(l\) y peso \(i\) tiene forma
\(G(y+c)=Gy+b,\ G=3^i/2^l\). Con \(e=l-i\) se tiene
\(0\le c<2^e\). Una ruta inversa es legal en una única clase de su
destino módulo \(3^i\). Usamos [las identidades y el recuento de
paseos detenidos](ESPERA_LIBRE.md#1-palabras-y-paso-a-densidad).

Se cuenta hasta llegar al impar inverso \(s=\lceil\alpha m\rceil\)
exactamente al último paso. Se fija \(l=m+j-E\ge s\) y se exige
ganancia a lo sumo \(2^{h+E}\) en cada prefijo inverso.
Para el numerador \(A=2^l b\) hay dos recurrencias, al poner
el bit \(r\) antes o después de la ruta,
\[
        A_{\rm antes}=2A+r3^i,\qquad A_{\rm después}=3^r A+r2^l.
\]
Se calcularon la cantidad y las sumas de las potencias primera a
séptima de \(A\). En el primer sentido se para al llegar al peso
pedido. En el segundo se empieza en impar y se controla la ganancia
del sufijo restante. Se comprobaron 412 combinaciones, 369 no
vacías, con \(h=3,\ E=0,\ldots,4,\ j=-3,\ldots,6\) y diez valores de
\(m\) de 1 a 373. En 142 se reprodujeron además todas las entradas
directamente. Para \(m=373\) la mayor media de \((b/2^E)^2\) cae
entre 858,558236 y 858,558237, en \(E=0,\ j=-1\).

[Inversión](control/momentoInverso.py) · [Avance](control/momentoDirecto.py) ·
[Potencias de orden superior](control/momentosAltos.py) ·
[Momentos](evidencia/comun/momentos.csv) · [Órdenes 3 a 7](evidencia/comun/altos.csv) ·
[Resumen](evidencia/comun/resumen.csv). El cálculo finito ensaya el
procedimiento. La cota uniforme se prueba a continuación.

## F4-264. Control de todas las rutas y todos los desplazamientos

A fecha \(J\), destino \(Z=T^J x\), decimos que hay **pase** a un
objetivo de peso efectivo \(v_*\) si una ruta de \(d\) pasos y
\(i\le v_*+u\) impares, desde un \(y\ge0\), llega al objetivo y
\[
           2^d3^{v_*}\le2^J3^i,\qquad y<x\text{ en el empate}.
\]
La precisión \(u\) corresponde al paso \(2^J3^u\) del origen.
En (1) se puede subir a cualquier \(u\ge B\) fijando los tritos
correspondientes de \(v\). En cada congruencia se emplean
representantes enteros positivos tan grandes como haga falta.
La [invariancia del precio](lean/PrecioLibre.lean) permite hacerlo.
La ausencia a toda precisión significa ausencia de la unión de
estas pruebas finitas. Para la versión fija se usa sólo \(u=B\).

Escribir \(S\) si no hay pases a **ninguna** de las bandas
\(I_f(Z)=[3^f(Z+1)-2^f,3^f(Z+1))\), de peso efectivo \(W+f\).
En destinos unidad módulo 3 se excluyen así \(D,R\). Supondremos
\(3^W>2^J\). Basta para \(S\) la siguiente condición más fuerte,
que llamaremos \(S_2\). Para todo \(E\ge0\) y \(1\le\mu\le2^E\)
se excluyen las visitas a
\[
 U_{E,\mu}=2^E(Z+1)-\mu,\quad
 i\le W+u,\quad 2^{d+E}3^W\le2^J3^i
\]
con la misma condición de orden. En efecto, un pase a \(I_f\)
requiere al menos \(f\) impares. Retirar un sufijo que tenga
exactamente \(f\) impares y longitud \(E\). Su entrada es inferior
a \(2^E(Z+1)\) por la pendiente. La diferencia \(\mu\) recorre
\(E\) pasos de \(F(a)=a/2\) en par y \((3a-1)/2\) en impar,
con las mismas paridades que el sufijo, y termina entre 1 y \(2^f\).
Sólo los \(E-f\) pares pueden disminuirla, de modo que
\(\mu\le2^E\). El precio resultante sería el prohibido.
[Diadica.seguro](lean/Diadica.lean).

### Una selección independiente de las filas

Fijar un entero \(b_0\ge0\). Tras una palabra \(\omega\) de
longitud \(m\) se quiere admitir **cualquier** palabra \(\sigma\)
de longitud \(\ell\le b_0\), incluidas las vacías. Escribir
\(a=w(\sigma)\). Partir de las \(\gg N_m\) palabras de peso \(s\),
con \(Lw_i-i\ge0\) en todo prefijo y \(c\le C_0\), de
[F4-166](ATOMOS.md#f4-166-un-control-uniforme-al-cambiar-el-sitio-de-lectura).
Conservar una por clase terminal \(v_\omega\bmod3^s\), lo que
cuesta un factor acotado. Para evaluar \(S_2\) tras \(\sigma\),
el resto que se examina es
\[
              \phi(v_\omega)=2^E(T_\sigma(v_\omega)+1)-\mu .
\]
Aquí \(T_\sigma\) es la aplicación afín de la palabra prescrita,
válida en las cifras ternarias por ser 2 una unidad. La pendiente
es \(2^{E-\ell}3^a\). En cada nivel ternario \(i\le s\), un
resto de la imagen tiene a lo sumo \(3^a\) preimágenes. La cuenta
(4) de F4-166 usa la inversión de \(\phi\) sólo al recobrar ese
resto. Por tanto cuesta a lo sumo este factor adicional, incluso
si \(i<a\).

Descartar las palabras en que alguna de esas clases de destino
admite una ruta inversa de hasta \(s\) impares con ganancia
mayor que \(2^{h+E}\). Sumando sobre las \(2^E\) opciones de \(\mu\)
y todos los \(\sigma\), se pierden a lo sumo
\[
          C_{b_0}N_m\sum_{E\ge0}2^E(1+h+E)p^{h+E}.
\]
Como \(2p<1\), se fija \(h\) grande conservando \(\gg N_m\)
palabras para todo \(m\) grande.

### Momentos a longitud variable

Para cada clase anterior, recorrer la inversión hasta su impar
número \(s\). Con longitud \(l=m+j-E\), el límite de ganancia da
\(j\ge-h\). Sea \(b\) el término aditivo de esa ruta en sentido
directo. Para todo entero fijo \(k\ge1\), sumando sobre las
\(\omega,\sigma,\mu\) y las rutas de los \(j,E\) dados, se cumple
\[
 \sum\left(1+(b/2^E)^k\right)
 \ \ll_{k,h,b_0}\ (1+E)(1+j_+)(2p)^E p^{-j}N_m,\qquad
             j_+=\max(0,j).                                   \tag{2}
\]
En efecto, una ruta fija la clase de \(\phi\) módulo \(3^s\).
Hay a lo sumo \(3^a\) opciones para \(\omega\) por ruta, \(\sigma\)
y \(\mu\). Con la ley de bits independientes de probabilidad
\(\alpha\) de uno, recorrer en orden inverso desde altura
\(h+E\), sumando \(1-Lr\) por bit \(r\). Se permanece en
altura no negativa y se termina en \(h+j-(Ls-m)\).
La probabilidad de ir de \(z\) a \(z'\) en \(i\) pasos sin salir
es a lo sumo
\[
                  C(1+z)(1+z')(1+i)^{-3/2}                     \tag{3}
\]
por [el argumento en tres tramos](ESPERA_LIBRE.md#2-un-conjunto-de-palabras-finales-y-dos-controles).
Vale también en tramos vacíos.

El término \(b/2^E\) es la suma de \(2^{h-z}/3\) en las alturas
\(z\) **después** de cada impar inverso. Expandir la potencia,
ordenar los \(k\) instantes marcados, permitiendo repeticiones,
y aplicar (3) a los \(k+1\) tramos. Las alturas en cada instante
están separadas por \(L\). Cada suma interior cuesta a lo sumo
una constante por el factor \(2^{-z}(1+z)^2\).
La convolución de \(k+1\) copias de \((1+i)^{-3/2}\) queda
acotada por una constante por \((1+l)^{-3/2}\), separando un
tramo de longitud al menos \(l/(k+1)\) y sumando los demás.
Para contar rutas se divide por \(\alpha^s p^{l-s}\).
Usar \(l\ge s\), \(0\le Ls-m<L\) y sumar los \(2^E\) valores
de \(\mu\). Esto prueba (2).

Fijar \(q=6/5,\ k=7\). Se tiene \(p>1/3\) y \(p q^7>1\).
Descartar las \(\omega\) que para **alguna** de las elecciones
consideradas tengan
\[
                         b/2^E>Q q^{j_+}.                       \tag{4}
\]
La cota (2), dividida por \(Q^7 q^{7j_+}\) y sumada sobre \(j,E\),
cuesta \(O(Q^{-7}N_m)\). Fijar \(Q\) suficientemente grande.
Quedan al menos \(c_*N_m\) palabras, \(c_*>0\) independiente de
\(m\). Para la versión de Haar sola bastaría \(k=2,\ q=7/4\).

## F4-265. Una prolongación común que recupera las bandas libres

Partimos de una lista finita de prefijos a fecha \(J\ge16\) con
\(3^W>2^J\) en cada fila. Cada prefijo en (1) se parametriza por
\[
       x=A+2^J3^B v',\qquad
       v'=(v-v_0)/2^{J-16},\qquad A=a_r+2^{16}3^Bv_0 ,
\]
donde \(0\le v_0<2^{J-16}\) depende de la fila y la palabra.
Es una isometría sobre las cifras ternarias, independiente de los
bits aún por añadir. El argumento vale también con otros inicios
\(x=A+2^J3^B v'\) y sus correspondientes cambios de coordenada.

**Lema.** Dados \(b_0\ge0,\ \eta>0\), existe una preparación
común \(P=1^I0\,1^{I'}\), de longitud \(K=I+1+I'\), y para
cada \(m\) grande hay \(\gg N_m\) palabras \(\omega\) como las
anteriores. Hay una única exclusión de tritos de medida a lo
sumo \(\eta\) en \(v\). Fuera de ella, en cada fila, \(S\)
al comienzo implica \(S_2\), y por tanto \(S\), después de
**cada** \(P\omega\sigma\), simultáneamente en todas las
longitudes e incluyendo todas las \(\ell\le b_0\).
En la versión de precisión fija no hay exclusión.

### Corte del visitante

Escribir \(n=K+m+\ell\), \(q_x=K-1+s+a\) y
\(G_x=3^{W+q_x}/2^{J+n}\). Hacer \(K\) tan grande que
\(G_x>2^h\), lo cual se puede exigir de antemano como cota inferior
sobre \(K\), uniforme por \(3^s\ge2^m\) y \(\ell\le b_0\).
Un infractor de \(S_2\) necesitaría ganancia al menos \(2^EG_x\)
y por la selección usaría más de \(s\) impares.

Desde \(U_{E,\mu}\) detener la inversión en el impar número
\(W+q_x+B\) si se alcanza y, en otro caso, tomar la ruta entera.
Denotar por \(y'\) el sitio de ese corte y escribir
\[
 \begin{split}
  D'&=n+\nu-E,\qquad i'=W+q_x+k,\quad k\le B,\\
  G'&=3^{i'}/2^{D'},\qquad
       \lambda=\frac{2^EG_x}{G'}=2^{\nu-J}3^{-k},\\
  e&=\nu+\ell-j-W+1-a-k\ge0 .                                  \tag{5}
 \end{split}
\]
Aquí \(D',i'\) cuentan pasos e impares en la parte retirada.
Entre los primeros \(s\) impares y el corte hay \(e\) pares.
Si \(k<B\) se exige \(\lambda\le1\). En precisión fija se puede
tomar siempre la ruta entera, incluso en \(k=B\), con la misma
exigencia. Si queda algo por retirar necesita ganar al menos
\(\lambda\).

Como función de \(v'\) se tiene
\[
  y'=z+2^\nu3^{B-k}v',\qquad
  z=\lambda\left(A+c_x+\frac{1-\mu/2^E}{G_x}\right)-c_{y'}.     \tag{6}
\]
Las \(c\) corresponden a las rutas completas desde \(x\) y desde
\(y'\) hasta sus respectivos destinos. El primer término \(c_x\)
está acotado independientemente de \(m,K,E\). Hasta \(P\) inclusive
se gastan \(J-W+1\) pares. La aportación de \(\omega\) es a lo
sumo \(C_0\) dividido por la ganancia hasta \(P\), y la de
\(\sigma\) a lo sumo \(2^{b_0}\) dividido por la ganancia hasta
\(\omega\). Por (4), para el visitante
\[
        0\le c_{y'}< 2^e+b/G'
           \le 2^e+\lambda Q q^{j_+}/G_x .
\]
La realización entera implica \(2^{\max(0,-\nu)}z\in\mathbb Z\).

### Una sola exclusión sobre el parámetro inicial

Tomar \(V>J+BL\). Si \(\nu>V\) debe ser \(k=B\). Por (5)
\(e\le\nu+O(1)\) y \(j\le\nu+O(1)\). Así en **todas** las
rutas y longitudes basta considerar
\[
             y'=z+2^\nu v',\qquad |z|\le C(2q)^\nu .             \tag{7}
\]
La constante se elige antes de fijar \(K\). Para cada entero \(z\)
la condición de una inversión adicional que gane \(\lambda>1\)
cuesta a lo sumo \(\lambda^{-2}\) en medida de \(v'\).
En efecto, detener en el primer cruce de \(\lambda\).
Una palabra inversa de \(i\) impares y \(d\) pasos es legal en un
cilindro de medida \(3^{-i}\), ya que \(2^\nu\) es unidad.
Al multiplicar por su ganancia al cuadrado queda
\((3/4)^i(1/4)^{d-i}\). Las palabras de primer cruce no se
prolongan unas a otras y estos pesos suman a lo sumo uno.

Por tanto se puede excluir una vez para siempre, en el mismo \(v\)
de (1), el conjunto correspondiente a todas las filas y todos los
\(\nu>V\). Cuesta a lo sumo
\[
                       C'\sum_{\nu>V}(q/2)^\nu .
\]
Se elige \(V\) para que sea menor que \(\eta\). No se ha sumado
en \(m\) ni se ha supuesto independencia entre las congruencias.
En la versión fija esos valores de \(\nu\) son imposibles.

**Versión puntual.** Más aún, para un \(v\) dado, salvo un conjunto de
medida de Hausdorff \(\beta\) nula en \(\mathbb Z_3\), existe algún
\(V\) por encima del cual no se presenta ningún caso de (7) con
esa ganancia. En la distancia ternaria de cilindros de diámetro
\(3^{-i}\), poner \(\gamma=-\log_2 p\). Se cumple
\[
  2^{-\gamma}=p,\qquad 3^{\gamma-\beta}2^{-\gamma}=\alpha.
\]
En la cuenta de primer cruce se puede entonces multiplicar
\(3^{-\beta i}\) por la ganancia a la potencia \(\gamma\).
Resulta el peso \(\alpha^i p^{d-i}\) y el coste de cubrir a ese
exponente es \(\le\lambda^{-\gamma}\). Ahora
\(2q<1/p\) ya que \(p<3/8\). La suma para \(\nu>V\) tiende a
cero, con diámetros que también tienden a cero por \(3^i\ge\lambda\).
El conjunto que incurre en infinitos de estos casos tiene medida
\(\beta\) nula. Se puede reunir una cantidad numerable de esas
excepciones, para todos los prefijos y cotas enteras \(C,b_0\).

### Los demás cortes

Si \(\nu\le V\) hay sólo finitos \(\nu,k,j,e\). En efecto, cuando
\(k=B\) usar (5) con \(j\ge-h\). Cuando \(k<B\) usar además
\(k\ge\alpha(\nu-J)\). Esto da
\[
          p\nu\ge j+W-1+a-\ell-\alpha J .
\]
Quedan finitos \(z\) por (6) y el denominador acotado.
No se ha impuesto cota a \(E\). La lista es independiente de
\(K,m\). Puede contener \(z\le0\).

Se alinean las dos rutas para comparar sus próximos bits. Con la
ventaja inicial \(g\) guardar el segundo dato
\[
         d_*=3^{g_+}(Z'+1)-3^{(-g)_+}(X+1)
\]
para el sitio \(X\) del origen y el sitio \(Z'\) del visitante.
En esta notación la [preparación de F4-122](VENTAJAS.md)
se aplica salvo si \(g=-f\le0\) y \(Z'\in I_f(X)\).

* Para \(\nu\ge0\) alinear \(X=T^Jx\) con \(Z'=T^\nu y'\),
  tomando \(g=W+k-w_\nu(y')\). Los primeros \(\nu\) bits de
  \(y'\) son fijos por (6). El parámetro \(v'\) se cancela en
  \(d_*\). Si falla la condición de preparación, sea \(d,i\) el
  reloj y el peso **completos** de la visita a \(U_{E,\mu}\)
  y sea \(l=d-D'+\nu\). Entonces
  \[
       d+E=l+n,\qquad i+f=w_l(y)+q_x .
  \]
  Por ello \(w_l(y)\le W+f+u\) y el precio se transporta
  exactamente a \(J,W+f,l,w_l(y)\), con el mismo \(x,y\).
  Sería un pase a \(I_f(X)\), contra la hipótesis \(S\)
  inicial. Esto incluye el caso en que la parte anterior al
  corte usó tritos adicionales.
* Para \(\nu=-r<0\) pedir \(I\ge r\), alinear \(X=T^{J+r}x\)
  con \(Z'=y'\) y tomar \(g=W+r+k\). En este caso
  \(\lambda\le1\) también cuando \(k=B\), de donde
  \(g\ge W-\alpha J+p r>0\). La cancelación del parámetro se
  obtiene con \(X+1=(3/2)^r(T^J x+1)\). Sólo interesan los
  estados con \(d_*\) entero. Así se evita leer bits de un
  posible \(z\) fraccionario.

En ambos casos el estado determina el siguiente bit del visitante
por el bit del origen o su complemento, y se actualiza sumando a
\(g\) el bit del origen menos el del visitante. Continuar la ruta
de \(y'\) **otros \(E\) pasos reales** después de \(U_{E,\mu}\).
Ahora el reloj es \(D'+E=n+\nu\). El peso desde \(y'\) es
\(i'+t'\) con \(t'\ge0\). Por (5) al terminar la comparación la
ventaja es \(-t'\le0\). Esto sirve incluso si \(D'<\nu\).
La ventaja al terminar \(\omega\) tuvo que ser a lo sumo \(b_0\).

Elegir \(G>0\). Por [F4-122](VENTAJAS.md#f4-121-y-f4-122-preparar-una-ventaja-común)
existen \(I,I'\) comunes que, con el retraso correspondiente,
dejan todos los estados de la lista finita con ventaja al menos
\(G+b_0\) al terminar \(P\). Se pueden tomar tan grandes como
exija la cota sobre \(K\). Para cada estado la lectura de los
bits sobre \(\omega\) conserva los prefijos en ambas direcciones.
Esto vale también como regla binaria sobre todas las palabras,
aunque algunas no realicen la visita. La actualización de F4-122
es entera para cualquiera de los dos bits y la lectura es biyectiva.

Restando \(b_0\) a la ventaja durante \(\omega\), toda visita
obligaría a pasar por cero. [La inyección de F4-120](VENTAJAS.md#f4-119-y-f4-120-una-inyección-para-los-empates)
con esta ventaja desplazada acota las pérdidas por estado por el
número de palabras con el mismo suelo \(Lw_i-i\ge0\) y peso al
menos \(s+G\). Por (3) y la suma por peso, este número es
\[
                    \ll (1+G)(p/\alpha)^G N_m.
\]
Se fija \(G\) para perder menos de \(c_* N_m/2\) en la lista
entera y sólo después se fija \(P\). Queda probado el lema.

## F4-266. Del lema al árbol y a las frecuencias

### Comienzo común

A fecha 16, \(W\ge11\). Los [representantes de F4-118 y
F4-125](REPRESENTANTES.md) satisfacen \(S\) en su columna a cada
precisión fija \(B\), por [F4-261](CEROS_AISLADOS.md). Para
precisión fija ya se puede aplicar el lema.

Para aumentar tritos sin límite, todo pase a \(I_f\) que requiera
más de \(W+f+B\) impares se corta al llegar al impar inverso número
\(W+f+B\). Sean \(Y=T^{16}a_r\) y \(\nu\) la longitud del corte.
El sitio obtenido es \(z+2^\nu v\), con \(z\) entero **impar**
porque el corte se hace en un impar. Por transporte hasta \(v=0\)
se tiene \(z>0,\ T^\nu z\in I_f(Y),\ w_\nu(z)=W+f+B\). Para
ver la positividad basta hacer el traslado en un representante
positivo y usar que el destino en \(v=0\) es positivo. Definir
\(\lambda_\nu=2^{\nu-16}3^{-B}\). Por la reserva se tiene
\(\lambda_\nu\ge1\). La inversión restante cuesta a lo sumo
\(\lambda_\nu^{-2}\) en medida, como en (7).

Por la [selección de centros](ESPERA_LIBRE.md#3-elegir-la-reserva-ternaria)
existen \(B\) arbitrariamente grandes que hacen la suma sobre todas
las filas menor que \(\epsilon/2\). En concreto, dados \(M>1\)
y \(A_r=2^{16}(Y+1)/3^W\), se excluyen los \(B\) de densidad cero
con algún centro de \(\lambda_\nu\le M\). Se usa
\(z<A_r\lambda_\nu\), de modo que el resto de la suma cuesta
a lo sumo \(2\sum_r A_r/M\). Esto permite fijar **una** reserva
antes de añadir paridades.

Con \(B=373\) se pueden aprovechar las cotas de
[F4-133 a F4-135](COSTE_RESERVA.md), que cuentan todos esos
centros impares y permiten todo \(f\). Se incluyeron también las
27 coincidencias incompatibles con la prueba más estrecha de
aquel cálculo. [La suma](control/comunTernario.py) de las
[6800 cotas redondeadas hacia arriba](evidencia/cotas.csv) es
\(2395315550989/10^{15}\). Se reconstruyó también por separado
desde [los centros](evidencia/centros.csv), las
[etiquetas](evidencia/precios28.csv) y los cortes. Concediendo a
todos los pasos siguientes en total \(4\cdot10^{-6}\), queda
medida al menos **0,997600684449011**. Depende de los censos
externos de F4-134. No se han vuelto a barrer sus intervalos.

### Iteración y orden

En cada extremo construido se aplica el lema de nuevo, aumentando
\(b_0\) con la generación. Se añaden todos los \(P\omega\sigma\)
del lema, con \(m\) en todos los enteros suficientemente grandes.
Hay sólo una cantidad numerable de extremos, aunque se guarden
distintas historias de un mismo prefijo. Se asigna una sucesión de
errores positivos de suma a lo sumo \(\epsilon/2\) a esos extremos,
por ejemplo distribuyendo la mitad del presupuesto de cada
generación a la siguiente y repartiendo el resto geométricamente
entre sus extremos. Se excluye la unión de sus excepciones.
Por inducción, en todas las filas y todos los tritos restantes se
tiene \(S\) en todos los extremos. Al tomar todos los prefijos,
la [persistencia del cierre](FIN_DE_RACHA.md) impide que se haya
cerrado en un punto intermedio, a cualquier precisión permitida.
Los destinos son unidades módulo 3 por proceder de impares.
Para la versión puntual de F4-265 se puede partir de cualquier
colección finita de fibras fuera del conjunto de medida \(\beta\)
nula que ya satisfaga \(S\), tomando un máximo finito de cortes
en cada aplicación del lema.

Cada prefijo se prolonga hasta un extremo construido. A partir de
él se puede seguir por infinitas preparaciones con ambos bits.
Se obtienen también las familias completas de \(\sigma\).
Para el recuento inferior desde ese prefijo, el camino hasta un
extremo y la preparación siguiente cuestan una longitud fija \(d\).
Poner \(m=n-d\), \(\sigma\) vacía. Resultan
\(\gg N_{n-d}\asymp N_n\) prolongaciones distintas de longitud \(n\).
Para la cota superior basta que el pase \(D\) nunca aparezca.
Si en algún momento \(3^W<2^J\), el visitante \(y=Z\) de
reloj cero ya lo da. La igualdad es imposible para \(J>0\).
Así se conserva altura positiva. Aplicar (3) con altura inicial
fija y sumar por alturas terminales. Para un peso \(i\) en \(n\)
pasos se divide por
\(\alpha^i p^{n-i}=2^{-\beta n}(\alpha/p)^{i-\alpha n}\).
La suma de la geométrica con un factor lineal da \(O(N_n)\).

### Dimensión

La cota superior cubre las ramas por cilindros con suma de
diámetros a la potencia \(\beta\) de orden \(O((1+n)^{-3/2})\).
Para la inferior tomar, tras la preparación fija desde un extremo,
la medida uniforme sobre las palabras buenas de longitud \(m\)
extendidas a ramas. Extraer un límite sobre todos los cilindros
por diagonalización con \(m\to\infty\). Las masas límite son
consistentes y dan una probabilidad en las ramas. En un cilindro
de longitud \(i\) y peso \(w\), escribir \(z=Lw-i\). Si \(z<0\)
la masa es cero. Si \(z\ge0\), por (3) para el resto de la palabra
hasta altura \(Ls-m\) acotada, la masa límite es a lo sumo
\[
                     C(1+z)\alpha^w p^{i-w}.                    \tag{8}
\]
En efecto se divide el conteo del resto por \(\gg N_m\) y
\((m+1)/(m-i+1)\to1\) con \(i\) fijo.

Para toda desviación fija positiva de la frecuencia \(\alpha\),
sumar (8) cuesta a lo sumo un factor lineal por una cola binomial
exponencialmente pequeña. Esta última cota se obtiene aplicando
Markov a \(\exp(t(w-\alpha i))\) con \(t\) pequeño de cada signo.
Por sumabilidad, \(w/i\to\alpha\) casi seguramente. Para cada
\(\delta>0\), en un subconjunto de masa positiva y desde un
índice común, (8) es a lo sumo \(2^{-i(\beta-\delta)}\).
Cubrir ese subconjunto por cilindros exige entonces una suma
positiva de diámetros elevados a \(\beta-\delta\). Como toda bola
es un cilindro, la dimensión es al menos \(\beta\).
Las ramas finalmente constantes son numerables y se pueden
omitir. El paso a bits del parámetro de cada fila es una isometría
salvo el factor de escala fijo.

### Lectura para los naturales y reproducción

Para cada prefijo fijo de longitud \(n\) después de 16, la densidad
relativa en la correspondiente progresión de (1) de los enteros
sin encuentro con un menor hasta fecha \(16+n\) es al menos
la medida de \(C\), en la **versión sin límite de tritos**.
Se aplica [el paso de precios a densidad con reloj ilimitado](ESPERA_LIBRE.md#1-palabras-y-paso-a-densidad)
al pase directo de esa fecha. Toda reunión anterior avanza a la
misma fecha. Se toma la densidad con \(n\) fijo. El método no
intercambia ese límite con \(n\to\infty\).

`bash control/comprobarComun.sh datos` coteja las cuentas.
`bash control/comprobarComun.sh formal` usa Lean 4.35.0-rc2 y
`leanchecker`. [CorteComun](lean/CorteComun.lean) formaliza el
transporte del precio y del peso en el retorno a una banda,
la desigualdad de peso al prolongar, el paso al cuadrado, las
identidades del término aditivo y el segundo momento afín.
[Diadica](lean/Diadica.lean) formaliza \(S_2\Rightarrow S\).
[Axiomas](evidencia/comun/axiomas.txt). Las estimaciones uniformes,
la selección de palabras, el lema de extensión completo, la
iteración, las medidas y las dimensiones tienen prueba escrita.
