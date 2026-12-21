# Leonas y Ratón · El empate entre dos recorridos

[Fase 4](ESTADO.md) · [Representantes](REPRESENTANTES.md) ·
[Socios con reloj libre](ESPERA_LIBRE.md)

Usamos el atajo \(T\) y el número \(w_j\) de entradas impares antes
de la fecha \(j\), siguiendo también tras el 1, como en
[Representantes](REPRESENTANTES.md). La primera parte vale para
dos lecturas que conservan los prefijos. La segunda aprovecha la
aritmética de \(T\). Se aplica al final a fórmulas afines.

## F4-119 y F4-120. Una inyección para los empates

A cada palabra binaria \(x\) de longitud \(n\) se le asocia otra
\(y=f(x)\). Suponemos que dos palabras tienen en común sus primeros
\(i\) bits si y sólo si lo mismo ocurre con sus imágenes, para todo
\(i\le n\). Por tanto cada bit de salida es el de entrada o su
complemento según el prefijo previo. Escribimos \(X_i,Y_i\) para
los pesos acumulados. Dado un entero \(g>0\) consideramos
\[
 g_i=g+X_i-Y_i.
\]
Se exige \(X_i\ge b_i\) con cualquier suelo fijado de antemano, y
\(X_n=w\) exacto. El número de palabras así que tienen algún
\(g_i=0\) es a lo sumo el número de palabras con el mismo suelo y
**peso final al menos \(w+g\)**.

Sea \(v\) el primer empate, \(H=\max_{0\le i\le v}g_i\) y \(u\)
el primer lugar donde se alcanza \(H\). Sustituir los bits de
\([u,v)\) por los de \(y\). En el tramo la ganancia de peso a
fecha \(i\) es \(H-g_i\ge0\), y después es \(H\ge g\). Se
recupera \(H\) restando \(w\) del nuevo peso. Con los bits sin
tocar se reconoce la primera llegada a \(H\). Desde ahí se invierte
un bit cada vez según el prefijo ya reconstruido hasta la primera
llegada a cero. El resto quedó intacto. Esto prueba la inyectividad.

Si \(x,y\) proceden de dos progresiones \(a+pt,b+qt\), con \(p,q\)
impares positivos, la lectura binaria de cada una hasta \(i\) equivale
a conocer \(t\bmod 2^i\). En efecto, al sumar \(2^i\) al parámetro
la imagen de la fecha \(i\) cambia en un número impar y se mantienen
los bits anteriores. De ahí la condición de prefijos con el **mismo**
parámetro en las dos progresiones.

[PrefijosPar](lean/PrefijosPar.lean), [SustituirPar](lean/SustituirPar.lean)
y [EmpatesPar](lean/EmpatesPar.lean) formalizan la inyección sobre
las alturas acumuladas. [IndicesPar](lean/IndicesPar.lean) y
[CambioPar](lean/CambioPar.lean) acreditan el paso a progresiones.
En el [cotejo directo](control/injertoPar.py) se reconstruye la
entrada y se descartan colisiones de imágenes para cada peso.
Son 3885 entradas admitidas y 66 empates sumando las cinco parejas
y las longitudes 1, 2, 4, 9 y 14. [Tabla](evidencia/119.csv).

## F4-121 y F4-122. Preparar una ventaja común

Para dos sitios \(X,Z\) y una ventaja entera \(g\), fijar
\(b_+=\max(b,0)\) y guardar
\[
 d=3^{g_+}(Z+1)-3^{(-g)_+}(X+1).
\]
Con el bit \(i=X\bmod2\) se sabe \(j=Z\bmod2=(i+d)\bmod2\).
La actualización es
\[
 g'=g+i-j,\quad
 2d'=3^{i+(-g')_+-(-g)_+}d+
       3^{g'_+}(1-j)-3^{(-g')_+}(1-i).
\]
Se obtiene de \(2(TX+1)=3^i(X+1)+1-i\) y de la misma identidad
para \(Z\). Un estado es admisible para la preparación si
\[
 g\le0\quad\Longrightarrow\quad d>0\ \text{o}\ d\le-2^{-g}.    \tag{1}
\]
Al leer un 1, \(g\) nunca disminuye. Si \(d\) es par se hace
\(d'=3d/2\). Si \(d\) es impar, \(g'=g+1\) y
\(d'=(d+1)/2\) para \(g<0\), o \(d'=(3d+3^{g+1})/2\) en el
otro caso. Estas fórmulas conservan (1). Si la ventaja se acota en
una sucesión de unos, acaba siendo constante. El entero \(d\) debe
ser entonces divisible por potencias arbitrariamente altas de dos,
luego vale cero. En este estado necesariamente \(g>0\). Un solo 0
mantiene \(g\) y lleva \(d\) a \((3^g-1)/2>0\). Bajo los unos
siguientes ambos son positivos y la ventaja acaba superando
cualquier cota.

Sea una colección de estados que cumplen (1), con sólo finitos
estados de ventaja inicial \(\le G\) para cada \(G\). Dados \(G\) y
\(m\) se pueden elegir \(J,L\ge m\) comunes de modo que
\[
      1^J\,0\,1^L\quad\text{deje ventaja al menos}\quad
               \max(G,g_{\rm inicial}-1)
\]
en todos. Para los de ventaja inicial \(\le G\), esperar hasta que
cada uno haya superado \(G\) o se haya quedado en \(d=0\). El 0
cuesta a lo sumo una unidad y libera los detenidos. El segundo tramo
basta por finitud. Los restantes soportan ya esa pérdida.

Para los [representantes](REPRESENTANTES.md) tomar todos los
\(1\le z<a\), \(\nu\ge0\) y \(k\) entero con
\(3\nu\le5k+80\), y comenzar en
\[
 X=T^{16}a,\qquad Z=T^\nu z,\qquad g=W+k-w_\nu(z).
\]
Para \(g=-h\le0\) los estados que fallan (1) exigirían \(Z\in I_h(X)\).
Los representantes los excluyen. La llegada de los \(z\) a 1 da una
constante común \(B_0\) con \(2w_\nu(z)\le\nu+B_0\) para todo
\(\nu\), pues después se alternan 1 y 2. Así, si \(g\le G\),
\[
 \nu\le 10G+5B_0+160,\qquad -16\le k\le G+\nu .
\]
En particular, el número de **ternas**, incluso antes de agrupar por
estado, crece a lo sumo cuadráticamente en \(1+G\) para \(G\ge0\).

[VentajaPar](lean/VentajaPar.lean), [RachaPar](lean/RachaPar.lean),
[PrepararPar](lean/PrepararPar.lean) y [FisicaPar](lean/FisicaPar.lean)
certifican la dinámica y la preparación. [AlturasPar](lean/AlturasPar.lean)
usa el resultado previo `Raices.intervalo128` para \(0<z<75497472\).
[RelojesPar](lean/RelojesPar.lean) prueba la finitud y la elección
común bajo `separa`, y sin esa premisa en 65535. En siete
representantes, para la [muestra](control/preparacionPar.py) de
27621 ternas hasta \(\nu=80\) y con el menor \(k\) de la condición
de pendiente siguiente, bastaron \(J\le53,L\le19\) para alcanzar 12.
Los plazos de la [tabla](evidencia/121.csv) sólo se refieren a la muestra.

## F4-123 y F4-124. Qué puede cubrir una lista de fórmulas

Ésta es una aplicación escrita. Fijar un padre \(x=r+Mt\) con
\(M=589824\). Dividir el parámetro, si se desea, en una cantidad
finita de ramas \(t=t_i+m_i u\), con \(m_i>0\) **impar** y
\(0\le t_i<m_i\). Cada prueba de la lista especifica una rama, un
visitante \(y=z_i+b_i u\) con coeficientes enteros,
\(0<z_i<r+Mt_i\), \(0<b_i\le M m_i\), y dos fechas fijas para
reunirse, la del origen a lo sumo \(16+n\). La lista, sus
subdivisiones y las fechas del visitante pueden cambiar con \(n\).

Sea \(\beta=4961/7863\), \(\alpha=\log_3 2\) y \(s=\beta\) o
\(s=\alpha\). En cada padre la cantidad de casillas módulo \(2^n\)
que conservan \(w_i(x)>s i\) para \(16\le i\le16+n\), pasan
[el signo de F4-57](CEROS.md) y contienen infinitos parámetros sin
reunión por la lista es de orden
\[
 \Theta_r\big(R_s^n/(n+1)^{3/2}\big),\qquad
 R_s=s^{-s}(1-s)^{-(1-s)} .
\]
Las constantes son independientes de la lista. De hecho, en cada
una de las casillas construidas, en una subprogresión explícita de
parámetros, la lista sólo puede acertar un número finito de veces.
El tamaño de este último conjunto sí puede depender de la lista.

Tomar \(t=t_0+Dv\), donde \(t_0\) procede de F4-118 y \(D\) es un
múltiplo común impar de los \(m_i\). Sólo importan las ramas que
contienen \(t_0\) módulo \(m_i\). Como \(t_i\) es el menor
representante, \(t_0\ge t_i\) para cada una de ellas. Ahora
\(x=a+MDv,\ y=z+bv,\ 1\le z<a,\ 1\le b\le MD\).

Si una igualdad a fechas fijas se cumple infinitas veces en una
casilla, se puede tomar un subconjunto infinito con ambas palabras
fijas. Prolongando juntos si la reunión era anterior al paso 16,
escribir las fechas como \(16+j,l\) con \(0\le j\le n\).
Igualar las pendientes en \(v\) da
\[
 k=w_l(y)-w_{16+j}(x),\qquad
 \nu=l-j,\qquad b=2^\nu3^{2-k}D,\qquad 2^\nu\le2^{16}3^k.
\]
La integridad fuerza \(\nu\ge0\) y \(b/2^\nu\) impar. Para \(k\ge0\)
se deduce \(3\nu\le48+5k\) por \(27\le32\). Si \(k<0\), se tiene
\(\nu\le16+k\), \(k\ge-16\), luego \(3\nu\le80+5k\).
Al alinear las fechas \(16,\nu\) las pendientes son
\(3^{W+2}D,3^{w_\nu(z)+2-k}D\). Así \(v\) se cancela en \(d\)
y se obtiene exactamente la terna de F4-122. Al reunirse se requiere
\(g_j=0\) y \(d_j=0\), estado que persiste al prolongar.

Elegir un entero grande \(G\) y el prefijo común \(1^J0\,1^L\).
Ninguna de esas igualdades puede haberse producido hasta su final.
En los \(m=n-J-1-L\) bits restantes exigir pesos parciales
estrictamente mayores que \(s i\) para todo \(1\le i\le m\) y peso
final \(w=\lfloor sm\rfloor+1\). Hay al menos
\(\binom mw/m\gg R_s^m/(m+1)^{3/2}\) palabras. En efecto, rotar
después del último mínimo de los pesos centrados en \(s\) da una
rotación válida, y se aplica Stirling. El prefijo mantiene un margen
de peso superior a una unidad desde el primer 1 si \(J\) es grande.
Una posible petición inicial de signo con \(W=11\) se resuelve con
ese 1 si el resto es 1. Si es 2, los unos conservan el resto 2, el
0 lo cambia a 1 y el siguiente 1 resuelve la petición. Usamos
\(\beta<\alpha\), comprobable por \(3^{4961}<2^{7863}\).

Por la inyección y [las cotas (4) y (5)](ESPERA_LIBRE.md#2-un-conjunto-de-palabras-finales-y-dos-controles)
con \(p=s\), cada terna que queda con ventaja \(g'\) cuesta a lo sumo
\[
 C_s(1+g')\left((1-s)/s\right)^{g'} R_s^m/(m+1)^{3/2}.
\]
Se puede sumar sobre **todas** las ternas de F4-122. Para \(G\)
grande el factor es decreciente y \(g'\ge\max(G,g-1)\). Por
crecimiento cuadrático de los recuentos hasta \(g\), la suma de
esos factores tiende a cero al aumentar \(G\). Fijarlo de modo
que quede al menos la mitad de la cota inferior inicial. Después
se fijan \(J,L\). Cada palabra determina una casilla distinta de
\(t\) porque \(D\) es impar. En la subprogresión de cada una, ninguna
de las finitísimas fórmulas puede acertar infinitas veces.

La cota superior se sigue de (4) con altura inicial \(W-16s\)
y sumando los pesos finales por la misma geométrica. La parte de
conteo usa sólo el argumento elemental de esas cotas. Para socios
elegidos libremente entero por entero se necesita otro argumento,
desarrollado en [Espera libre](ESPERA_LIBRE.md).

**Controles.** Desde esta carpeta, `bash control/comprobarReserva.sh ventajas`.
El [archivo de axiomas](evidencia/reservaAxiomas.txt) detalla los
resultados formales. La aplicación asintótica es una prueba escrita.
