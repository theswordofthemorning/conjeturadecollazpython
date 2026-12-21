# Cuántas veces se repite un destino con el mismo peso

F4-183 a F4-185. Para el mapa atajo \(T(x)=x/2\) en pares y
\((3x+1)/2\) en impares, sean \(x_i=T^ix,\ b_i=x_i\bmod 2\),
\(w_m=\sum_{i<m} b_i\). Admitimos también \(T(0)=0\) en las sumas.
El mapa continúa después de 1. El tiempo \(m\) siempre cuenta
pasos de \(T\).

En cada intervalo de \(2^m\) enteros consecutivos no negativos hay
una vez cada palabra de \(m\) bits \(b_0,\ldots,b_{m-1}\).
También si se toma una progresión de paso impar de esa longitud.
En efecto, al sumar \(2^i\) al inicio se conservan los primeros
\(i\) bits y se suma \(3^{w_i}\) al estado \(i\), cambiando su
paridad. Inducir desde \(i=0\) y reducir los inicios módulo \(2^m\).

Como antecedentes, el [desarrollo de Banthia](https://github.com/anotb/collatz-density-local/tree/13d5a77337e26bec24e11c0b70c441deddf3a15c/Level)
usa la separación de numeradores para el segundo momento de prefijos
y el último mínimo de una suma de paridades para transferir un recuento.
Véanse los tramos `HeadCollision` y `Low` de la
[lectura local](../zorro20261213/cruce20261218/LECTURA.md).
Aquí se especifica la fibra por tiempo, peso y destino entero, y se
emplean estos cálculos para [contar primeras visitas](VISITAS_CRITICAS.md).

El [segundo momento de Mike Winkler](https://doi.org/10.5281/zenodo.25106747)
para primeras visitas a destinos impares en una banda es otro
antecedente. [La comparación](RACHAS_Y_RELOJ.md) detalla el régimen
de alturas, los relojes y las normalizaciones de los dos recuentos.

## F4-183. Dos sumas sobre la fuente

Poner \(g_m=3^{w_m}\) y \(C_m=2^m x_m-g_m x\). La corrección \(C_m\)
es un entero no negativo. Depende solo de la palabra. Si se fija la
primera letra \(b\), al quitarla se tiene
\[
 g_{m+1}(x)=3^b g_m(Tx),\qquad
 C_{m+1}(x)=2C_m(Tx)+b\,g_m(Tx).
\]
Sumar las dos ramas y usar \(g_0=1,C_0=0\). En toda progresión
anterior,
\[
 \sum_x g_m(x)=4^m,\qquad 4\sum_x C_m(x)=m4^m.
\]
En particular, la media de la corrección ya dividida por \(2^m\)
es \(m/4\). [CorreccionMedia.medias](lean/CorreccionMedia.lean)
prueba las dos fórmulas.

## F4-184. El segundo momento

En **cualquier subconjunto** de un intervalo \(I\) de \(2^m\)
enteros consecutivos sea \(k(w,y)\) el número de inicios de peso \(w\)
y destino \(y\). Cada dos miembros diferentes de una misma fibra
tienen correcciones separadas al menos \(3^w\), pues
\(C_m=2^m y-3^w x\). En consecuencia
\[
 3^w k(k-1)\le2\sum_{\text{fibra}} C_m,\qquad
 \sum_{w,y}3^w k(w,y)^2\le(1+m/2)4^m.                         \tag{1}
\]
Para obtener la segunda, sumar la primera junto con \(3^w k\) y
ampliar a \(I\) la suma de costes no negativos. Sean \(S_w\) conjuntos
finitos de destinos. Por Cauchy y (1),
\[
 \left(\frac{\#\{x\in I:x_m\in S_{w_m(x)}\}}{2^m}\right)^2
 \le (1+m/2)\sum_{w=0}^m\frac{|S_w|}{3^w}.                   \tag{2}
\]
[FibrasPeso.momento y retroceso](lean/FibrasPeso.lean) prueban (1)
y (2) con enteros, multiplicando por \(2\cdot3^m\) en (2) tras
quitar el denominador \(4^m\). En el enunciado formal se permite
además un conjunto de pares que contenga todas las marcas del
subconjunto. Si incluye pesos \(>m\) se usa el exponente natural
truncado \(m-w\). En (2) se toman solo pesos posibles.

Para un intervalo alineado \(x=2^m a+z\), \(0\le z<2^m\), la imagen
a peso fijo queda entre \(3^w a\) y \(3^w(a+1)-1\) por
[ImparesSocio.compacto](lean/ImparesSocio.lean) y el traslado.
Un intervalo cualquiera se cubre con dos alineados. Por ello, una
excepción escasa en intervalos de longitud comparable a \(3^w\)
puede transportarse al origen sin declarar independientes los bloques
consecutivos. (2) toma raíz cuadrada. El corte siguiente evita esa
pérdida cuando se puede elegir el reloj.

## F4-185. Un corte con control punto a punto

Poner \(\lambda=\log_2 3,\ u_i=i-\lambda w_i\). Sea \(j\) un instante
de máximo de \(u\) entre 0 y \(j\), admitiendo empate. Así \(u_j\ge0\).
En \(x_j=2^{-u_j}x+B_j\) cada paso impar en \(i<j\) aporta
\[
 \tfrac12\, 2^{u_{i+1}-u_j}\le\tfrac12
\]
a \(B_j\). Basta por tanto \(0\le B_j\le j/2\).
Para **cada pareja** \((j,w_j)\) fija y todo \(I=[A,A+2^m)\),
\[
 \begin{split}
 x_j &\in [2^{-u_j}A,\,2^{-u_j}A+2^{m-u_j}+j/2],\\
 \#\{x\in I:x_j=y\text{ con esa pareja y máximo}\}
 &\le 1+(j/2)2^{u_j}.
 \end{split}                                                   \tag{3}
\]
La segunda línea se obtiene despejando \(x\) para un mismo \(y\).
Estas cotas no exigen que el origen esté cerca de cero.

En particular, si \(u_j\le m\), \(L=\lfloor m-u_j\rfloor\) y en cada
intervalo de \(2^L\) enteros una propiedad falla para a lo sumo una
fracción \(q\), la fracción en \(I\) de orígenes con **esa pareja**
y ese máximo donde falla al retomar en \(x_j\) es
\(O((j+2)^2 q)\). Cubrir la primera línea de (3) con
\(O(j+2)\) intervalos de \(2^L\) enteros y multiplicar por la segunda.
La misma propiedad puede depender de la pareja y de \(m\). Para
\(j\le Dm\), sumar también sobre todas las parejas cuesta solo
\(O_D((1+m)^4)\) en total. No se toma una probabilidad condicional
dentro de una pareja escasa.

[Aplicación a primeras visitas](VISITAS_CRITICAS.md) ·
[Familias que impiden una cota solo por cociente](FRANJA_CRITICA.md).

[MaximoPerdida](lean/MaximoPerdida.lean) prueba la equivalencia del
máximo con las cotas de todos los sufijos, la corrección, el soporte
y la multiplicidad de (3). [AnchoCorte](lean/AnchoCorte.lean) y
[FallosCortes](lean/FallosCortes.lean) llevan esas desigualdades
al recuento. [Medir fibras](control/medirFibras.py) coteja por
avance los tres argumentos en intervalos desde 0, 1 y 915127 con
\(0\le m\le16\). Se incluyen el peso cero, la ventana vacía y el
ciclo de 1. [Resultados](evidencia/medirFibras.csv) ·
[Control de reproducción](control/comprobarCritica.sh).
