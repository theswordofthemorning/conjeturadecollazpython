# Ratón · Reuniones sin la palabra 100

F4-109 a F4-111 · [Estado](ESTADO.md) · [Una prueba con el vecino](VECINO.md)

Usamos \(T(x)=x/2\) en el par y \((3x+1)/2\) en el impar, siguiendo
después de 1. Una palabra de longitud \(d\) da las paridades de las
entradas en los pasos \(0,\ldots,d-1\). Su peso \(w\) es la cantidad de
unos. Cada palabra corresponde a una clase completa módulo \(2^d\).
En cada bifurcación el coeficiente que multiplica al nuevo parámetro
es impar, así que se realiza una vez cada paridad.

## La pregunta

El inicio `100` da la reunión de \(8t+5\) y \(8t+4\) en tres pasos
con un impar cada uno. Buscamos palabras sin `100` en **ninguna**
posición que admitan una reunión con un entero positivo menor, al
mismo paso y con el mismo peso. Llamamos alta a una palabra cuando
\(3^{w_j}>2^j\) en cada prefijo no vacío, incluido el último.
En una palabra alta cada destino intermedio es mayor que el origen.

| Paso | Sin 100 | Con socio así | Altas sin 100 | Altas con socio así |
|---:|---:|---:|---:|---:|
| 31 | 5.702.886 | 0 | 999.710 | 0 |
| 32 | 9.227.464 | 1 | 1.613.354 | 0 |
| 33 | 14.930.351 | 7 | 2.613.064 | 0 |
| 34 | 24.157.816 | 27 | 4.226.418 | 1 |

F4-109. Dos cálculos independientes coinciden en [las 34 filas](evidencia/109.csv).
Los plazos mínimos son 32 y 34 en las dos columnas respectivas.
Una palabra con varios socios se cuenta una vez.

F4-110. Estos son los casos de primera aparición. Se suma \(2^d t\)
a cada origen y socio y \(3^w t\) al destino, para todo \(t\ge0\).

| Paso | Peso | Origen de base | Socios de base comprobados | Destino de base |
|---:|---:|---:|---|---:|
| 32 | 20 | 3680763897 | 3680763896 | 2988155504 |
| 34 | 22 | 16906889895 | 16906889894, 16906889893, 16906889892 | 30882430712 |

La primera palabra es `10110110110110110101010110110101`. Ya en dos
pasos su pendiente es \(3/4\). La segunda, `1110110110110110110101010110110101`,
es alta. Sus tres socios se reúnen en el paso 5 en
\(4755062783+3^2 2^{29}t\), con dos impares. El encuentro con el origen
es en 34. [Lean](lean/SinCien.lean) prueba las familias, pesos, destinos,
ausencia de `100` y, para la segunda, altura en todos los prefijos.
El recuento, la primera aparición y el encuentro intermedio en 5 se
controlan externamente.

## Cómo se contaron

Una palabra \(\omega\) tiene expresión
\(2^d T^d(x)=3^w x+c_\omega\). Al añadir un impar en la posición \(i\)
se sustituye \(c\) por \(3c+2^i\), empezando en cero. El par deja \(c\)
intacto. Para otra palabra de igual longitud y peso se requiere
\[
 c_{\rm otra}>c_\omega,\qquad c_{\rm otra}\equiv c_\omega\pmod{3^w}.
\]
Estas condiciones también bastan. Se toma el destino positivo del
origen y se invierte la otra palabra. La congruencia permite cada
división exacta por tres. Un inverso par duplica y el inverso impar
\((2y-1)/3\), cuando es entero con \(y>0\), es impar positivo.
El socio queda a distancia \((c_{\rm otra}-c_\omega)/3^w\).

* [Lectura directa en C++](control/sinCien.cpp). Se recorren todas las
  palabras de partida admitidas. Para decidir la existencia del socio,
  si el último impar suyo ocupa la posición \(i\), debe cumplirse
  \(2^i\equiv c\pmod 3\) y se sigue con \((c-2^i)/3\) en \(i\)
  posiciones y un impar menos. Para \(w\) impares con último índice
  a lo sumo \(i\), el máximo de la constante es
  \(2^{i+1-w}(3^w-2^w)\). Se ponen todos los unos al final.
  Si es menor que \(c+3^w\), tampoco sirven índices más bajos.
  Los valores absolutos iniciales no superan \(3^{34}\), y las
  restas, productos y comparaciones caben en enteros con signo de 64 bits.
* [Lectura inversa en Python](control/sinCien.py). Se procesa un impar
  por lado en cada turno. En el origen se invierten \(g-1\) pares y
  un impar, con \(g=1,2\). Es precisamente la ausencia de `100`. El
  visitante usa \(h\ge1\). Tras el último turno se añaden libremente
  pares por la izquierda, también en la palabra sin impares.

En la segunda lectura sean \(u,v\) las posiciones consumidas a derecha
en el origen y el visitante. Llamemos \(X,Y\) a sus valores inversos
formales desde un destino común. Con \(a=v-u\), \(a^+=\max(a,0)\),
\(a^-=\max(-a,0)\), se guarda
\[
 b=2^{a^-}Y-2^{a^+}X.
\]
Al comienzo \(a=b=0\). Al pasar a \(j=a+h-g\), el nuevo \(b\) es
\[
 \frac{2^{h+j^- -a^-}b+2^{j^+}-2^{j^-}}3 .
\]
Se exige un entero en cada transición. Se obtiene sustituyendo
\(X'=(2^g X-1)/3\), \(Y'=(2^h Y-1)/3\).
Los pares de una solución real siempre dan enteros. Al completar a
una longitud común \(d\ge k=\max(u,v)\) sólo con pares iniciales,
la diferencia de orígenes es \(2^{d-k}b\). Así \(b<0\) entero da la
congruencia y el orden suficientes, y se suma una palabra en cada
longitud admisible.

Para un límite \(K\), sea \(R=K-k\). Si se añaden todavía \(r\le R\)
impares en ambos lados, la diferencia final multiplicada por \(3^r\)
es \(2^{d-k}b+c_X-c_Y\), con las constantes de los prefijos añadidos.
Como \(c_X\ge0\) y \(c_Y\le2^{d-v-r}(3^r-2^r)\), hace falta
\[
 (b+2^{a^-})2^R < 2^{a^-}3^R .
\]
Se podan sólo pares que fallan esta necesidad. Se conserva por cada
palabra del origen el **conjunto** de pares \((a,b)\) aún viables.

Para la altura se compara cada pendiente de sufijo con la del sufijo
actual. El máximo de esos cocientes, incluido el sufijo vacío, parte
en 1 y cambia a \(\max(1,H2^g/3)\). Basta considerar cortes antes
de cada impar y el final, pues en una racha de pares la pendiente de
prefijo es mínima en el extremo derecho. Al terminar se requiere
\(u=d\) y \(H=1\). No cabe igualdad de potencias de dos y tres en un
prefijo no vacío. Las palabras sin encuentro se incluyen en las
columnas de totales mediante otra recurrencia por último par y peso.

## F4-111 · Qué se gana dentro de un padre

La clase de 34 pasos aparece en cinco de los
[6800 padres](../zorro20261213/padres_tres_20261215.txt).
Aquí el parámetro vuelve a ser el de \(x=r+589824t\).

| \(r\) | \(t\bmod 2^{18}\) |
|---:|---:|
| 43687 | 232554 |
| 174759 | 28664 |
| 371367 | 116045 |
| 436903 | 145172 |
| 567975 | 203426 |

Se obtiene la columna resolviendo \(9t\equiv(16906889895-r)/2^{16}\)
módulo \(2^{18}\). En 16 el estado de peso, resto y petición es
\((11,1,0)\). La palabra supera la [criba de F4-57](CEROS.md) y
en 34 deja el estado \((22,2,0)\). Por tanto la cantidad rescatada
de F4-57 es exactamente el número de finales admitidos desde allí
hasta el paso 389. Son unas **4,009339 partes por millón del resto**
en cada uno de los cinco padres. Al cruzar con [F4-76](CIFRAS.md)
se multiplican tanto el resto anterior como el rescate por
\(3^{12}-U_r\). La proporción condicionada queda igual.

[Control de las dos direcciones](control/cuatroEntradas.py) ·
[Enteros exactos](evidencia/111.csv) ·
[Reproducción](control/comprobarVecino.sh) con el argumento `palabras`.
