# Vicuñas y Ratón · Dos salidas en el bit 373

[Ambas paridades](AMBAS.md) · [Relojes libres en estas casillas](LIBRE_197.md) ·
[Alcance de los 373 bits](PENDIENTE.md)

En los positivos usamos el atajo \(T\) con \(x/2\) en el par y
\((3x+1)/2\) en el impar. El mapa \(F\) cambia el signo del 1.
Se sigue después de 1. El peso \(w_j\) cuenta los impares entre
las entradas 0 y \(j-1\). En
[los 6800 padres](../zorro20261213/padres_tres_20261215.txt),
\[
 x=r+589824t,\quad t\ge0,\qquad V=T^{388}x,\quad G=3^{246}/2^{388}.
\]
Se estudian **exactamente** las casillas de \(t\bmod2^{372}\)
en que
\[
                w_{388}(x)=246,\qquad 3^{197}\mid V+2.           \tag{1}
\]
El bit 373 del parámetro separa las dos paridades de \(V\) al
fijar cada casilla. Todo (1) ya está decidido sin ese bit.

Escribir
\[
 L_i(x)=\min\{l\ge0:\exists\,0<y<x,\ T^ly=T^i x\},\quad
 H(x)=\min\{i:L_i(x)<\infty\}.
\]
Los mínimos vacíos son infinitos. Interesa la diferencia entre los
dos relojes. Si hay visitante en \(i\), se puede continuar hasta
\(j\ge i\) y \(L_j\le L_i+j-i\).

**Resultados.** En las 27 941 115 casillas de (1), con la
multiplicidad de los padres, no se cae hasta 389 inclusive. En la
fecha 389 se reúne un visitante menor que \(x/10000\) en 298 pasos.
En 26 833 530 de esas casillas, la primera cita sujeta a \(l\le i\)
es exactamente en 389. En [la cuenta sin restricciones](LIBRE_197.md)
se elige una casilla por padre y en cada mitad se prueba una
densidad de **primera** cita en 389 al menos 0,704308.
Son cuentas dentro de (1). No se suman al porcentaje de cobertura
de todo el padre, cuyas pruebas admiten solapamiento con éstas.

## F4-175. Todos los finales con 197 impares que pueden intervenir

Si una ruta de \(F\) va de \(m>0\) a 2, con \(i\le197\) impares
en \(d\) pasos, entonces
\[
      2=\frac{3^i}{2^d}m\prod_{u}(1-1/(3u)),\qquad
      2\le\frac{3^i}{2^d}m<5.                                  \tag{2}
\]
Los \(u\) son sus entradas impares. Son distintos, de valor al
menos 3, porque desde 2 se sigue a 1 fijo. Por ello el producto
es al menos
\[
                    P=\prod_{s=1}^{197}\frac{6s+2}{6s+3}>2/5.
\]
Si \(i=197\) y hay a lo sumo 142 pares,
\(m\le\lfloor2\cdot2^{339}/(3^{197}P)\rfloor=553802658\).

Para una palabra del atajo de \(d\) pasos e \(i\) impares, la
legalidad al invertir depende del destino módulo \(3^i\). Vale
con ambos signos. Por tanto al deshacer desde \(V\) hasta el
impar número 197 inclusive, se puede seguir la misma palabra
desde \(-2\). Así se alcanza \(-m\), donde \(m\) es impar positivo,
\(F^d m=2\) y su peso es 197. Recíprocamente cada ruta de este tipo
da una palabra terminal con la congruencia de (1). Son los
argumentos de [F4-163 y F4-164](FINAL_DOS.md).

Los [243 valores impares](evidencia/marcas197.csv) con 197 impares
y \(e\le142\) pares se distribuyen así.

| \(e\) | Hasta 136 | 137 | 138 | 139 | 140 | 141 | 142 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Cantidad | 0 | 2 | 3 | 5 | 20 | 52 | 161 |

Se hizo un [avance por rachas](control/marcas197.cpp) y otro
[por bloques de 12](control/bloques197.cpp), recorriendo por
separado los impares hasta la cota. En el primero se puede parar
en los ciclos de 5 y de 17. El de 17 pasa por
\(25,37,55,82,41,61,91,136,68,34\) y regresa a 17. El segundo sólo
necesita detectar el bloque en que se llegó a 2 o se rebasó
alguno de los dos presupuestos. Se comprueban los tamaños antes
de las operaciones con enteros de 128 bits. Los dos testigos
mínimos \(7296799,7546631\) se verifican también por el núcleo
de Lean en [Padres197](lean/Padres197.lean). La exclusión de
longitudes menores usa los recuentos externos.

## F4-176. El número de casillas y la altura de cada miembro

Poner \(e=137+q,\ d=334+q,\ n=388-d=54-q\). Antes de la
palabra que viene de \(-m\) hay \(n\) entradas con 49 impares
y \(5-q\) pares. Sea \(W=w_{16}(r)\). Para un \(q\) y un \(m\)
fijos, cualquier elección de \(W-11-q\) ceros entre las \(38-q\)
posiciones intermedias sirve. Cada palabra completa se realiza
en una única casilla binaria del padre, por la biyección de
paridades y la pendiente impar 9 después de retirar los 16 bits.
El último tramo se recupera de la palabra cortando en el impar
inverso 197, así que no hay duplicaciones.

| \(W\) | Padres | Casillas de (1) en cada padre |
|---|---:|---:|
| 11 | 2625 | 2 |
| 12 | 2465 | 79 |
| 13 | 1250 | 1522 |
| 14 | 385 | 19070 |
| 15 | 70 | 174842 |
| 16 | 5 | 1251548 |

Se suma \(\sum_q M_q\binom{38-q}{W-11-q}\) con \(M_q\) de
la tabla anterior y combinaciones imposibles iguales a cero.
Las primeras 16 ganancias de cada padre son mayores que uno,
por [comprobación directa](control/repaso197.py). Hasta la fecha
\(n\) las siguientes son al menos \(3^W/2^{16+W-11}>1\).
Desde entonces, cualquier sufijo hacia \(V\) tiene ganancia
\(\le5/2\) por (2), ya que el valor auxiliar aún es al menos 2.
Por ello toda ganancia acumulada hasta 388 sigue por encima de uno.

Con \(Y=T^n x\) se tiene
\[
 V+2=3^{197}(Y+m)/2^d,\qquad
  3^{197}\le V+2 < G(x+32)+5.                                  \tag{3}
\]
En efecto el término normalizado anterior a la marca es menor
que \(2^{5-q}\). Usamos esa cota en [Espera libre](ESPERA_LIBRE.md).
La fórmula se obtiene sumando los recorridos de \(Y\) y \(m\).
Se sigue que
\[
 x>10^{90},\qquad (37/10)x<V,\qquad V+2<(15/4)x .
\]
Estas desigualdades valen desde el primer miembro de cada casilla.
También \(TV\ge V/2>x\). En [Corte197](lean/Corte197.lean) se
derivan las comparaciones necesarias a partir del tramo de peso
49, la ruta, la divisibilidad y (2).

Sin utilizar el censo, [Padres197](lean/Padres197.lean) prueba que
para **cualquier** \(r>0\) con \(11\le w_{16}(r)\) existe
\(0\le t_0<2^{372}\) tal que todos los \(t=t_0+2^{372}v,\ v\ge0\),
satisfacen las conclusiones `propiedad` de ese módulo. Primero
añade \(49-W\) unos y \(W-11\) ceros. Después impone el final
desde \(-7296799\). En general cualquier prefijo de longitud 54
y peso 49 se puede prolongar así con cada una de las dos rutas
de 334. Esta elección formal puede diferir de la casilla escogida
para [medir el primer encuentro libre](LIBRE_197.md).

## F4-177. El visitante en 389

Por [F4-171](AMBAS.md), con \(h=99\), en las dos paridades se
tiene \(T^{298}y=TV\) para un
\(0<y<3(8/9)^{99}(15/4)x<x/10000\). Además
\[
                 L_{389}=\begin{cases}
                    2 & V\ \text{par},\\
                   64 & V\ \text{impar}.
                 \end{cases}                                    \tag{4}
\]
En el caso par sirven dos impares con \(y+1=2(V+2)/9\).
Un solo paso desde un menor no llega a \(V/2\).
En el caso impar se aplica (1) de [Ambas](AMBAS.md) con
\(h=21\), pues \(3^{41}\mid V+2\) y \(3(8/9)^{21}15/4<1\).
[Corte197](lean/Corte197.lean) incluye los plazos 298 y 64, la
cota \(1/10000\) y el mínimo par.

Para la minimalidad en la rama impar se usará \(L_{388}\ge375\)
de F4-178, que se prueba por separado. El último paso de un
visitante de \(TV\) viene de \(V\) o de \(3V+1\). La primera
posibilidad queda fuera. La segunda exige, si se usaron a lo sumo
63 pasos, una llegada a \(3V+1\) en \(l\le62\) pasos. Como
\(3V+1\equiv-5\bmod3^{198}\), la palabra inversa correspondiente
también se puede seguir desde \(-5\).

En cualquier trayectoria auxiliar que llegue a 5 en \(l\le62\)
pasos, hasta la **primera** llegada la ganancia es como máximo
1. En efecto para entrada \(z\ge13\) el producto de (2) hasta
esa primera llegada vale al menos \(P>2/5\), con lo que la
ganancia es \(\le5/(Pz)<1\). Para \(1\le z\le12\) llegan a 5
los valores \(5,7,9,10\), con ganancias respectivas
\(1,3/4,81/128,1/2\). El resto son vueltas completas a 5 de
ganancia \(9/8\). Esto vale también al tomar sufijos. Por tanto
cada ganancia es a lo sumo \((9/8)^{20}<111/10\). El sumando
afín es a lo sumo \(l(9/8)^{20}/3\), al sumar un tercio de las
ganancias de sufijo iniciadas en impar. Así no se alcanza
\(3V+1\ge3Gx+1\) desde un menor. Esta última exclusión es escrita.

## F4-178. El mínimo del reloj en 388 hasta el propio plazo

Para una palabra que termina en \(V\), recorrerla al revés y
detenerse la primera vez que su ganancia alcanza \(G\).
Este criterio da el primer plazo de interés hasta 388, con una
salvedad en igualdad. Para comprobarlo, si la ganancia de todas
las partes finales es menor que \(G\), el sumando total es menor
que \(388G/3\). Una ganancia estrictamente inferior es a lo sumo
\(999G/1000\) a esos plazos por [comparación entera](control/repaso197.py).
No basta desde \(y<x\). Una ganancia estrictamente mayor es al
menos \(1001G/1000\). Una ruta inversa legal con esa ganancia
parte necesariamente de un menor, por (3) y la no negatividad del
sumando. El caso de igualdad sólo puede darse con exactamente
246 impares y 388 pasos, por factorización única.

Un primer cruce debe gastar más de 197 impares. Antes, la ruta
inversa también sale de \(-2\) y, por (2), su ganancia es como
máximo \(5/2<G\). Al llegar al impar inverso 197 se tiene una
ruta de F4-175 con al menos 137 pares. Con más de 142 pares ni
siquiera usando el resto del tiempo en impares se alcanza el
precio. Poner \(137+r'\) pares totales y \(197+a\) impares.
Para \(0\le r'\le5\) el primer valor posible de \(a\) satisface
\[
              3^a2^{54-a-r'}\ge3^{49}.
\]
Justo antes del cruce el último paso inverso tiene que ser impar
y la ganancia era insuficiente. De ahí los únicos plazos que se
deben probar. Para \(r'=5\) se admiten también prefijos con ceros
iniciales en la comparación de igualdad, siempre comprobando
primero los plazos más cortos.

| \(r'\) | \(a\) | \(L_{388}\) | Casillas |
|---:|---:|---:|---:|
| 0 | 41 | 375 | 530 |
| 1 | 43 | 378 | 3230 |
| 2 | 44 | 380 | 38105 |
| 3 | 46 | 383 | 191520 |
| 4 | 48 | 386 | 874200 |
| 5 | 49 | 388 | 0 |
| | | \(>388\), incluido infinito | 26 833 530 |

**Cómo se contrastó.** Poner \(U=(V+2)/3^{197}\). Para una
ruta que llega a \(V\) en \(D\) pasos deshacer el final de la
marca \(m\) en \(334+q\) pasos. El prefijo restante tiene longitud
\(l=D-334-q\), \(a\) impares y sumando entero \(B\) al multiplicar
su aplicación por \(2^l\). La ecuación completa es
\[
                 2^D U=3^a y+C,\qquad C=B+2^l m.              \tag{5}
\]
El resultado de despejar \(y\) sólo debe ser entero. Eso garantiza
la legalidad de todos los inversos por la coprimalidad. La ruta
del origen da \(2^{388}U=3^{49}x+C_x\). Se comparan por tanto
\(2^{388-D}C\) y \(C_x\) módulo \(3^a\). Si \(D=388\)
se exige además \(C>C_x\). Cada \(C_x\) lleva los 16 bits
iniciales para poder sumar en los padres correctos. Hay
7 342 256 palabras del origen antes de filtrar por padre.

[El primer cálculo](control/relojes197.cpp) genera los prefijos
por pasos con \(B\mapsto3B+2^i\) en un impar, y \(B\) constante
en un par. Para un cruce estricto se puede exigir el primer bit
directo impar. Guarda los residuos rápidos y ordena los de igual
precio, del mayor \(C\) al menor.
[El segundo](control/huecos197.cpp) elige sólo las posiciones
\(z_0<\cdots<z_{b-1}\) de los ceros, incluidos los iniciales,
y calcula por separado
\[
 C=3^a+\sum_{i=0}^{b-1}2^{z_i}3^{a+i-z_i}+2^l(m-1).
\]
Es la recurrencia sobre \(T^l y+1\). Compara \(2^{334}U\)
módulo \(3^a\), recupera el resto del origen módulo \(2^{16}\)
desde \(C_x\) y ordena los empates en sentido contrario.
[Las siete columnas coinciden en cada padre](evidencia/relojes197.csv).
Las dos columnas finales, `bits,m`, guardan una casilla con
\(L_{388}>388\) elegida por el primer recorrido. El bit bajo
de `bits` se lee primero y la longitud de esa palabra es \(54-q\).
Le sigue la palabra desde \(-m\).

Con \(L_{388}>388\) no pudo haber cita con \(l\le i\) en
ningún \(i\le388\), por prolongación simultánea. En 389 sí la
hay, por F4-177. Para el resto de las casillas también se sabe
que \(L_{388}\ge375\), de modo que ninguna tuvo \(l+14\le i\)
hasta 388 inclusive. Estas afirmaciones sobre relojes limitados
son uniformes en toda la casilla binaria.
