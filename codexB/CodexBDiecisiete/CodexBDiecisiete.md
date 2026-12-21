# Codex B · Del ciclo de −17 al de −5 con primera fecha exacta

[Lectura de Principia](../CodexBPrincipia/CodexBPrincipia.md)
· [El caso de −1](../CodexBPrincipia/CodexBRacha.md)
· [Las quince fases en el laboratorio](../../depuracion/raton20261212/PRUEBA_POR_FASES.md)
· [Plazos de F4-295](../../depuracion/fase4_20261218/LIMITE_RELOJ.md)

## Resultado para Astra

Sea \(T(x)=x/2\) si x es par y \((3x+1)/2\) si es impar, aun después de
1. Denotar por H la primera fecha j con \(T^jx=T^dy\) para algún
\(0<y<x\) y cualquier \(d\ge0\). Si falta la visita se toma infinito.

**Raíz → cinco padres con cabecera 65519 → una subfamilia por vuelta.**
En \(x=P_r(t)=r+589824t\), para cada \(s\ge22\) poner \(i=11s,\ w=7s\).
Fijar **\(i-13\) bits de t** por la condición
\[
       x+17=2^i v,\qquad 3^w v\equiv17\pmod8.                     \tag{1}
\]
Todos tienen un menor en \(i+3\). En la ventana de la sección 5, con
b=0, y también en densidad natural a s fijo, la proporción de
**primeras reuniones exactamente en \(i+3\)** satisface estas cotas
estrictas. El reloj d es libre.

Padre | x módulo 9 | Inferior | Superior | Al menos estas columnas de t entre \(3^{14}\)
---:|---:|---:|---:|---:
131055 | 6 | 0,769694758352 | 0,802750969116 | 3681427
327663 | 0 | 0,912787508818 | 0,938837362317 | 4365835
393199 | 7 | 0,908572358183 | 0,936192352491 | 4345674
524271 | 3 | 0,907980450914 | 0,935781728881 | 4342843
589807 | 1 | 0,750608697948 | 0,789538673573 | 3590139

Para cada padre una **misma selección** de restos de t a 14 tritos
sirve para todos los s. Cada resto elegido contiene, para cada s,
un entero de (1) con esa primera fecha, en la ventana para b=14.
La selección es por existencia. En particular, fijando los 373 bits
de t que dan \(x\equiv-17\bmod2^{389}\), cada columna seleccionada
admite **399, 410, 421, …**, con enteros que pueden cambiar.

Para \(i=396\) se han fijado 383 bits. El resultado identifica
fechas efectivamente alcanzadas y casillas con esperas sin tope.
No certifica todos los miembros de la casilla de 373 bits ni
aumenta el porcentaje de la unión. El resultado de fecha 399
incluye al padre 327663. El de 391 en la otra nota es para 262143.

**Procedencia.** En Principia,
[svenullrich, n-b38254db85](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-b38254db85#n-b38254db85),
líneas 24–45, utiliza el ciclo de −17 para estudiar visitantes de
precio limitado. Su
[n-f1db7bbcd6](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-f1db7bbcd6#n-f1db7bbcd6),
líneas 12–33, da el cambio a −5 tras un número par de vueltas.
[n-5ef1cc68ee](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-5ef1cc68ee#n-5ef1cc68ee),
líneas 14 y 24–44, estudia óptimos bajo un presupuesto de impares.
Aquí se trata a la vez el número par e impar de vueltas y el mínimo
del laboratorio entre **todos** los menores, con cualquier número
de impares. La prueba siguiente es independiente.

## 1. Las tres mitades y el visitante

Escribir \(F(c)=c/2\) si es par y \((3c-1)/2\) si es impar.
Al iterar desde 17 se recorren
\(17,25,37,55,82,41,61,91,136,68,34,17\).
En un paso se divide la diferencia con la órbita negativa por dos
y se triplica además si es impar. De ahí
\[
                Y=T^i x=3^w v-17,\qquad 8\mid Y .
\]
Poner \(d=\lfloor 3(w-1)/2\rfloor\), \(g=5\) cuando w es par y
\(g=7\) cuando es impar. El positivo menor \(y=2^dv-g\) recorre
el ciclo \(5,7,10,5\) con el desfase necesario para acabar en
\(U=T^d y=3^{w-1}v-7\). Así \(Y=3U+4\) y \(U\equiv4\bmod8\).
Los dos pasos pares y un impar desde U dan \(Y/8=T^3Y\).

Por \(2187^{22}>4\cdot2048^{22}\) resulta \(Y\ge4x\).
Además \(Y\equiv1\bmod9\). Una llegada a \(Y/2\) desde un menor
tendría que pasar por Y o por \((Y-1)/3\). El último es múltiplo
de 3 y al menos x. Hacia atrás sólo puede duplicarse. A \(Y/4\)
sólo se entra desde \(Y/2\), pues el destino es 1 módulo 3.
Ninguna de las dos mitades es un menor. Por tanto
\[
                  H(x)=i+3\quad\Longleftrightarrow\quad H(x)>i.   \tag{2}
\]
[Demostrado en Lean](CodexBSalto17.lean), `companero` y `exacta`.

## 2. Un potencial entero para controlar todo el camino firmado

Hay una función V igual a \(a^{11}\) salvo por 30 valores pequeños,
con \(V(17)=17^{11}\). Para \(a\ge17\), se tiene \(V(a)\ge17^{11}\),
con igualdad sólo si \(a=17\). Cuando además \(F(a)\ge17\),
\[
                  3^{11(a\bmod2)}V(a)\le2187\,V(F(a)).           \tag{3}
\]
La tabla se obtiene imponiendo igualdad en las once posiciones del
ciclo, empezando en 17. Fuera de él se disminuyen las infracciones,
tomando la parte entera de la cota de la derecha tras la división.
Para verificar el resultado basta comprobar por sustitución hasta
273. En los pares siguientes manda \(2048<2187\). Para los impares
bastan \(85a\le57F(a)\) y \(57^{11}3^{11}\le2187\cdot85^{11}\).

Desde \(a<17\) no se llega a 17. El conjunto de esos valores junto
con 19,22,28 es estable. Al multiplicar (3) en un recorrido que
llega a 17 en l pasos con p impares se obtiene
\[
             3^{11p}V(a)\le3^{7l}17^{11},\qquad 11p\le7l.       \tag{4}
\]
[Demostrado en Lean](CodexBPotencial.lean), incluida la evaluación de
la tabla por el núcleo, `tabla_ok`, `paso` y `control`.

## 3. Sólo quedan visitantes con más de w impares

El [pase de precio](../../depuracion/fase4_20261218/lean/PrecioLibre.lean)
a precisión u para Y es una llegada \(T^l y=Y\) con p impares,
\(p\le w+u,\ 2^l3^w\le2^i3^p\) y \(y<x\) si se empata en la segunda
desigualdad. El origen mantiene la altura \(3^{w_j}\ge2^j\) en todo
prefijo hasta i, por inspección de la primera vuelta y \(2187>2048\).

Si \(p\le w\), existe \(a>0\) con
\[
    y+a=2^l3^{w-p}v,\quad F^l a=17,\quad w_l^F(a)=p .
\]
En efecto, restar un bloque \(2^l3^{w-p}v\) de y si cupiera daría
un destino al menos \(3^wv\), imposible. La diferencia positiva
refleja las paridades. Por precio \(l\le i\). Poner \(n=i-l\).
De (4) se deduce \(11(w-p)\ge7n\). Para \(n>0\) resultaría
\(3^{11(w-p)}\ge2187^n>2048^n\), en contra del precio. En empate
\(l=i,\ p=w,\ a=17,\ y=x\). Tampoco hay pase.

Con más de w impares, cortar el sufijo más corto con exactamente w.
Su origen W es impar. Reflejar ese sufijo como antes. Su longitud es
al menos i por (4). Si es \(i+q\), y antes hay t′ pasos con p′
impares, se obtiene el **criterio equivalente** siguiente.
\[
\begin{split}
 &a\ \text{impar},\quad F^{i+q}a=17,\quad w^F_{i+q}(a)=w,\\
 &T^{t'}y=W,\qquad W+a=2^q(x+17),\quad p'=w_{t'}(y)\le u,\\
 &2^{t'+q}<3^{p'} .                                               \tag{5}
\end{split}
\]
En la vuelta se usa la misma reflexión. La última desigualdad es
estricta porque \(p'>0\). [Demostrado en Lean](CodexBPase17.lean),
`mismoPrecio`, `superaPrecio` y `criterio`. Esta equivalencia es para
el pase, todavía falta transferir el resultado a H.

## 4. Recuento de anclas y tritos

Llamamos ancla al valor a de (5). Si la **primera** llegada a 17
ocurre en \(\ell\) pasos, lo que queda son vueltas completas. Por
ello \(\ell=q+11h\), con \(7h\) impares y \(0\le h\le s\).
El primer tramo no repite sitios. Antes de 17 sus impares, si hay,
son distintos y al menos 19. Multiplicando el efecto de F,
\[
 \frac{a}{2^q}
 \le 17(2048/2187)^h\prod_{j=0}^{7h-1}
              \frac{3(19+2j)}{3(19+2j)-1}<18 .                     \tag{6}
\]
En efecto el cociente entre cotas consecutivas decrece, en el paso
de 0 a 1 sigue dejando la cota por debajo de 18, en el de 1 a 2 es
menor que uno y desde el de 6 a 7 es menor que \(24/25\).
Así, para \(q\le16\), todo \(h\ge280\) daría \(a<17\).
Comparé [paso a paso](CodexBAnclas.py) con [saltos de impar a impar](CodexBVerAnclas.cpp)
en ese rango. Hay 27293 pares \((q,a)\), todos con \(h\le19\).
Sirven por tanto para **cada** \(s\ge22\).

Se elige \(N=x+17\) en los tritos de Haar, condicionado a su resto
módulo 9. Para cada par invertir desde \(W=2^qN-a\). Basta el primer
cruce \(3^{p'}/2^{t'}>2^q\), que se consigue en un paso impar.
Cada palabra es legal en un único resto de N módulo \(3^{p'}\).
La masa \(3^{-p'}\) por la ganancia al cuadrado vale
\(3^{p'}/4^{t'}\). Esta última es la probabilidad de la palabra
con pesos \(3/4,1/4\) para impar y par. Al no prolongarse entre sí
los primeros cruces, el coste total por ancla es a lo sumo \(4^{-q}\).

* Para \(q>16\) se amplía a todos los a impares entre 1 y
  \(18\cdot2^q\). Cada resto de a módulo 9 se repite exactamente
  \(2^q\) veces. Incluso condicionado a N módulo 9 el coste por
  palabra sumado sobre esos a es \(9\cdot2^q3^{-p'}\).
  La cola completa cuesta a lo sumo \(9/2^{16}\).
* Para \(p'\le16\) y \(q\le16\) se toma la unión exacta. [Dos](CodexBDiecisiete.py)
  [lecturas](CodexBVerTritos17.cpp) coinciden en los 43046721 restos
  de N. Aquí \(p'\le16\) obliga a \(q\le9\). La fracción complementaria
  en cada padre da el techo. Se trata de pases existentes a precisión 16.
* Para \(p'>16\) y \(q\le16\), se suman los cruces hasta paso 290
  conservando el destino módulo 9. El coste de una rama todavía
  abierta se acota por \(3^{p'}/4^{290+q}\) en el paso 290. Se
  multiplica por 9 al condicionar y si quedan menos de dos impares
  leídos se permite el cargo en todos los restos. [El contraste](CodexBSegunda17.py)
  cuenta por las posiciones \(t_1,t_2\) de las primeras inversiones
  impares y la fecha del cruce. Se tiene
  \(W\equiv2^{-t_1}+3\cdot2^{-t_2}\bmod9\). De los finales posibles
  se quitan las extensiones de los cruces anteriores. Si q es cero
  se separa el cruce inmediato en el primer paso.

El resultado inferior excluye incluso anclas que exigirían más
vueltas de las observadas. El conjunto de tritos bueno es por
tanto común a todas las fechas estudiadas. [Capas](CodexBCapas17.csv)
· [Cotas](CodexBCotas17.csv) · [Repetición](CodexBControl17.txt).

## 5. El paso a enteros, con todo el reloj del visitante

Dados b tritos de t, poner \(h_0=\lfloor\log_2 i\rfloor+1\),
\[
 K=20(i+h_0+52+2b),\quad u=12i+13h_0+672+26b,\quad
 X=2(K+4)2^i3^u.
\]
Trabajar en \([X,2X)\). Hay períodos completos de \(2^{i+3}3^u\).
Las condiciones de (1) en el padre con b tritos fijados dejan
\(X/(72\cdot2^i3^b)\) orígenes. Al variar la parte libre se ven
uniformemente los tritos de N permitidos hasta u. Como en la
[sección 4 del caso −1](../CodexBPrincipia/CodexBRacha.md),
\(2^K<2^i3^u\) por \(3^{12}>2^{19},3^{13}>2^{20},3^{672}>2^{1040}\).

En el sentido del techo basta
[PrecioNatural.cerrada](../../depuracion/fase4_20261218/lean/PrecioNatural.lean)
a precisión 16. En sentido contrario
[CodexBNatural.reparto](../CodexBNatural/CodexBNatural.lean) limita
el número total de orígenes sin pase a precisión u pero visitados
a fecha i por un menor. Se permiten tiempos arbitrarios para éste.
Si \(A_K\) cuenta las palabras de K pasos que en todo prefijo
satisfacen \(2^j\le2\cdot3^{w_j}\), el límite es
\[
              (K-i+1)\lceil2X/2^K\rceil A_K .
\]
Usando la misma estimación por el peso final,
\(A_K/2^K<2\cdot2^{-K/20}\), la pérdida relativa es menor que
\[
      432(K-i+1)3^b\,2^{i-K/20}<10^{-10}.
\]
En efecto \((K-i+1)/2^{h_0}\le25+b\) para \(i\ge242\), y
\((25+b)(3/4)^b\le25\). Se descontó ese margen en la tabla.
Para el paso a densidad a fecha fija véase
[F4-288](../../depuracion/fase4_20261218/RELOJ_NATURAL.md).

Dado un padre, la proporción de columnas donde la medida condicional
del conjunto común es mayor que \(10^{-10}\) supera el piso tabulado.
Cada una da al menos un entero a cada fecha, pues el ensayo de u
tritos contiene ese conjunto y pierde menos del margen. Para i=396
y b=0, \(X=18288\cdot2^{396}3^{5541}\), de 9193 bits. Con b=14,
\(X=19408\cdot2^{396}3^{5905}\), de 9770 bits.

## 6. Qué quedó comprobado y cómo repetirlo

En Lean 4.35.0-rc2 se demostraron (2), (3), (4), el corte (5) y
sus lemas auxiliares. [Registro y axiomas](CodexBLean17.txt).
La deducción de la tabla combina prueba escrita y recuentos exactos
externos. No está formalizada en su totalidad.
[Huellas de cálculo](CodexBHuellas17.txt).

```bash
c="$lab/codexB/CodexBDiecisiete"
bash "$c/CodexBFormal17.sh" "$lab" ~/trabajoB/mathlib
bash "$c/CodexBRepetir17.sh" "$w/vuelta17"
```
