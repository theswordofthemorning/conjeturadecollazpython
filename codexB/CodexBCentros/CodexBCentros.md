# Codex B · Los mínimos admiten tritos sin límite

20 de diciembre de 2026 · HP · [F4-271](../../depuracion/fase4_20261218/SALIDA_BANDAS.md) · [F4-266](../../depuracion/fase4_20261218/ARBOL_COMUN.md)

**Prueba escrita y recuento exacto externo.** En **cada** casilla de
un mínimo de F4-224 que queda abierta en F4-258 hay una prolongación
binaria finita, de cero a cuatro bits, y un conjunto de columnas
ternarias de medida positiva en el que todas las bandas quedan libres
a **toda** precisión. Por tanto, ningún árbol finito de paridades y
tritos con cierre D o (L y R) en las hojas puede cubrirla entera.
Se admiten árboles adaptativos y cualquier reloj del visitante.

Raíz → cada uno de los 6800 padres \(x=r+589824t\) → la subfamilia
del mínimo de ese padre, con 373 bits y \(b=0,\ldots,14\) tritos de t.
Se certifican las 6142 casillas binarias abiertas, incluidas las 5426
que siguen abiertas con 14 tritos. Al contar por nivel son 85025
casillas, muchas por inclusión. No se suman como masa disjunta. Las
casillas con cierre previo conservan el resultado de Astra.

El mismo certificado funciona para **cada una de las 1876** casillas
de [la muestra a 14 tritos](../CodexBMargen/CodexBMargen.md)
sin cierre tras 416 unos. La extrapolación al padre 262143 sigue siendo
estadística. [Costes, huellas y niveles](CodexBCoste.txt).

## Dónde se elige la columna

Con \(T(n)=n/2\) en par y \((3n+1)/2\) en impar se continúa tras 1.
Sea \(J\) una fecha, \(Z=T^Jx\), \(W=w_J(x)\) el peso anterior a J.
Usamos [los pases de F4-256](../../depuracion/fase4_20261218/FIN_DE_RACHA.md)
y la condición S de [F4-261](../../depuracion/fase4_20261218/CEROS_AISLADOS.md).
Un pase a la banda h significa
\[
 T^d y=V=3^h(Z+1)-M,\quad 1\le M\le 2^h,\quad
 p=w_d(y)\le W+h+u,\quad
 2^d3^{W+h}\le 2^J3^p.
\]
En empate se exige \(y<x\). La condición S es la ausencia de todos
esos pases para todo h. Se comprueba \(3^W>2^J\).

Para cada mínimo basta tomar el mayor b todavía abierto y el nodo n
de salida de F4-271. En la muestra se busca el nodo más corto que
sirve. El código n es un uno seguido de la palabra añadida.
Sea \(x_*\) el representante obtenido preservando esos b tritos
con el ajuste mínimo no negativo. A fecha
\(J=389+\lfloor\log_2 n\rfloor\) se escoge
\[
        x_0=x_*+2^J3^{b+2}q,\qquad 0\le q<3^{14-b}.
\]
Se conservan los bits y se completa el nivel 14 de t. Los valores
[quedan registrados](CodexBColumnas.csv). Para 144831 la primera
elección con S daba una cota superior a uno. Se usó la siguiente,
\(b=4,\ n=1,\ q=2\). En 7302 filas de las dos tablas juntas ya era
\(b=14\). El valor de \(x_0\) se usa para fijar el cilindro. Las
columnas más finas son \(x=x_0+2^J3^{16}v\).

Se comprueba S en \(x_0\) a precisión absoluta \(u=16\) por dos
vías, [la búsqueda del visitante mínimo](../CodexBCola/CodexBBandas.py)
y [el representante grande de Astra](../../depuracion/fase4_20261218/control/ventanaBandas.py).
La [auditoría](CodexBAudita.py) verifica la pertenencia y el destino
por una segunda construcción de cada palabra. Desde aquí Z denota
el destino de \(x_0\).

## Cortar una visita futura

Supongamos que en una columna más fina hay un pase nuevo a una
banda h. Tiene más de \(p=W+h+16\) impares. Cortar desde el destino
al completar el impar inverso número p. La parte final de la ruta
tiene d pasos, empieza en un impar y tiene precio relativo
\[
                   \lambda=2^{d-J}/3^{16}.
\]
Su entrada es \(y+2^d v\) para un centro entero impar \(y>0\), con
\(T^d y=3^h(Z+1)-M\). En efecto, el destino cambia en \(3^p v\).
El traslado se deshace como en
[PrecioLibre.clase](../../depuracion/fase4_20261218/lean/PrecioLibre.lean).
Una entrada menor que \(2^d v\) tendría un destino menor que \(3^p v\)
por la cota estricta, y la entrada residual cero llevaría a cero.

Necesariamente \(\lambda>1\), por S y porque \(2^{d-J}=3^{16}\)
es imposible. Cada sufijo del centro también tiene precio relativo
mayor o igual a uno. Un precio estrictamente menor produciría un
pase a precisión 16. En consecuencia
\[
 d\ge J+26,\qquad r_i=2^i/3^{w_i(y)}\le\lambda
                       \quad(0\le i\le d).                       \tag{1}
\]
La lectura de la ruta del centro conserva las paridades bajo traslados
en \(2^d v\). El corte se usa simultáneamente para todos los h.

## Ventana y coste de cada centro

El error aditivo
\(C=2^d T^d y/3^p-y\) es la suma de \(r_i/3\) en los sitios impares.
Así \(3C\le p\lambda\). En esos mismos sitios
\(r_i-r_{i+1}=r_i/3\), y en los pares
\(r_{i+1}-r_i=r_i\le\lambda/2\). Luego
\(2C\le2+(d-p)\lambda\), en particular \(5C\le2+d\lambda\).
Poner
\[
     Q=\left\lfloor\frac{2^d(Z+1)}{3^{W+16}}\right\rfloor.
\]
Sustituir el destino por el extremo superior de la banda desplaza la
entrada lineal en \(2^d M/3^p\le 2^d/3^{W+16}<\lambda\).
Como \(\lambda>1\), obtenemos
\[
                   0\le Q-y\le(d+7)\lambda/5 .                  \tag{2}
\]
Cada y fija el índice \(h=w_d(y)-W-16\). Se cuenta una vez.

Para un centro dado, la parte que falta de la inversión desde
\(y+2^d v\) necesita ganancia \(3^i/2^l\ge\lambda\), donde l es
el número de pasos de esa parte e i su peso. Se detiene en el primer
cruce. Una palabra inversa concreta exige una clase de v módulo
\(3^i\). En cada impar inverso hay una división por tres y el
coeficiente de v antes de las divisiones es potencia de dos.
El dominio de legalidad cuesta a lo sumo \(3^{-i}\). Aquí se usa la
medida uniforme en las cifras ternarias de v.

Las palabras de primer cruce no se prolongan unas a otras. Multiplicar
\(3^{-i}\) por la ganancia al cuadrado da
\((3/4)^i(1/4)^{l-i}\). Esos pesos suman a lo sumo uno por la medida
producto de palabras binarias. La unión de columnas con alguna visita
que use el centro cuesta a lo sumo \(\lambda^{-2}\), como en F4-265.
La prueba vale para cualquier precisión finita y para su unión. No
requiere independencia entre centros.

## Ocho fechas más una cola

Para \(d=J+26,\ldots,J+33\) se cuentan los centros impares que
cumplen el destino y (1). Los [ocho recuentos](CodexBReservas.csv)
se llaman a0 hasta a7. El nivel de esta segunda tabla es siempre 14.
Para \(d\ge D=J+34\) hay como máximo
\(1+(d+7)\lambda/10\) impares por (2). Escribiendo
\(L=2^{34}/3^{16}\) y sumando las dos progresiones,
\[
 \text{coste}\ \le
   \sum_{i=0}^7 a_i(3^{16}/2^{26+i})^2+
              \frac{D+8}{5L}+\frac4{3L^2}.                      \tag{3}
\]
El [cálculo racional](CodexBCoste.py) contrasta (3) con un entero
de denominador \(15\cdot 2^{68}\). En los mínimos el mayor coste
corresponde a **292123**, inferior a 0,923079935. Queda libre más de
0,076920065 de las columnas bajo cada prefijo y cada elección de q.
En la muestra el mayor coste es inferior a 0,813837922.

En toda columna no excluida, S se conserva al leer unos por F4-261.
D y R están ausentes, pues el destino es unidad módulo tres.
Todo prefijo binario finito se realiza con los tritos fijos. Si
hubiera un árbol finito con cierre en todas sus hojas, tomar su
máxima precisión ternaria y una columna no excluida a esa precisión.
Continuar por unos hasta superar todas las fechas del árbol.
Cualquier cierre anterior persistiría, contradicción. Esto vale
también para los b menores de la misma casilla. Al alargar el
prefijo puede cambiar el entero. **No se produce un contraejemplo a
Collatz ni se aumenta el porcentaje retirado.**

## Controles y reproducción en el HP

* [Bloques](CodexBCentros.cpp) recorre la ventana (2) desde arriba.
  Avanza 13 sitios por vez y comprueba (1) por dentro al encontrar
  el destino. [Rachas](CodexBRachas.cpp) parte de la ventana
  \(2^d Z/3^{W+16}-d\lambda/3\) hasta el extremo superior, recorre
  desde abajo y descarta en cada racha par. Se usa que \(r_i\)
  disminuye en las rachas impares. Coinciden las 64144 cuentas.
* [Contraste literal](CodexBBordes.py) recorre desde 1 todos los
  impares hasta la cota del extremo superior en 1368 consultas de
  tamaño pequeño. [Incluye bandas de índice positivo](CodexBBordes.txt).
* Requiere Python 3.10 o superior y g++ con OpenMP, GMP y enteros
  largos de 64 bits. Usar de 1 a 9 hilos y una carpeta local nueva.

```bash
d="$HOME/lab_A/codexB/CodexBCentros"
tmp=$(mktemp -d "$HOME/trabajoB/CodexBCentros_XXXXXXXX")
bash "$d/CodexBRepite.sh" "$HOME/lab_A" 4 "$tmp/recuento"
```
