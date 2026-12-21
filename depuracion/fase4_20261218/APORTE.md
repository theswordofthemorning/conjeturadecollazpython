# Qué parte de las citas faltaba a la criba

[Construcción](CIUDAD.md) · [Cuenta de las cinco casas](DESCUENTO.md) · [Criba anterior](../zorro20261213/cruce20261218/LATERALES.md)

Se cuentan orígenes \(n=r+589824t\), \(t\ge0\). El corte \(H\) fija la última
consulta de la criba de fase 3. Las nuevas visitas pueden exigir más pasos.
Se conserva el mapa \(T\) y se permiten dos relojes libres. La magnitud
global es densidad natural entre **todos los positivos**. La construcción
es Lean. Las intersecciones de esta nota son un cálculo exacto externo.

## Unir las esperas

En la [construcción](CIUDAD.md), fijados la casa y \(k\ge26\),
todas las esperas y ambos lados equivalen a
\[
  T^{16}n=2^d(2\cdot8^k u-5),\qquad
  u\equiv\begin{cases}5\bmod16& k\text{ impar},\\
                        13\bmod16& k\text{ par}.\end{cases}
\]
En efecto, \(9^k u\equiv13\bmod16\) da \(v=(9^k u-13)/16\).
De \(v+1\) se leen \(s\) y \(f\). Los lemas de
[altura](lean/Altura.lean) y [elección](lean/EncuentroElegido.lean)
se aplican directamente a estas ecuaciones. No hay que suponer que
el primer índice elegido en `indices` es el más pequeño.

Esta condición fija un resto de \(t\) módulo \(2^{d+3k+5}\).
Dos longitudes distintas dan valoraciones distintas de
\(T^{16}n+5\cdot 2^d\). Para \(k\ge K\) todas las progresiones están
en un mismo resto módulo \(2^{d+3K+1}\). Esto justifica sumar las
densidades incluso en la unión infinita.

## Las mismas consultas en 16 y 30

Todas las longitudes de la unión fijan los mismos 14 bits bajos de \(t\),
con \(T^{16}n+5\cdot 2^d\equiv0\bmod 2^{14}\). Desde \(16+d\)
se leen bloques 110. En \(30\) y en cada paso hasta 93 el signo es 1.
En efecto, después de una vuelta los tres sitios tienen restos 1, 2, 2
módulo 3. El de resto 1 es impar y los otros heredan el signo. Incluso
en el borde \(d=0,k=26\), el sitio de fecha 94 es \(32v+21\), impar
de resto 1. Se usa exactamente la regla de [Códigos](../zorro20261213/cruce20261218/CODIGOS.md).

Las [dos inversiones](control/ciudad30.cpp) conservan la misma
terminación de \(t\). Una usa las plantillas de la fase 3 y la otra
explora antes de cada paso del visitante. La [tabla por padre](evidencia/28.csv)
guarda las dos columnas de signo. En 57 casos no se pueden intercambiar.
Se necesitan las partes de `m1`. En cada fila, \(3^{14}\) posibles
restos ternarios de \(t\) conservan idéntica densidad por coprimalidad
con la condición binaria. El signo ya está impuesto.

## Consultas posteriores

[Dos controles](control/persisten.py) comparan la trayectoria física
con las paridades forzadas. Calculan el precio por inversión hacia
atrás y por las palabras hacia delante de fase 3. Los precios conservan
\(D=6\). A partir de nueve pasos de la imitación, el sitio de cada fase
es congruente a −5, −7 o −10 módulo \(3^6\). En cada vuelta ese resto
se repite y la pendiente se multiplica por \(9/8\). Cuando la vuelta
completa ha pasado las consultas de precio, las vueltas siguientes
también las pasan mientras se siga la misma imitación.

| \(d\) | Padres con aporte | Suma de unidades ternarias |
| ---: | ---: | ---: |
| 0 | 2625 | 11048392881 |
| 2 | 2070 | 8706390932 |
| 3 | 1125 | 4734606815 |
| 5 | 275 | 1156007007 |
| 6 | 35 | 147664044 |
| 8 | 0 | 0 |

[Resultado por casa](evidencia/29.csv) · [Resumen de 30 a 93](evidencia/29.txt)

## Aporte de la unión larga

Hay aporte en 6130 padres y solape completo en 670. En las cinco
casas de F4-15, \(d=0\). Allí F4-15 exigía \(T^{16}n\equiv6\bmod8\)
y estas clases exigen 3. Se pueden sumar los dos aportes netos.
Si \(m_r\) es la última columna de la tabla individual, el aumento
sobre el resultado ya obtenido en la [cuenta de las nueve salidas](DESCUENTO.md)
en el laboratorio local, a \(H=46\), es
\[
\frac1{589824}\sum_r\frac{m_r}{3^{14}}
       \sum_{k\ge26}2^{-d(r)-3k-5}
=
\frac{147789321979}{254651607996366594394385971407589736448}.
\]
El incremento es de aproximadamente \(5{,}804\cdot10^{-28}\) como
fracción. La importancia de esta entrada es el control sobre el
instante y el visitante en las casas. Su aporte al porcentaje es muy
pequeño. No se ha retirado ninguna casa.

## F4-30 y F4-31 · Permitir que el origen baje

La misma ecuación de entrada da socio para **todo** \(k\ge0\).
Se conservan \(x=T^{16+d}n\), \(x+5=2\cdot8^ku<4n\) y
\(9^ku=16v+13\). El sitio \(3v+2\) aparece en \(J=16+d+3k+5\).
Para \(k=0,1,2\) se tiene
\[
  16(3v+2)=3\cdot9^ku-7<16n
\]
porque \(6\cdot9^k<16\cdot8^k\). Para \(k\ge3\) se aplica
[elección](lean/EncuentroElegido.lean), que sólo requiere \(8^ku<2n\),
la ecuación de llegada y la descomposición de \(v+1\).
La condición de permanecer alto hasta la cita es lo que costaba
26 vueltas en F4-27.

Para ponderar esta unión con la criba de fecha 46 basta revisar
unos pocos bordes por peso. Si \(J\le46\), se verifica
\(3^{w_{16}+2k+1}<2^J\) en los seis grupos de pesos. El descenso de
pendiente ya estaba cubierto. En los demás casos tomar
\[
 K_0=\left\lfloor(25-d)/3\right\rfloor+1,\qquad
 K_1=\left\lceil(30-d)/3\right\rceil .
\]
Para \(K_0\le k<K_1\) la salida de las vueltas ocurre en
\(j_0=16+d+3k<46\). El signo vale 1 hasta \(j_0\) inclusive. Allí
el sitio es \(32v+21\). El de fecha \(j_0+1\) es \(48v+32\).
Los cuatro pares anteriores a \(3v+2\) eligen 0 por su resto o por
herencia. Las consultas se detienen antes de \(J\).
Para \(k\ge K_1\) todo el tramo consultado es común, incluido el signo,
y la suma de densidades multiplica la de \(K_1\) por \(8/7\).

| Peso en 16 | 11 | 12 | 13 | 14 | 15 | 16 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Primer \(k\) que aporta a alguna casa | 10 | 9 | 9 | 8 | 8 | ninguno |

La [exploración](evidencia/30.txt) separa mantener altura de
mantener la visita. El [descuento](evidencia/31.txt) da una ganancia
de \(5942576603/14136003922769290985472\) sobre F4-17.
La cifra global alcanza **99,908214078397068797919 %**.
Esa cuenta ya incluye la unión larga. La [precisión creciente](PRECISION.md)
vuelve a comprobar los solapes tras cambiar la criba.
