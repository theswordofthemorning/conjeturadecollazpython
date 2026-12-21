# Qué aporta la cita alta por padre y en total

[Teorema tras un corte](TRAS_CORTE.md) · [Punto de partida](PRECISION.md) · [Controles](CONTROL.md)

La referencia es F4-37, por reunión con menor en el atajo \(T\),
con los dos relojes libres y densidad natural entre todos los positivos.
Sus consultas terminan en 46. Para construir el socio usamos además
una terminación binaria de longitud variable **después** del corte.
El peso \(w_j\) es el número de impares antes de \(j\).

## Una entrada concreta por casa

Entre las celdas ocupadas en 30 sólo se pierde toda prolongación
en algunas de peso 20 y signo 0. En cada casa hay a lo sumo
\(\binom{14}{20-w_{16}}\) terminaciones de ese peso con ese signo
por la correspondencia con las paridades físicas. Se puede quitar
también la terminación de la visita por −5, y en las cinco casas
las de la segunda imitación con \(k=3\) y \(k\ge4\).
Se cargan ambos signos por cada terminación retirada. El
[margen exploratorio](evidencia/38.txt) queda positivo incluso en
212383, la casa más ajustada.

Se puede señalar una terminación en vez de depender de ese margen.
Con \(n=r+589824t\), exigir
\[
 X=T^{16}n\equiv-1\bmod 2^{14},\qquad s_{30}=1 .
\]
En cada padre fija un resto de \(t\) módulo \(2^{14}\).
Las marcas de 16 y 30 por las dos inversiones de
[ciudad30](control/ciudad30.cpp) dan [la misma tabla](evidencia/39.csv).
Cada casa conserva al menos 3572044 de \(3^{14}\) partes ternarias
en la derecha. El mínimo se da en 68347. En 4885 casas también queda
masa a izquierda.

Prolongar los impares hasta 46 y elegir signo 1 en 46.
Desde el primer impar, el resto 2 hereda el signo. Todos los
bits posteriores a 16 son impares, de modo que la pendiente crece
por \(3/2\) en cada paso. En fechas \(j\ge30\), la razón original
es \((3^{w_{16}}/2^{16})(3/2)^{j-16}\). El precio máximo del centro
es \((3/2)^{j-24}\) a la precisión creciente. En la derecha el
visitante puede tener un impar más y la referencia se multiplica por
tres. Así se sobrevive todo el tramo. Esta rama nunca había aportado
por la entrada de ciudad de F4-31 ni por la segunda imitación de las
cinco casas. Las terminaciones en 16 las separan.

Cada unidad de la columna `m1` pesa ahora \(1/N_*\), con
\(N_*=589824\cdot2^{31}3^{14}\). Aplicar la prolongación de
[la franja](TRAS_CORTE.md) aporta una fracción \(2^{-e-4}\) de esa
unidad. La primera parte [comprobada](evidencia/42.txt) tiene densidad
\(1838153487559/104080584933294539204074030497792\).
Es pequeña y estrictamente positiva **en los 6800 padres**, incluidas
las 670 casas que carecían de aporte al usar sólo la entrada de −5.
La cuenta total que sigue ya la incluye.

## Aplicación a todas las celdas

Se conservan las [62 celdas con masa](evidencia/43.csv) por peso
\(w_{46}\), resto menos uno \(z\) y signo \(s\).
Los dos recorridos de F4-34 coinciden en 432035 filas no nulas del
desglose anterior a la suma, con [huella conservada](evidencia/43.txt).
En cada celda el paso de ajuste \(e\) depende sólo de los tres índices.

* Las citas de las cinco casas fijan sus bits hasta una fecha a lo
  sumo 46. Se restan dentro de su celda según la última columna de
  masa de esas citas, `cinco`. Se recuperan las 58847847009 unidades
  de F4-37 por los dos recorridos.
* Las entradas por −5 de F4-31 pueden fijar bits posteriores.
  [Separación](control/separar.py) contrasta las paridades y la
  congruencia del sitio con la nueva regla. Hay discrepancia antes
  de que quede libre el primer bit. Para la cola de vueltas basta la
  primera discrepancia dentro del bloque de imitación común.
  Se conserva completa la ganancia de F4-31.

Si \(U\) es el peso pendiente de F4-34 y \(V\) la parte de las cinco
casas dentro de una celda, el incremento sobre F4-37 es
\[
\frac{1}{N_*}\sum_{w,z,s}(U-V)2^{-e-4}
=\frac{51743806139217830715532753}{34693528311098179734691343499264}.
\]
El [control por complemento](evidencia/44.txt) reconstruye la
preparación física y las primeras longitudes de la serie.
El nuevo piso global es
\[
\frac{242633113530580052518345372469431}{242854698177687258142839404494848}
\quad\text{(aproximadamente 99,90875834448750 %).}
\]
La extensión aporta cerca del 0,163 % de lo pendiente en F4-37.
Es un cálculo exacto externo con el mecanismo en Lean. Toda casa
tiene una mejora identificable y siguen abiertos los 6800 padres.
