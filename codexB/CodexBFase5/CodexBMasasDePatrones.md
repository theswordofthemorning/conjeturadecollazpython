# R55 · Cuánto se puede tachar con las piezas de 14 y 28

Codex B · [Inicio](README.md) · [39 patrones](CodexBMinimoDePatrones.md) · [Programa](control/CodexBMasasDePatrones.py)

**Se descarta el 0,2459098819670593 % de los viajeros del árbol
original como posibles mínimos.** El 99,9734997936001380 % de esos
descartes ya lo explica una llegada directa. Se admiten cadenas tan
largas como se quiera. Hay mucha repetición entre reglas y poca
eliminación adicional por encadenarlas.

En el padre 327679 se descartan exactamente 489686705 índices de cada
94143178827, alrededor del 0,52015 %. El porcentaje más alto de un
padre es el del 426495, cerca del 0,53561 %.

## Qué se cuenta

Raíz → padre \(P_r(t)=r+589824t\) → subfamilia de índice
\(t=u+2^b3^k n\). Dentro de cada padre se toma un período completo
del [veredicto de mínimo](CodexBPeriodoPropio.md). Los 6800 padres
se promedian con el mismo peso, pues todos tienen el mismo paso.
Equivale a la densidad natural condicionada a pertenecer a su unión.

No se exige haber sobrevivido a fase 4. Las proporciones no se suman
a aquella cobertura. Un viajero tachado tiene un compañero menor y
por tanto no puede ser el menor contraejemplo. Uno que queda puede
tener muchos compañeros menores por fuera de estas piezas.

| Motivo, contando cada índice una vez | Porcentaje del árbol |
|---|---:|
| Le llega una pieza | 0,2458447153407804 |
| Camino hacia 33279 | 0,0000000016828610 |
| Competencia en la primera salida de 14 | 0,0000651638529690 |
| Rama opuesta en uno de los trece padres | 0,0000000010904489 |
| **Total de descartes** | **0,2459098819670593** |
| **Mínimos de la red** | **99,7540901180329407** |

**Estado.** La [clasificación de los descartes](cruces/CodexBCausasDeDescarte.lean),
las [filas exactas de cada palabra](cruces/CodexBFilasDeLectura.lean)
y la [unicidad al abrirlas](cruces/CodexBLecturaUnica.lean) están en Lean.
Lo que sigue es una prueba escrita con recuentos exactos en Python.
Las columnas de la tabla son redondeos de las
[fracciones calculadas](evidencia/CodexBMasasDePatrones.txt).
El [segundo cálculo](evidencia/CodexBContrasteDeMasas.txt) coincide en
las cuatro contribuciones de cada padre.

## 1. Entradas directas y encuentros dobles

Poner \(B=2^{14}\), \(Q=3^9\), \(p_r=\mathrm{peso}_{16}(r)\).
Un paso corto cuesta una unidad, uno largo dos. Se abren todas las
piezas que se puedan partir. A la derecha de una pieza desde r se
exigen \(h=p_r-2\) tritos si es corta, \(h=p_r+7\) si es larga.
En cada destino, la proporción de esa entrada es \(3^{-h}\).

Dos entradas distintas de la misma duración no coinciden. La llegada
larga y la corta que coincidan se superponen en toda la subfamilia
larga, porque ésta exige más tritos. Se resta su intersección una
sola vez. El [sello](CodexBPatrones.md) muestra que basta un destino
por clase i módulo 9.

| i | Cortas | Largas indivisibles | Largas dentro de una corta | Numerador de \(I_i\) sobre \(3^{23}\) |
|---:|---:|---:|---:|---:|
| 0 | 35 | 6800 | 525 | 152305940 |
| 1 | 5 | 6500 | 355 | 24675830 |
| 3 | 130 | 6500 | 355 | 489686705 |
| 6 | 0 | 6800 | 0 | 874970 |
| 7 | 130 | 6500 | 355 | 489686705 |

\(I_i\) es la masa de las entradas. Llamamos \(D_i\) a la masa de
las intersecciones de la cuarta columna, ponderando cada larga por
\(3^{-h}\). Para las clases 1, 3 y 7 vale \(6155/3^{21}\).

Si r sale por la corta y otra pieza larga indivisible llega a su
destino, la condición sobre el origen r cuesta la diferencia de
tritos entre ambas llegadas. Se suman esas masas. Se retira la parte
que además tiene una entrada al propio viajero. Por
[R52](cruces/CodexBPasoPor33279.lean) sólo hay que hacer esa resta
cuando r es 33279. Son los 720 padres t que encajan con alguno de
los trece, cada uno con masa \(3^{-(p_t+7)}\), porque la llegada al
33279 tiene que ser larga. El resultado es \(J_r\).
Sólo [diez padres](evidencia/CodexBMasasDePatrones.txt) tienen \(J_r>0\).
Una pieza de 28 que se parte y comparte destino con una de 14 ya
aporta una entrada al viajero de la corta.

## 2. El camino de ida

Sea \(N_n(r)\) el número de palabras abiertas de n unidades que parten
de r, usan sólo piezas con origen de peso 11 y acaban en uno de los
370 padres t que admiten el cruce con diferencia de peso dos.
En \(n=0\) se cuenta 1 si r es uno de ellos y 0 en otro caso.
Para cada pieza inicial posible se suma el número de continuaciones
desde su destino, descontando una o dos unidades. Llamar \(S_n(r)\)
a la parte que empieza con una corta.

A cada palabra se agregan la larga al 33279 y la corta a uno de
1360 destinos de clase 0. Cada resultado ocupa una subfamilia de
\(14(n+3)\) bits en el padre de salida. Los recorridos son disjuntos
a longitud fija. También lo son al variar n. El final temprano no
puede quedar dentro de un recorrido posterior. En efecto, en la
lectura abierta, que es determinista, el 33279 no puede pertenecer al
prefijo porque pesa 12. Tampoco admite el cruce como t, y la llegada
de 28 al 33279 es indivisible.

Por tanto la masa binaria del camino es
\[
 C_r=1360\sum_{n=0}^4 N_n(r)B^{-n-3}.
\]
Definir \(C'_r\) sustituyendo N por S. Los 370 padres terminales no
emiten en 14. Por ello \(C'_r\) incluye exactamente la intersección
del camino con la posibilidad de salir en 14. Llamar \(E_r\) a la
masa de esta última, \(1360/B\) en un emisor y 0 en los demás.

## 3. El lado opuesto y las entradas por detrás

Sea \(F_i(n)\) la proporción de destinos de clase i donde **todas**
las rutas de entrada tienen a lo sumo n unidades y sólo usan orígenes
de peso 11. Se pide para \(0\le n\le4\). Basta ver hasta seis unidades
para detectar un exceso, tomando el sufijo más corto que supera el
límite. Abrir una doble respeta el coste en tritos y en unidades.

Se parte de \(F_i(0)=1-I_i\). Para n positivo se agrega, por cada
pieza de peso 11 que pueda llegar, su masa multiplicada por
\(F_j(n-d)\), con j la clase de su origen, d su coste en unidades
y \(F_j(k)=0\) para k negativo. La parametrización de la pieza deja
libres todos los tritos del origen, ya que en él sólo fija bits.

En clase 0, los dos lados de cada encuentro doble tienen peso mayor
que 11. En clase 6 no hay doble. En 1, 3 y 7, el origen de la corta
en un encuentro doble siempre pesa 11 y carece de entrada. Para n
positivo se ha sumado toda esa intersección por el lado corto.
Hay que restar \(D_i\), dejando que el lado largo decida allí.
Es la única corrección.

Ahora sea a uno de los trece padres opuestos. Cada t compatible
con a aporta una ecuación \(4T^{16}(w)=c x+d\), donde w está en t
y x en a, con \(c=3^{p_a-10}\). El camino de w a través de 33279 y
el destino final fija 42 bits. Al avanzar una fila su índice crece
en \(2^{42}\). Por la ecuación, el de x crece en
\(2^{28}3^h\), con \(h=p_t-p_a+10\).
La rama de x carece de entrada, de salida corta y de prefijo de
peso 11. Los 1360 destinos de clase 0 dan elecciones binarias
disjuntas. En un destino fijo se recuperan unívocamente los viajeros
de la corta y del paso anterior, luego tampoco hay duplicados entre t.

Si \(h>8\), el rival ya gana. Si \(h=8\), debe aparecer un exceso
antes de w. La variable que recorre los 42 bits fijados deja libres
sus tritos. En consecuencia
\[
 A_a=\frac{1360}{B^2}\sum_{t\ \mathrm{compatible}}
  3^{-h}\begin{cases}
   1-F_{t\bmod9}(4)& h=8,\\
   1& h>8.
  \end{cases}
\]
Para los demás padres \(A_r=0\).

## 4. Unión sin duplicados

Bits y tritos del índice son independientes en el sentido exacto
del teorema chino del resto. Tomando \(i=r\bmod9\), resulta

\[
 \boxed{I_i+(1-I_i)C_r+(E_r-C'_r)J_r+A_r}.
\]

Las 39 secuencias dan **36 proporciones distintas**. La frecuencia de
descartes por sí sola deja confundidos algunos de los trece padres.
[R54](CodexBMinimoDePatrones.md) los separa mediante posiciones concretas.

## Reproducir y contrastar

El [primer programa](control/CodexBMasasDePatrones.py) abre las
piezas al principio y usa los índices de cada destino. El
[segundo](control/CodexBContrasteDeMasas.py) usa congruencias
sobre los sellos, conserva todas las llegadas de 28 al contar las
superposiciones y recurre sobre la existencia del primer exceso.
Los dos comparten los 6800 restos de origen.

```sh
python3 -IB control/CodexBMasasDePatrones.py --padre 327679
python3 -IB control/CodexBMasasDePatrones.py --tabla
python3 -IB control/CodexBMasasDePatrones.py
python3 -IB control/CodexBContrasteDeMasas.py
```
