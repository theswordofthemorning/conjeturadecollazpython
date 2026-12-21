# El precio de añadir un paso inverso

F4-102 a F4-105. En cada entero positivo \(x\) se usa
\(T(x)=x/2\) si es par y \(T(x)=(3x+1)/2\) si es impar.
El reloj sigue tras 1. En \(d\) pasos se cuentan \(w_d(x)\) impares
en las entradas \(x,\ldots,T^{d-1}x\). Definir
\[
 V_d(x)=3^{w_d(x)}x,\qquad
 M_d(y)=\min_{T^dx=y}V_d(x),\qquad
 W_d(y)=\frac{2M_d(y)}{M_{d+1}(y)}-1 .
\]
Cada mínimo se alcanza y es positivo, pues \(2^d y\) es un origen
y todos los orígenes están en \([1,2^dy]\). El valor \(W_d(y)\)
mide el aumento relativo del mejor [producto](PRODUCTO.md) posible
cuando al reloj inverso se le concede un paso más.
Admitir longitudes menores da el mismo producto máximo, porque
anteponer pasos pares permite completar el reloj. En particular
\(W_d(y)\ge0\).

## Criterio finito para cada precisión

Para \(q=1,2,\ldots\), buscar **una fecha** \(d\ge0\) con
\[
                2qM_d(y)\le(q+1)M_{d+1}(y)\quad(y\ge3).         \tag{1}
\]
Para probar (1) basta hacer lo siguiente.

1. Recorrer sólo los impares \(x\ge3\) con \(3x<q\).
2. Poner \(y=T^{d+1}x\). Si \(y<3\), omitirlo.
3. Comprobar \(2qM_d(y)\le(q+1)V_{d+1}(x)\).

[PrecioInverso.finito](lean/PrecioInverso.lean) prueba las dos
direcciones. [LeyInversa.prueba_finita](lean/LeyInversa.lean) prueba
en Lean, sin censo ni cotas importadas como hipótesis, que
\[
 \boxed{\quad\text{LeyDeOmar}\iff\text{Collatz}
       \iff\forall q\ge1\ \exists d\ge0\text{ que cumple (1)}.\quad} \tag{2}
\]
Cada \(q\) tiene un test finito a una fecha **propuesta**. El
cuantificador sobre las fechas sigue abierto. No se exige la llegada
a 1 de los \(x\) para que su comparación aritmética se cumpla.

## El cálculo del mínimo

Separar el último paso da
\[
 M_0(y)=y,\qquad M_{d+1}(y)=
 \begin{cases}
 \min\big(M_d(2y),3M_d((2y-1)/3)\big),&y\equiv2\pmod3,\\
 M_d(2y),&\text{en otro caso}.
 \end{cases}                                                       \tag{3}
\]
El numerador \(C_d(y)=2^dy-M_d(y)\) es periódico de periodo \(3^d\).
En (3) se sustituye el mínimo por máximo y la segunda rama por
\(2^d+3C_d((2y-1)/3)\). También se puede obtener \(C_d\) por todas
las palabras de longitud \(d\). La palabra con \(w\) impares y término
\(c\) en \(2^dy=3^wx+c\) es legal si \(2^dy\equiv c\bmod 3^w\).
Al invertir la última letra impar se exige \(y\equiv2\bmod3\).
La preimagen es entonces positiva e impar. La letra par permite
siempre \(2y\). Así se justifica la equivalencia inductivamente.

Si \(T^{d+1}x=y\) realiza \(M_{d+1}(y)\), entonces
\[
 1+W_d(y)\le\frac{2V_d(Tx)}{V_{d+1}(x)}
    =\begin{cases}1,&x\text{ par},\\
                   1+1/(3x),&x\text{ impar}.\end{cases}           \tag{4}
\]
La cota prueba la reducción finita. Además, si \(z\) es la rama que
gana en \(M_{d+2}(y)\), puede usarse la misma rama en \(M_{d+1}(y)\).
Por tanto
\[
                 W_{d+1}(y)\le\max_{Tz=y}W_d(z).                  \tag{5}
\]
Todo antecesor de \(y\ge3\) es \(\ge3\). Una fecha que cumple (1)
sirve para todas las posteriores. Es el paso `avanza` de Lean.

**Precaución con los tramos.** Un camino de precio mínimo a una fecha
tiene todos sus prefijos de precio mínimo a sus respectivas fechas.
Se puede sustituir un prefijo y conservar la cola. No es lícito borrar
la ventaja acumulada antes de un sufijo. La ruta
\(7,11,17,26,13,20,10,5\) realiza \(C_7(5)=73\).
El sufijo desde 11 tiene numerador 23, inferior a \(C_6(5)=32\),
alcanzado por \(96,48,24,12,6,3,5\).

## Por qué el criterio excluye los dos obstáculos

**Si todos llegan a 1**, los pocos enteros del paso 1 entran en
\(\{1,2\}\) antes de una fecha común. El paso 2 acaba omitiéndolos a todos.

**Ciclos.** Suponer que para cada \(q\) existe una fecha válida.
Desde ella se tiene, para \(y\ge3,\ l\ge0\),
\[
 q\,2^l M_d(y)\le q M_{d+l}(y)+l\,2^l M_d(y).                    \tag{6}
\]
Se itera (1), usando \(M_{d+i}\le2^iM_d\) en cada término de error.
Si una vuelta desde \(y\) tiene longitud \(l>0\) y peso \(w\),
\(3^w<2^l\) por la contribución positiva de la vuelta.
Prolongar un camino óptimo da \(M_{d+l}(y)\le3^wM_d(y)\).
Tomar \(q=l2^l+1\) contradice (6).
[VentajaInversa](lean/VentajaInversa.lean).

**Fugas.** Bastaría entonces un impar \(x\) que nunca baje a 1 o 2.
Su trayectoria es inyectiva. Escribir
\(r=2(3x+1)\) y \(R=32^{9280r}\).
Para cada \(z<R\) que se encuentre con \(x\), la diferencia \(b-a\)
en \(T^a z=T^b x\) es única. En efecto, dos encuentros permiten
prolongar por las fechas cruzadas y usar la inyectividad.
Por finitud existe un entero \(l>0\) estrictamente mayor que todas
esas diferencias. Sea \(q=4(3x+1)l\), tomar una fecha válida \(d\)
y poner \(y=T^{d+l}x\).

Cualquier camino de \(d\) pasos hasta \(y\) permanece sobre el piso \(R\).
Si visitara \(z<R\) en el paso \(i\), daría la diferencia \(l+i\).
Tampoco repite ningún punto, pues ello haría periódico a \(y\).
Por la cota que se demuestra más abajo y por el primer impar desde \(x\),
\[
 \frac{M_d(y)}{2^d y}\ge 1-\frac1{2(3x+1)},\qquad
 \frac{M_{d+l}(y)}{2^{d+l}y}\le\frac{3x}{3x+1}.
\]
La separación es al menos \(1/(2(3x+1))\), mientras (6) permite
a lo sumo \(l/q=1/(4(3x+1))\).
[LeyInversa.sin_fuga](lean/LeyInversa.lean) cierra la contradicción.
El número \(R\) sólo sirve para la prueba de existencia y no se enumera.

### Cota elemental formalizada

Se puede prescindir de [Producto](PRODUCTO.md) para (2).
Si las entradas llegan por primera vez al destino, son distintas.
Las que están bajo \(32^n\), incluidas las que regresan de arriba,
son a lo sumo \(3\cdot29^n\). Apartar las últimas \(5n\) posiciones.
En el resto, el mapa \(T^{5n}\) sigue siendo inyectivo.
Para \(0\le u<32^n\) con \(w=w_{5n}(u)\le3n\) su imagen es menor
que \(3^w\le27^n\) por [Precision.porDebajo](lean/Precision.lean).
Los de mayor peso son a lo sumo \(29^n\), pues
\[
 \sum_{u<2^k}3^{w_k(u)}2^{k-w_k(u)}=5^k,\qquad
 3^w2^{5n-w}\ge108^n,\qquad 5^5\le108\cdot29 .
\]
La suma se obtiene por los dos levantamientos de cada palabra.
Ahora \(27^n+29^n+5n\le3\cdot29^n\).
[CuentaTreinta](lean/CuentaTreinta.lean).

Para entradas \(\ge32^n\), sumar por franjas
\([32^j,32^{j+1})\) da
\[
 \sum_{i<d}\frac1{x_i}
 \le\sum_{j\ge n}\frac{3\cdot29^{j+1}}{32^j}
 =928(29/32)^n.
\]
[ColaTreinta](lean/ColaTreinta.lean) hace una inducción finita hasta
un techo de todas las entradas y usa
\((29/32)^n(1+n/10)\le1\).
[PrecioCamino](lean/PrecioCamino.lean) prueba
\(1-V_d(x)/(2^d x_d)\le\sum_{i<d}1/x_i\)
por el primer paso. Con \(n=9280r\) se obtiene el \(1/r\) necesario.

## Primeras fechas verificadas

En [F4-102](evidencia/102.csv) se cotejan todos los valores de
\(M_d,M_{d+1}\) para \(1\le d\le10,\ 1\le y\le2^d\) por tres
procedimientos. [F4-103](evidencia/103.csv) continúa hasta 16 por
palabras y por (3). El control compara **todos** los valores antes
de resumir. La columna final da el piso de \(10^{12}\) veces el
producto de \(1+W_d\) sobre esos destinos. Se encierra multiplicando
y redondeando en ambos sentidos en unidades de \(10^{-32}\).
El máximo allí indicado está restringido a \(3\le y\le2^d\).
La ventana de destinos por sí sola no determina (1).

[F4-104](evidencia/104.csv) sí cubre todos los destinos para cada
\(q\) de 1 a \(2^{20}\). Hay 25 tramos. La última columna de esta
selección es un origen que aún falla una fecha antes.

| \(q\) incluido | Primer \(d\) de (1) | Origen |
|---|---:|---:|
| 1 a 9 | 0 | — |
| 10 a 21 | 3 | 3 |
| 22 a 27 | 6 | 7 |
| 28 a 81 | 11 | 9 |
| 82 a 2109 | 63 | 27 |
| 2110 a 2811 | 81 | 703 |
| 427762 a 965685 | 185 | 142587 |
| 965686 a 1001451 | 190 | 250363 |
| 1001452 a 1048576 | 192 | 333817 |

### Los dos sentidos del certificado

[umbralInverso](control/umbralInverso.py) mantiene una tabla de
mejoras estrictas de \(V_i/2^i\) por destino al variar \(i\).
Cuando un camino está dominado a esa fecha por otro más corto, sus
prolongaciones siguen dominadas. Se usan orígenes impares hasta
\(B=2200000\). La tabla de búsqueda propone cortes.
[verificarUmbral](control/verificarUmbral.py) los comprueba
independientemente con recorridos directos de los impares, sin cargar
los mínimos del generador. Para cada intervalo \([a,b]\) y fecha \(d\)
verifica lo siguiente.

1. Para \(b\), todo \(x\) del test finito que requiera comparación
   tiene una llegada testigo de longitud \(i\le d\) a \(y\), con
   \(2q\,2^{d-i} V_i(u)\le(q+1)V_{d+1}(x)\), tomando \(q=b\).
   Incluye la llegada vacía desde \(y\). Basta una llegada aunque
   no sea óptima. Esto implica (1) a la fecha \(d\) para todo el tramo.
2. Si \(d>0\), para \(a\) el origen indicado llega en \(d\) pasos a
   \(y\ge3\) y
   \(M_{d-1}(y)>\lfloor(a+1)V_d(x)/(2a)\rfloor\).
   Por (5) tampoco se cumplía antes ni para ningún \(q\ge a\).
   Se certifica esta cota contra **todos** los orígenes positivos.

Para justificar la segunda comprobación, cada nodo del
[archivo de 6942 nodos](evidencia/cert104.json) representa una exigencia
\(M_k(z)>K\). Un uno manda comprobar los hijos de (3), con umbral
\(\lfloor K/3\rfloor\) para el impar. Un cero termina la rama.
Si \(3\mid z\), sólo cabe la preimagen par en todos los pasos.
En cualquier otro caso se permite la cota
\(M_k(z)\ge2^k(z+1)-3^k\), ya que el máximo sumando a palabra libre
corresponde a aplicar siempre la rama impar.

Cuando esas dos reglas no bastan, para toda llegada en \(i\le k\)
desde un impar \(3\le u\le B\) se exige
\[
 \bigl(3(B+1)-(k-i)\bigr)\,2^{k-i} V_i(u)>3(B+1)K .              \tag{7}
\]
Se prueba también para \(i=0,u=z\). En cualquier ruta de \(k\) pasos,
cortar en el primer impar bajo o igual al techo \(B\), o en el destino
si no lo hay. En el tramo anterior cada entrada impar disminuye el
producto recíproco en una fracción no superior a \(1/(3(B+1))\).
Por ello la fracción conservada es como mínimo
\(1-(k-i)/(3(B+1))\). Esto da (7) como condición suficiente incluso si
el comienzo de la trayectoria está fuera del censo. No se visita 1 ni
2 en una trayectoria que termina en \(z\ge3\).
Así se pueden revisar las hojas por recorridos hacia delante.

## Reproducción

```sh
cd depuracion/fase4_20261218
bash control/comprobarInversa.sh minimos
bash control/comprobarInversa.sh tabla verifica
bash control/comprobarInversa.sh formal
```

El grupo `verifica` sólo requiere el certificado guardado, Python 3
y los ficheros de evidencia. `formal` necesita `LEAN_PATH` como en
[Fecha común](FECHA_COMUN.md#reproducción).
[18 consultas de axiomas](evidencia/inversaAxiomas.txt) en dos
compilaciones. La equivalencia completa (2) está formalizada.
La medición de las primeras fechas es una verificación externa.
[Flujo](FLUJO.md) desarrolla las consecuencias para una suma de
ventajas y el recuento de destinos por encima de un umbral.
