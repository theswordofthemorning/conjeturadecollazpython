# La entrada del visitante en un paso

[Origen de las masas](MARGEN.md) · [Tablas exactas](evidencia/51.csv) · [Control](CONTROL.md)

**¿Cuánto ganamos si el visitante sólo puede dar un paso?** En el resto
que dejan los precios de precisión creciente y las cinco casas, la
regla cubre aproximadamente **34,0796560191 %**. Más tiempo cambia
como mucho las últimas cifras que figuran en la tabla de abajo.
Los otros dos tercios exigen otra regla. Quedan los **6800 padres**.

## Desde qué sitio se cuenta

En los positivos, \(T(x)=x/2\) en par y \((3x+1)/2\) en impar.
Se continúa tras 1. El origen es \(N=n+bt\) y el sitio actual
\(Y=y+at\), \(t\) natural, \(a\) impar divisible por tres, \(b>0\) par,
\(y\) coprimo con tres. La altura relativa es la pendiente \(x=a/b\).
Se busca el primer sitio desde \(Y\) que alcance un positivo menor que
\(N\) en un paso, manteniéndose a altura al menos \(N\) desde \(Y\)
hasta allí. En un corte de fecha 46 se toma \(Y=T^{46}N\).
El visitante y el origen pueden llegar a fechas distintas.

En lugar alto la preimagen par \(2Y\) es demasiado grande. La impar
es \(m=(2Y-1)/3\) si \(Y\equiv2\bmod3\). Para que sirva en la cola
de la progresión basta
\[
  1<x<3/2,\qquad Y\equiv2\bmod3.
\]
La primera comparación es estricta porque \(a\) y \(b\) tienen
paridad opuesta. En fecha \(j\ge46\), \(x=3^{w_j}/2^j\), de modo
que tampoco hay igualdad con \(3/2\). Por cada prefijo físico finito
de paridades, el término constante deja de afectar las comparaciones
para \(t\) suficientemente grande. Así se decide con exactitud la
densidad de esa terminación. Un entero aislado requiere comprobar
sus alturas reales.

## Una garantía que sirve a cualquier altura

Los [ensayos F4-46](evidencia/46.txt) y [F4-47](evidencia/47.txt)
sugieren asignar puntos según dónde se encuentre el origen. Al
simplificar resulta la tabla siguiente. Cada fila se mantiene hasta
el inicio de la siguiente, con extremo inferior incluido.

| Desde \(x\) | Resto 1 | Resto 2 |
| ---: | ---: | ---: |
| 0 | 0 | 0 |
| 1 | 1 | 29 |
| 3/2 | 2 | 2 |
| 2 | 18 | 4 |
| 8/3 | 20 | 6 |
| 3 | 7 | 7 |
| 4 | 5 | 12 |
| 6 | 6 | 6 |
| 8 | 5 | 5 |

Cada punto representa \(1/29\). La rama par lleva a \(x/2\) e
intercambia restos. La impar lleva a \(3x/2\) y resto dos.
Salvo al acertar, los puntos del padre son a lo sumo la media de
los hijos. Basta revisar \(q=\lfloor18x\rfloor<288\) y la fila
constante por encima. [TablaAlta](lean/TablaAlta.lean) lo prueba
con el núcleo de Lean.

Si \(H_k\) es el número de terminaciones que permanecen altas por
pendiente durante \(k\) pasos, [ColaAlta](lean/ColaAlta.lean) da
\[
 (H_k/2^k)^2\le x (15/16)^k.
\]
Se usan \(2(A+B)^2\le6A^2+3B^2\) para los dos hijos y sus pendientes.
El crédito sin resolver tiende a cero. [RamasAltas](lean/RamasAltas.lean)
y [CuentaAlta](lean/CuentaAlta.lean) identifican terminaciones disjuntas
del parámetro inicial que realizan las visitas. El error en la fracción
es a lo sumo \(1/u\) desde \(k\ge15u^2a\) para entero \(u>0\).
Sobre altura dos hay al menos \(4/29\) y sobre cuatro al menos \(5/29\).

## El signo ya comprometido

Para \(N=n+2^{46}ut\), \(u\) impar múltiplo de tres, escribimos
\(w=w_{46}(n)\) y \(s\) para la paridad del primer sitio de resto
uno desde 46. En las [62 filas](evidencia/43.csv) vale \(w+s\ge31\).
El signo tiene [densidad mitad](../zorro20261213/cruce20261218/lean/Equilibrio.lean)
en cada progresión previa. Se fija después de las cifras ternarias.
El signo de [Preparar](lean/Preparar.lean) es el de
[PrecioLateral](../zorro20261213/victus3_20261218/lean/PrecioLateral.lean).
Los casos de `Elige` equivalen a detenerse en resto uno o quitar
un primer resto dos y decidir desde el siguiente sitio.

Con resto uno ya está fijada la primera paridad. Con resto dos se
leen \(i\) impares, un par y luego el bit \(s\). Dado el signo,
el peso de esa espera es \(2^{-i-1}\). En ambos casos se termina en
resto dos. Si \(g=3^{w+s}/2^{46}\), la pendiente de salida es
\(g/2\) o \(g(3/2)^i/4\), respectivamente. Ambas superan dos.
Desde \(i=4\) la tabla da cinco puntos a toda la cola. Los pasos
intermedios siguen altos.

| \(w+s\) | Puntos sobre 928 en toda la progresión, restos 1 y 2 | Fracción mínima dentro de cada signo, restos 1 y 2 |
| ---: | ---: | ---: |
| 31 | 192 y 95 | 12/29 y 95/464 |
| 32 | 80 y 88 | 5/29 y 11/58 |
| ≥33 | 80 y 80 | 5/29 y 5/29 |

[SaldoSigno](lean/SaldoSigno.lean) conserva el crédito mientras se
espera. [Terminal](lean/Terminal.lean) prueba que la terminación entera
tiene el signo. [DensidadAlta](lean/DensidadAlta.lean) toma el máximo
de los umbrales de un conjunto finito, inyecta los bloques completos
en la muestra y absorbe los bordes. [`paso46`](lean/SeisEstados.lean)
prueba la columna sobre 928 para los parámetros naturales con ese signo
**y** la cita real. La división por la mitad y el [doble recuento](control/signo46.py)
dan un piso de [20,990763 % del resto](evidencia/49.txt).

## La parte que puede alcanzar esa regla

Se parte de \(M=5536717434495277599-58847847009\) unidades de
\(D=589824\cdot2^{31}3^{14}\). El segundo sumando descuenta las
[cinco casas](DESCUENTO.md) en los mismos estados. Se dejan fuera
las aportaciones adicionales de F4-31 y F4-44 para evitar solapes.

En [relojUno.py](control/relojUno.py) el recorrido físico parte de
esas masas, avanza por las paridades y deja de cobrar un bit cuando
lo fija el signo. El segundo recorre las letras hacia atrás usando
que \(w+s\) aumenta justo con la nueva letra. A los \(k\) pasos
adicionales hay \(G_k\) aciertos y \(R_k\) pendientes en unidades de
\(1/(D\,2^k)\). Todo logro posterior tiene que venir de \(R_k\).
Una rama que ya bajó antes de la visita falla para esta regla. Incluso
si los términos constantes salvaran algunos comienzos de esa rama, a
plazo finito son un conjunto finito. Cada cota vale para la unión
de **todas** las fechas, sin intercambiar dos límites.

| \(k\) | Mínimo en el resto | Máximo en el resto |
| ---: | ---: | ---: |
| 16 | 16,3794 % | 65,7926 % |
| 64 | 32,4331 % | 37,3089 % |
| 256 | 34,0791 % | 34,0808 % |
| 1024 | 34,079656019091318542 % | 34,079656019091319250 % |

El intervalo [completo](evidencia/51.txt) de la cobertura acreditada
por las reglas combinadas va de **99,939754869635186136 %** a
**99,939754869635186138 %**. Sus extremos son redondeos hacia fuera
de \(1-M/D+G_k/(D\,2^k)\) y de esa misma fracción con \(G_k+R_k\).
La cola de altura tiende a cero y los estados de entrada son finitos,
así que esta regla tiene densidad. El extremo superior sólo limita
lo que acredita la regla. La propiedad buscada es reunirse con un
positivo menor. La llegada a 1 exigiría otro argumento.

Los números agregados son recuentos externos exactos. Lean certifica
los mecanismos indicados arriba, con [axiomas registrados](evidencia/axiomas.txt).
