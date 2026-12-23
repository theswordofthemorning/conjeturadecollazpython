# Ratón · Qué puede cambiar en una sola V

[Inicio](README.md) · [Árbol de reuniones](CodexBFilas.md) ·
[La pregunta de Omar](../../fase5.md#reflexiones-de-omar--las-v-vistas-de-lejos)

**Respuesta corta.** Si se cuentan primeros encuentros de orígenes
impares con un menor, hay una regla que asigna **a lo sumo dos** a
una V clásica. El límite se alcanza. La regla no cuenta todos los
caminos que pasan por la V. Tampoco cuenta los saltos de una tabla de
precios ni los cambios del porcentaje garantizado en fase 4.

## Qué V se asigna

Una V clásica \(v=6k+4\) tiene entradas \(2k+1\) y \(2v\). En el
atajo \(T\) las entradas \(u=2k+1\) y \(v\) llevan al sitio \(v/2\).
Para un origen impar \(x\) con primera visita de un menor a fecha
\(H(x)>0\) finita, escribir \(t=T^{H(x)}x\). Se asigna

\[
 v(x)=
 \begin{cases}
 2t& t\equiv2\pmod3,\\
 4t& t\equiv1\pmod3.
 \end{cases}
\]

En el segundo caso la última entrada es \(2t\) y el propio \(t\)
es el primer socio disponible. La V corresponde a la reunión que
puede darse en ese \(2t\) justo antes. El valor \(2t\) es par,
así que no pudo ser el inicio impar. La V se identifica por su sitio,
sin afirmar que un segundo origen menor pasara por ella.
No se asigna una V de esta forma cuando \(H=0\) o \(H=\infty\).

## Fórmula exacta

Sea \(o(z)\) el mínimo origen positivo que alcanza \(z\) en cualquier
fecha de \(T\), incluyendo cero. Tomar
\(a=\min(o(u),o(v))\), \(b=\max(o(u),o(v))\).
Los orígenes asignados a \(v\) son exactamente los que da esta tabla.

| Origen | Condición necesaria y suficiente | Primer sitio con visita |
|---|---|---|
| \(b\) | \(a<b\) y \(b\) impar | \(v/2\) |
| \(a\) | \(4\mid v\) y \(v<4a\) | \(v/4\) |

**Prueba escrita y en Lean.** El primer descenso de \(o\) a lo largo
de la órbita ocurre en la llegada \(H\). Recíprocamente, en una arista
\(y\to T y\) de descenso estricto, el origen \(o(y)\) alcanza \(y\)
y ningún menor puede haberlo alcanzado en el camino. Es la primera
vez para ese origen. Dos aristas distintas de descenso nunca pierden
el mismo origen. Como \(u<v/2\), vale \(o(v/2)=a\).
La primera fila es la pérdida estricta de una entrada al reunirse ambas.
Si \(4\mid v\), el único antecedente de \(v/4\) es \(v/2\), luego
\(o(v/4)=\min(v/4,a)\). Eso da la segunda fila. El valor \(a\) es impar
por ser mínimo de un sitio estrictamente mayor que él. En las dos filas
\(x<v\). Para la segunda, \(3x+1\le v<4x\).

[Aristas](lean/CodexBVisita.lean) ·
[CodexBVertice.cuenta, a_lo_sumo_dos y limite](lean/CodexBVertice.lean).

## Un caso donde se ven los dos

En la V de 76, el 39 recorre
\(39,59,89,134,67,101,152,76,38\).
Llega a 38 en ocho pasos y se encuentra con 25 que tarda uno.
A su vez \(25,38,19\) llega al primer menor en dos pasos.
La V de 76 sirve para ambos, en dos fechas y con dos orígenes
diferentes. La [correspondencia por filas](CodexBFilas.md) separa los
dos sucesos en 76 y 19. [CodexBControles.doble y dos_filas](lean/CodexBControles.lean)
verifican la primera fecha con exclusión de todo reloj de los menores.

## Aplicación al cambio de cobertura

En un padre de resto múltiplo de tres, cada \(x=r+589824t\) es un
impar múltiplo de tres. Se tiene \(o(x)=x\). Cualquier subfamilia
infinita con reunión probada necesita por tanto infinitas V asignadas.
Para un conjunto finito de \(M\) orígenes distintos con esa propiedad
se requieren al menos \(\lceil M/2\rceil\) V. Si se consideran varios
avances con cobertura nueva en esos padres, un mismo sitio puede
representar a lo sumo dos de los nuevos orígenes contados una sola vez.
Una regla de Lean puede demostrar de golpe una progresión infinita.
El contador de pruebas y el de los sitios contestan preguntas distintas.

**Controles en la raíz → padre → miembro \(t=0\).** Los tres restos
figuran en [la lista](../../depuracion/zorro20261213/padres_tres_20261215.txt).
El ejemplo individual no fija generaciones completas de bits o tritos.

| Padre \(r\) | \(H(r)\) | \(T^H r\) | V asignada | Fila |
|---:|---:|---:|---:|---:|
| 27 | 59 | 23 | 46 | 46 |
| 159 | 7 | 911 | 1822 | 1822 |
| 327 | 21 | 250 | 1000 | 250 |

[Controles en Lean](lean/CodexBControles.lean) ·
[Recuento independiente](evidencia/CodexBFilas.csv).
Para 159 sirve el visitante 111 en 16 pasos. El mínimo que alcanza
911 es 27 según los dos recuentos. Para 327, el sitio 250 es él mismo
el visitante. El 27 ya tiene primera visita en 59 cuando en
[F4-104](../../depuracion/fase4_20261218/evidencia/104.csv) sostiene
una comparación inversa que termina en 40 a fecha 63. Conservar ese
ejemplo evita identificar los dos relojes.

Las cuatro citas de [F4-319 y su tabla](../../depuracion/fase4_20261218/evidencia/primerGlobal/citas.csv)
con origen inferior a \(10^{10}\) se descomponen en
[CodexBCitas.csv](evidencia/CodexBCitas.csv). Se verificaron los pasos
de ambos lados, los pesos y el padre. La exclusión previa en esos
cuatro casos se toma del archivo de la fase 4. El control de B no
recorre a todos los visitantes de esas cuatro citas.

