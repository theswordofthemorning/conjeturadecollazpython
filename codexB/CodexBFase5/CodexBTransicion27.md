# El relevo del 27 ocurre en dos fechas

[Inicio](README.md) · [Vueltas completas del 27](CodexBVeintisiete.md) · [La criba](CodexBCribaPrecio.md) · [Datos](evidencia/CodexBCriba.csv)

Se compara en **el mismo nivel entero N** al menor positivo que sale
estrictamente por encima de N y al primer aceptado por la criba de
precio. Para el segundo se anota además el menor que alcanza su V
bajo la altura de esa V. El 27 es el representante del padre 27.
El 255 se usa aquí como entero del árbol global.

| N, extremos incluidos | Menor origen que supera N | Primero por precio | Socio físico de este último |
|---|---:|---:|---:|
| 80 a 4265 | 27 | 27 | 27 |
| 4266 a 4615 | 27 | 255 | 255 |
| 4616 a 6535 | 255 | 255 | 255 |

**Demostrado en Lean para los intervalos enteros** en
[Cambio27](lean/CodexBCambio27.lean), teoremas `fisico27`,
`fisico255`, `primero27` y `primero255`. La segunda línea dura
\(4616-4266=350\) techos. El primer puesto físico del 255
se extiende hasta 6559 incluido.

## Qué separa a los dos avisos

El 27 llega a 4616 en 45 pasos con 33 impares. El término que multiplica
al origen, aplicado a 27, vale exactamente
\[
  27\frac{3^{33}}{2^{45}}=
  \frac{150094635296999121}{35184372088832}\quad\in(4265,4266).
\]
Los términos aditivos pagan el resto. La criba de precio deja de
aceptar al 27 al llegar a 4266. Su recorrido todavía supera ese techo.
Para el 255, ocho impares consecutivos dan 6560 y el término
multiplicativo es \(1673055/256\in(6535,6536)\).

[Barrera255](lean/CodexBBarrera255.lean) prueba por inducción sobre
el origen que todo entero menor que 27 se mantiene a lo sumo en 80.
Desde cualquier positivo menor que 255 cada sitio es a lo sumo 4266 o
es precisamente 4616. Son afirmaciones para **todas** las fechas.
Se certifica cada tramo hasta encontrar un origen menor o entrar en
\(\{1,2\}\). En 4616 el primer nombre por precio es 27 a fecha 45.
La [unicidad del nombre y la fecha](lean/CodexBUnaPrecio.lean)
impide a otro candidato usar esa V para vencer en 4266. El 255 se
certifica en 6535. La monotonía de aceptación extiende los extremos
a todos los niveles intermedios.

## Qué ve la trayectoria

**Recuento exacto.** El programa [CodexBCriba.py](control/CodexBCriba.py)
prueba los orígenes por orden y compara la inversión de todo el árbol
con la de sus ramas conservadas. La tabla anota los sitios P del atajo.
La V clásica vale \(2P\).

| N | Origen físico | Fecha y sitio de salida | Ganador por precio | Fecha y sitio de la prueba |
|---:|---:|---|---:|---|
| 1024 | 27 | 36 en 1079 | 27 | 37 en 1619 |
| 4265 | 27 | 45 en 4616 | 27 | 45 en 4616 |
| 4266 | 27 | 45 en 4616 | 255 | 7 en 4373 |
| 4357 | 27 | 45 en 4616 | 255 | 8 en 6560 |
| 4616 | 255 | 8 en 6560 | 255 | 8 en 6560 |
| 6536 | 255 | 8 en 6560 | 447 | 10 en 8612 |

Que el origen sea el mismo no fija la V elegida. Además, que cambie el
primero de la lista de precio puede adelantar el cambio del mínimo físico.
Ninguna de estas diferencias implica un desacuerdo al comparar los dos
líderes **en una V fijada**. Tampoco se está comparando con el segundo
mínimo de componentes, que permite un ciclo encerrado bajo el techo.

