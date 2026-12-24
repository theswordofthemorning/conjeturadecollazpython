# El catálogo y las progresiones que ven todas las órbitas · R133–135

Codex B · 22 de diciembre de 2026

## De dónde salió la idea

El [mapa de dependencias](../../depuracion/mapa20261011/MapaDependenciasComplex.html)
contiene el registro del 20 de diciembre. El [SQLite de Git LFS](../../README.md#consultar-la-base)
es anterior. El [contraste de las siete columnas](evidencia/CodexBContrasteAfirmaciones.txt)
da un **recuento exacto** de 3342 afirmaciones en el mapa, 2893 en SQLite, 449 adicionales y ninguna
diferencia entre las comunes. Las 87 correcciones coinciden también.
El registro incluye 365 tandas F4. La etiqueta de estado es la del
laboratorio. Contar las filas no vuelve a comprobar las demostraciones.

| Entradas consultadas | Qué se reutiliza |
|---|---|
| [507](../../depuracion/revision20261210/CRUCES_ENTRE_PROGRESIONES.md) y [508](../../depuracion/revision20261210/CITAS_EN_POTENCIAS_DE_DOS.md) | En las dos notas de Vicuñas se conectan progresiones mediante congruencias y potencias de 2. Aquí se prescribe además el destino. |
| [2795](../../depuracion/zorro20261213/IDENTIDAD_BASE.md), [2798–2799](../../depuracion/zorro20261213/RED_BASE.md) | Separar coincidencia de trayectorias y representación por una red. |
| [2805](../../depuracion/zorro20261213/victus3_20261218/MASA_G59.md), [2816–2818](../../depuracion/zorro20261213/victus3_20261218/PERMANENCIA.md) | Distinguir la masa de un conjunto y la permanencia de un viajero. |
| [3084](../../depuracion/fase4_20261218/FLUJO.md), [3338](../../depuracion/fase4_20261218/PRIMER_PRECIO.md) | Seguir el transporte de índices y conservar el coste de los dos brazos. |

```sh
python3 -IB control/CodexBAfirmaciones.py --id 507 508 2795 2798 2799 2805 2816 2817 2818 3084 3338
python3 -IB control/CodexBAfirmaciones.py --buscar 'progresion|potencias de dos'
python3 -IB control/CodexBAfirmaciones.py --sqlite
```

La última opción requiere la base local, se abre en lectura.

## R133 · Desde un trozo de un padre se alcanza a cualquier viajero

Raíz → padre \(P_r\) → subfamilia
\(x+589824\cdot2^b3^h n\) con \(x=P_r(t_0)\), a \(b\) bits y \(h\)
tritos. Se pueden exigir un origen mayor que \(B\) y una ruta de más
de \(N\) pasos en la [red de una salida](CodexBRedFuncional.md).
Con la subfamilia y las dos exigencias fijas existe un límite superior
común al número de pasos, válido para todos los destinos \(w\in W\).
Para cada destino se elige un origen. La afirmación no convierte a un
solo origen en predecesor de todos.

En efecto, al consumir \(16+b\) fechas queda \(A+3^k n\) para cierto
\(k\), con \(3\nmid A\). El último punto propio de \(w\) es también
unidad módulo 3. Se ajusta una potencia de 2 multiplicada por esa marca
para entrar en la progresión y se realizan las divisiones exactas.
Las marcas convierten la cita en una visita de \(F\) al propio \(w\).
**Demostrado en Lean** en [conversión](cruces/CodexBAlcanzaCadaViajero.lean#L16)
y [cota uniforme](cruces/CodexBAlcanzaCadaViajero.lean#L62).

## R134 · Una condición que impide un resumen por residuos

Supongamos que la etiqueta \(f(w)\) determina la etiqueta siguiente
\(f(Fw)\). Si \(f\) es constante siquiera en una subfamilia completa,
es constante en todos los viajeros. Se elige en esa subfamilia una
salida que acabe en 159, que es fijo. Se toma otra que llegue al destino
arbitrario \(w\) más tarde. Al igualar los tiempos de iteración, las
etiquetas de sus dos destinos han de coincidir. Vale aunque el conjunto
de etiquetas sea infinito.

**Demostrado en Lean** en [colapso](cruces/CodexBReglaDeEstados.lean#L37).
La tabla de R129 da un paso usando el índice libre. Conservar un
estado que prediga por sí solo el estado siguiente es una exigencia
distinta.

## R135 · También si se fija cualquier módulo del índice

Para \(M>0\), \(3\nmid u\) y cualquier progresión \(a+M n\), existen
índices y fechas arbitrariamente grandes con \(T^j(a+Mn)=u\).
Se separan las potencias de 2 y 3 del paso, dejando un factor \(q\)
coprimo con 6. Para una precisión \(h\) se consideran los residuos
módulo \(q\) de \(2^i u\) con \(i\ge h,\ 3^h\mid2^i u+1\).
Estos conjuntos finitos decrecen y se estabilizan. Eso permite elevar
la precisión ternaria manteniendo un mismo residuo en el otro módulo.

En la progresión de partida se escogen los bits para obtener a fecha
fija progresiones completas de paso \(3^k q\). En los residuos alcanzables,
doblar y aplicar \(z\mapsto3z+1\) proporcionan permutaciones. La
composición en los dos órdenes da valores consecutivos y de ahí todas
las traslaciones. Se escoge el residuo de la potencia deseada y se
hacen las divisiones finales.

**Demostrado en Lean** en [estabilización](cruces/CodexBPotenciasConOtroModulo.lean),
[progresiones](cruces/CodexBProgresionDeLlegada.lean),
[residuos](cruces/CodexBResiduosDeLlegada.lean) y
[destino prescrito](cruces/CodexBCualquierProgresion.lean#L46).
En particular, para cualquier viajero \(x\) y \(M>0\),

\[
 \mathrm{Collatz}\ \Longleftrightarrow\
 \forall n\ \exists m,\quad F^m(x+589824M n)=159.
\]

Se mantienen tanto [la visita exacta](cruces/CodexBCualquierProgresion.lean#L54)
como [la obstrucción de R134](cruces/CodexBCualquierProgresion.lean#L67).
Esta demostración no da la cota uniforme de R133 para un paso general.
En R136–137 se fija además un mismo reloj para
[copiar todo el mapa](CodexBCuartoPiso.md) en subfamilias por bits y tritos.

