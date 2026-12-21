# Codex B · Quince tritos internos con las catorce cifras externas de F4-307

**Recuento exacto externo**. Raíz → 6800 padres \(x=r+589824t\)
→ subfamilias de 373 bits y \(b=0,\ldots,14\) tritos de t. El
atajo T divide en par y aplica \((3x+1)/2\) en impar, incluso
tras 1. La prueba buscada es reunión con un positivo menor
para todos los enteros admitidos, a fechas libres.

## 1. Resultado al mismo corte

Se conservan 23 como fecha de columnas en 6795 padres, 34 en los
cinco de peso 16 y la opción de 16 para los [50 padres con
aviso](../CodexBInicial/CodexBInicial.md). El tope interno de
[la cuenta de 14](../CodexBPrecision/CodexBTodos.md) sube a 15.
La diferencia en la regla ordinaria empieza en el impar 73.
Para los 50 se mantiene adicionalmente la opción de leer hasta
15 tritos en las fechas 16 a 33.

Nivel | Peor padre | Piso de cobertura | Media inferior garantizada | Superan la meta
---:|---:|---:|---:|---:
0 | 65535 | 99,999952819844 % | 99,999995699444 % | 6340
14 | 262143 | 99,999955676163 % | 99,999996209433 % | 6354

Pisos redondeados hacia abajo. [Resultados finales](CodexBQuince.txt)
y [quince niveles](CodexBUnion15.csv). Las 102000 entradas de la
regla ordinaria mejoran estrictamente frente a las correspondientes
de tope 14. Tras incorporar los avisos, siguen pendientes 446 padres
en el nivel 14. En 12 tritos ya hay 6352 sobre el objetivo.

Padre | Abiertas por mil millones a 14 | A 15
---:|---:|---:
65535 | 380,058143637 | 379,690214518
262143 | 443,667866395 | 443,238363401
327679 | 441,849896056 | 441,422201372
458751 | 442,902157808 | 442,473401123
524287 | 374,222546010 | 373,860268433

Las dos columnas comparan los topes internos con 14 tritos de t.
[Enteros exactos de los cinco](CodexBCinco15.csv), con la columna
anterior referida a F4-307. [Unión antes de la opción inicial](CodexBTodos15.txt).
Queda lejos el objetivo de menos de 100 partes por mil millones
en el peor padre.

## 2. Cuándo reservar una o dos cifras suplementarias

Se usa la [misma prueba de precio](../CodexBPrecision/CodexBPrecision.lean)
y saturación que [en el paso anterior](../CodexBPrecision/CodexBPrecision.md).
Siguen sirviendo los umbrales, pues la inversión consume a lo sumo
16 impares. La nueva compresión y los recuentos son externos a Lean.

**Vía normalizada**. En [CodexBQuince.cpp](CodexBQuince.cpp) se
guarda \(q=2^j Z\bmod 3^k\) para la imagen Z de fecha j.
Un paso par conserva q. El impar lo lleva a \(3q+2^j\).
Por encima de 13 tritos se distinguen una, tres o nueve posibilidades
de cada resto base. Se consideran todas las fechas a las que puede
alcanzarse el peso, incluso las tres de la prueba final.

* Cuando dos elevaciones difieren en un control con 14 o 15 tritos,
  se marca el resto para guardar al menos tres posibilidades.
* Si se distinguen elevaciones que coinciden módulo \(3^{14}\),
  se marcan nueve posibilidades.
* Si una lectura a 15 cifras en el peso siguiente distingue la
  última, se marcan sus preimágenes por el paso impar. Se examinan
  todas las fechas anteriores que permiten ese paso. Para esas
  preimágenes se necesitan por lo menos tres posibilidades.

En efecto, un paso impar elimina una cifra de la diferencia y dos
pasos impares eliminan ambas. Las marcas cubren también una espera
arbitraria de pares. Es suficiente marcar a toda fecha de cada peso
aunque la distinción sólo se produzca en una de ellas.

**Vía física**. [CodexBFisica15.cpp](CodexBFisica15.cpp) usa el resto
de Z y palabras inversas. Compara los tres contadores ya producidos
en cada elevación. Si las nueve se repiten con período tres, se
guardan tres, y si coinciden se guarda una. Lejos de los umbrales
se conoce previamente una cota del período a partir de los hijos.
El hijo par puede conservar las nueve versiones. El impar, al
multiplicar por tres, sólo necesita distinguir tres. En esta vía
se suman bloques de 32 bits y en la primera se suman bloques de 64.

## 3. Comprobaciones y repetición

Se cotejaron las dos tablas completas de 68 y del primer paso hasta
peso 69 y las [126 consultas largas](CodexBAltas15.txt).
A esas preguntas se llegó también repitiendo la recursión de
ganancias sin tabla. Las 99617 consultas cortas se resolvieron en
las dos coordenadas. Para el vecino se contaron supervivientes y
pérdidas por separado, comparando los 262144 resultados de 34.
También se contrastó la suma por prefijos con la de ternas.
[Huellas](CodexBHuellas.txt).

El [programa](CodexBRepetirQuince.sh) toma las carpetas locales
del [cálculo anterior](../CodexBInicial/CodexBInicial.md#repetición).
Para el control con las tablas ya generadas acepta su carpeta como
sexto argumento. En el HP las dos inversiones completas se ejecutaron
por separado. Los registros internos de la primera sumaban unos
16,8 GB en la fecha 240. Se usaron cinco hilos y 22 GiB disponibles
en el equipo. La repetición desde tablas se probó en otra carpeta.

```bash
b="$lab/codexB/CodexBQuince"
bash "$b/CodexBRepetirQuince.sh" "$lab" "$w/vecino" "$w/todos" "$w/inicio" "$w/quince"
```
