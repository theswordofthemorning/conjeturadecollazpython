# Avocetas · Dos tableros y sus bloques sin encuentros

Codex B · 23 y 24 de diciembre de 2026 · [Tablero binario](CodexBAvocetasParidad.md)
· [Tolerancia binaria](CodexBAvocetasHuecos.md)
· [Parejas ternarias](CodexBAvocetasParejasConErrores.md).

Se recorrieron las **231 582 132 260 columnas** de 59 tableros.
Se cuentan columnas con su nivel. Un mismo entero puede aparecer
en distintas ramas y niveles. Es un censo de los niveles indicados
por cálculo externo a Lean.

| Serie | Niveles | Columnas acumuladas | Columnas del último |
|---|---:|---:|---:|
| Binaria | 1 a 36 | 137 438 953 434 | 68 719 476 735 |
| Ternaria | 0 a 22 | 94 143 178 826 | 62 762 119 218 |

## Qué se cuenta

Usamos el atajo \(T\) en los positivos, con primera visita en
fecha cero. Cada rama tiene su propio reloj. El plazo de una pareja
es el menor \(q\) con una visita común en fechas a lo sumo \(q\).
El plazo de columna es el mayor entre los de sus dos parejas, con
el siguiente convenio para escogerlas.

* En base dos, \(D=2^d\), \(1\le i<D\), las ramas son \(i+pD\),
  \(0\le p<4\). Se toma el mejor de los tres repartos por parejas.
  Éste es el caso \(a=0,m=1\) de [R653](cruces/CodexBAvocetasCobertura.lean).
* En base tres, \(D=3^w\), \(1\le i\le2D\), las entradas son
  \(4(i+pD)-1\). Se fijan las parejas 01 y 23. Se sigue también
  por separado a la primera pareja de [R966](cruces/CodexBAvocetasDosParejasConTolerancia.lean).

Para una longitud \(l>0\), el plazo que garantiza un éxito en
cada tramo de \(l\) columnas es el máximo de los mínimos de esos
tramos. En [R653](cruces/CodexBAvocetasCobertura.lean) corresponde a \(L=l-1\). No se unen los bordes
del tablero. Para la tolerancia se cuentan columnas fallidas \(F\).
Se pide respectivamente \(F^5\le D^2\) por [R856](cruces/CodexBAvocetasElAmarreToleraHuecosExponenciales.lean) con \(L=0\) y
\(F^5\le D^4\) por [R966](cruces/CodexBAvocetasDosParejasConTolerancia.lean) con \(K=1\).

## Plazos del último nivel

| Cobertura o estadístico | Binario 36 | Ternario 22 |
|---|---:|---:|
| Todas las columnas | 799 | 819 |
| Primera columna con ese máximo | 13 199 633 223 | 43 896 858 026 |
| Cada 2 columnas | 762 | 778 |
| Cada 4 | 752 | 697 |
| Cada 16 | 611 | 484 |
| Cada 64 | 401 | 310 |
| Cada 1024 | 233 | 222 |
| Mediana | 190 | 223 |
| Percentil 99 | 325 | 358 |
| Plazo mínimo con tolerancia | 617 | 384 |
| Fallan en ese plazo | 20 879 | 244 650 705 |
| Fallan un paso antes | 22 143 | 251 305 958 |
| Racha más larga en ese plazo | 15 | 35 |

La primera pareja sola en ternario alcanza la tolerancia en 359
pasos, con 241 974 186 fallos frente a 251 614 396 un paso antes.
Las dos parejas juntas dan \(q=18w-12\) para \(17\le w\le22\).
Ya en \(w=16\) dan 277 frente a los 276 de esa fórmula. La
coincidencia de seis alturas es una observación acotada.
Cumplir los criterios de [R653](cruces/CodexBAvocetasCobertura.lean), [R856](cruces/CodexBAvocetasElAmarreToleraHuecosExponenciales.lean) o [R966](cruces/CodexBAvocetasDosParejasConTolerancia.lean) exigiría controlar
alturas arbitrariamente grandes.

## La racha de quince

Comienza en \(47\,892\,520\,586\). En sus quince columnas el
plazo es exactamente 632. Si se mantiene fija una rama \(p\),
sus quince orígenes se vuelven uno solo por primera vez en el
paso 34, con peso 18 en todos. Sus cuatro destinos son
\(1\,080\,016\,598\), \(2\,629\,698\,554\), \(4\,179\,380\,510\)
y \(5\,729\,062\,466\).

La regla afín da más. Con \(s=13\,532\,782\,218\),
para todo natural \(m\) y \(0\le j<15\),
\[
  T^{34}(s+j+2^{34}m)=305\,175\,620+3^{18}m.
\]
Basta verificar \(m=0\) y el peso para cada \(j\). En binario 36
las cuatro copias de este tramo, con primeras columnas
\(s+2^{34}t\), \(0\le t<4\), se obtienen con \(m=t+4p\).
El plazo es constante dentro de cada copia. Para \(t=0,1,2,3\)
los valores son, en ese orden, **169, 217, 632, 194**.
El desplazamiento conserva la fusión interior. Para el coste de
reunir las ramas aún importa lo que sucede con sus cuatro destinos.

En ternario 22 la racha comienza en \(25\,099\,410\,465\).
Sus 35 plazos valen 396. Los 35 orígenes de la cuarta rama
se vuelven \(18\,712\,790\) al paso 124. Las otras tres ramas
no muestran una fusión simultánea de toda la racha antes de que
alguno de sus miembros llegue a 2.

## Evidencia y controles

* [Serie](evidencia/CodexBAvocetasMapas.csv). `tolera` usa el
  recuento de columnas. `q16` es el plazo mínimo para tramos de
  16. `fallos_12`, por ejemplo, usa doce veces el mínimo entero
  \(b\) con \(2^b\ge D\). Los cuantiles usan la primera fecha
  cuya acumulada alcanza la proporción pedida.
* [Curvas](evidencia/CodexBAvocetasCurvas.csv). Para cada plazo,
  número de fallos, primera racha máxima y longitudes de fallo
  en ambos extremos. Una longitud cero deja el inicio vacío.
  `fallos_primera` sigue la pareja 01 en ambas bases.
* [Rachas](evidencia/CodexBAvocetasRachas.csv). La primera racha
  máxima al plazo de tolerancia en cada nivel. Una fila por rama.
  Se recalculan todas sus columnas, las vecinas si existen y la
  primera fusión de cada rama hasta la primera visita a 2.
* [Cálculo ampliado](evidencia/CodexBAvocetasPicos.csv). En 4491
  columnas un salto no cabía en 64 bits. Se repitieron íntegramente
  con 128 bits y se cotejaron con enteros de Python. El mayor pico
  de estas columnas es \(50\,270\,086\,612\,792\,993\,117\,994\).
  El registro se activa por el resultado de un salto y puede omitir
  picos intermedios que bajan antes de acabarlo.

El [programa C++](control/CodexBAvocetasMapas.cpp) exige llegar a
2. La primera cita se obtiene quitando la parte común de las dos
colas hasta 2. Continuar después no adelanta una cita, pues el único
antecedente positivo de 1 es 2. Los saltos de 12 pasos usan los 12
bits bajos y el peso. En el tramo final, una paridad y un destino
determinan a lo sumo un antecedente. Así se comparan hasta 64
paridades hacia atrás. El programa directo omite esa optimización.

El [lector](control/CodexBAvocetasMapas.py) junta 104 partes. En
cada corte de datos se compara la mejor racha de cada lado con la
que une sufijo y prefijo. Se comprueban totales, distribuciones,
extremos y 78 178 muestras literales repartidas entre los niveles.
Las demás columnas se calcularon con el programa C++. El [control
de partes](control/CodexBAvocetasPartes.py) compara las dos versiones
con particiones desiguales, agrupadas desde ambos lados. También
contrasta las rachas por ventanas en los tres casos con
todas las columnas guardadas. El [control
de ventanas](control/CodexBAvocetasMapasVentanas.py) contrasta los
testigos de los plazos de tolerancia con trayectorias literales.

## Reproducción

Desde la carpeta de la fase se puede hacer este control acotado.
Necesita g++ con OpenMP, Python 3.10 o posterior y NumPy.

```bash
set -euo pipefail
t=$(mktemp -d)
c=control/CodexBAvocetas
g++ -std=c++20 -O3 -Wall -Wextra -Werror -fopenmp "$c"Mapas.cpp -o "$t/mapas"
g++ -std=c++20 -O3 -Wall -Wextra -Werror -fopenmp -DMAPA_DIRECTO \
  "$c"Mapas.cpp -o "$t/directo"
python3 -I -B "$c"Partes.py "$t/mapas" "$t/directo"
```

El censo completo es costoso. Si se conservan las 104 partes
originales con sus registros, basta usar esa carpeta como `zona` y
pasar al último bloque. Para recrear las partes, los intervalos
de muestra en orden creciente de altura son los siguientes.
Se guardan muestras con \(i\equiv1\) módulo ese intervalo. La
elección sólo afecta al control literal y a su contador.

```bash
zona="$t/partes"
mkdir "$zona"
python3 -I -B - "$t/mapas" "$zona" <<'PY'
import subprocess
import sys
from pathlib import Path

pasos = {
    2: [1]*12 + [5, 11, 17, 35, 65, 131, 257, 515, 1025, 2051, 4097, 8195,
                 16385, 32771, 65537, 131075, 262145, 524291, 1048577, 2097155,
                 4194305, 8388611, 16777217, 33554435],
    3: [1]*7 + [5, 11, 23, 59, 173, 521, 1559, 4673, 14015, 42041, 126113,
                378341, 1135025, 3405065, 10215191, 30645569],
}
for base, lista in pasos.items():
    for h, intervalo in enumerate(lista, 1 if base == 2 else 0):
        n = 2**h - 1 if base == 2 else 2*3**h
        for i in range(1, n + 1, 2**32):
            j = min(n, i + 2**32 - 1)
            f = Path(sys.argv[2]) / f"{base}-{h}-{i}.txt"
            orden = (sys.argv[1], base, h, i, j, 4, intervalo, f)
            with f.with_suffix(".log").open("x") as registro:
                subprocess.run(list(map(str, orden)), check=True, stderr=registro)
PY
```

Para leer y reunir las partes, sin volver a recorrer el tablero,
basta disponer de Python. Se conservan en `evidencia` las cuatro
tablas de resultados.

```bash
set -euo pipefail
salida=$(mktemp -d)
python3 -I -B control/CodexBAvocetasMapas.py --carpeta "$zona" \
  --binaria 36 --ternaria 22 --salida "$salida"
python3 -I -B control/CodexBAvocetasMapasVentanas.py \
  --carpeta "$salida" --salida "$salida"
for nombre in Mapas Picos Curvas Rachas; do
  f=CodexBAvocetas$nombre.csv
  cmp "$salida/$f" "evidencia/$f"
done
```
