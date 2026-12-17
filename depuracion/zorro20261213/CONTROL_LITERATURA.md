# Ratón, Leonas, Cigarras y Vicuñas · Cuánto pesan los mínimos anteriores

16 de diciembre de 2026 · C148, B139 y A138 · [Cruces](cruce_literatura_20261216.jsonl) · [Evidencia](evidencia_literatura.txt) · [Contraste con la literatura](CONTRASTE_FASE_TRES.md)

**El 81,62 % de los izquierdos de la mitad nueva que quedan fuera de la base corresponde a mínimos de franjas anteriores.** En cinco fechas entran en la base el 30,87 % de esos lados y el 29,58 % de los asociados a mínimos nuevos. Es una comparación descriptiva entre las dos poblaciones.

En T positivo, paso par x/2 e impar (3x+1)/2, prolongado tras 1, tomar L=2^(h+1), H=⌊6h/5⌋ y x=9k+2, L/2≤k<L. Se vota una vez por cada x. V denota el menor código elegido de su componente en [Red(L,H)](RED_HUELLAS.md). V=0 significa pertenencia a la componente de 1. Se conserva cada x al añadir cinco fechas sin cambiar L. Las mitades de diferentes h son disjuntas.

| h | H | Fuera de base | 0<V<L | V≥L | Entran en la base desde 0<V<L | Entran desde V≥L | Máximo B(h) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 13 | 15 | 119 | 94 | 25 | 40 | 3 | 15 |
| 14 | 16 | 217 | 176 | 41 | 59 | 20 | 7 |
| 15 | 18 | 348 | 274 | 74 | 74 | 23 | 12 |
| 16 | 19 | 706 | 587 | 119 | 187 | 36 | 20 |
| 17 | 20 | 1 330 | 1 050 | 280 | 350 | 98 | 36 |
| 18 | 21 | 2 587 | 2 107 | 480 | 740 | 131 | 34 |
| 19 | 22 | 4 859 | 3 946 | 913 | 1 234 | 277 | 67 |
| 20 | 24 | 8 383 | 6 888 | 1 495 | 2 263 | 421 | 135 |
| 21 | 25 | 15 231 | 12 448 | 2 783 | 3 565 | 828 | 88 |
| **Total** | | **33 780** | **27 570** | **6 210** | **8 512** | **1 837** | |

B(h) es el máximo de la [masa nueva por componente de mínimo positivo](MASA_LIMITE.md), medida sólo entre los izquierdos de esa mitad. En h=21 es 88. Los 184 del [corte anterior](CONTROL_PERSISTENCIA.md) cuentan una franja más ancha. Las 10 349 entradas corresponden al 30,64 % de los 33 780 lados fuera de la base. El [98,9910 %](CONTROL_TRANSICION.md) usa como denominador los 41 429 **mínimos nuevos que descendieron**, con un voto por mínimo de cualquiera de los dos lados. Si se retiran las 40 445 entradas en la base quedan 566 bajadas de franja entre 984 descensos, el 57,52 %.

## Tres comprobaciones de alcance

* Sobre los 4 186 112 izquierdos hay 11 483 reuniones equilibradas de x con x−648 en h pasos, el 0,2743 %. Los 3 083 mínimos nuevos izquierdos están todos entre los fallos de este par. En los 138 194 mínimos nuevos de ambos lados se comprobó la ausencia de igualdad simultánea hasta H, el visitante menor que alcanza el origen en un paso, los dos pisos físicos y los filtros de pesos. No se asigna a los elegidos una probabilidad de Haar sin condicionar.
* Para 1 911 008 izquierdos hay alguna imagen con 16Tʲx≥9L+2 después de H y hasta alcanzar 1. El resto, 2 275 104, conecta con la base por el criterio de techo. Los 33 780 que siguen fuera están entre los excesos. En h=21, los excesos son 910 191 y quedan fuera 15 231. El techo uniforme basta para conectar y deja sin detectar muchos enlaces de la red.
* El ensayo de llegada a 1 sólo comprueba un testigo en los datos. El segundo programa verifica la llegada en menos de 4096 pasos para cada izquierdo de estas franjas. Las pruebas de conexión y la [deducción condicional](MASA_LIMITE.md) permiten otras órbitas. Las alturas disponibles tampoco garantizan tasas de crecimiento.

## Reproducción

Desde esta carpeta usar R y G como dos directorios temporales absolutos. Si se conservan las salidas de [transición](CONTROL_TRANSICION.md) y [sincronía](CONTROL_SINCRONIA.md), omitir las tres primeras órdenes. El archivo de cruce de salida debe ser nuevo.

    sh medir_transicion.sh "$R" 13 21
    sh contrastar_transicion.sh "$R" 13 21
    sh medir_sincronia.sh "$G" 13 21
    python3 -B control_literatura.py --base "$R" --grupos "$G" --cruce "$G/cruces" --alturas 13 14 15 16 17 18 19 20 21 > "$G/conteos"
    cmp "$G/cruces" cruce_literatura_20261216.jsonl
    g++ -std=c++17 -O3 -Wall -Wextra -Wconversion -Werror -Wpedantic contraste_literatura.cpp -o "$G/contraste"
    "$G/contraste" "$R" 13 21 > "$G/segundo"
    tail -n +2 "$G/conteos" | cut -d' ' -f1,6-12 | diff -u - "$G/segundo"
    lean --version
    lean -j1 TransferenciaMasa.lean

Lean requiere los módulos [RedSinPlazo](RedSinPlazo.lean) y [PisoMinimo](PisoMinimo.lean) con sus dependencias compiladas en LEAN_PATH. [Python](control_literatura.py) recorre los x reales, comprueba la fecha H+1 guardada fuera de la base y contrasta las agrupaciones con los dos inventarios. [C++](contraste_literatura.cpp) recorre los residuos consecutivos r y r+648 para el par, calcula los picos de los x reales sin memoización y suma la masa por componente a partir del mínimo bruto. El residuo cero se usa sólo para el cálculo algebraico del par. Los programas comparten el mapa de unión de sumideros y el inventario de partida. El contraste no vuelve a construir ambas redes.

En los tres cruces se anota H como plazo inicial. En «pares» la fórmula cuenta los fallos al paso h y la copa los mínimos nuevos izquierdos. En «techo» se cruzan los excesos después de H y quedar fuera a H. En «masa» se restringe a los que quedan fuera y se cruzan V≥L y la entrada en la base hasta H+5.
