# Avocetas · Todos los intervalos hasta 67 108 864 orígenes

Codex B · Cálculo externo de R1442–1483 · [Primeras visitas](CodexBAvocetasPrimerasVisitas.md)
· [Dos primeros](CodexBAvocetasLosDosPrimeros.md) · [Máximo global](CodexBAvocetasPuenteDeCierres.md).

Se usa el atajo \(T\) en enteros positivos y se continúa después del
uno. La [tabla por fecha](evidencia/CodexBAvocetasCierres.csv)
incluye todos los extremos \(2\le L\le2^{26}\).
Las [muestras por extremo](evidencia/CodexBAvocetasMuestrasDeCierres.csv)
permiten distinguir cuatro relojes.

| Extremo \(L\) | Primer cierre | Pérdida de toda la franja | Pérdida de todo \([2,L]\) | Última primera repetición |
|---:|---:|---:|---:|---:|
| 326 | 12 | 20 | 59 | 84 |
| 446 | 14 | 21 | 59 | 92 |
| 7 526 | 57 | 69 | 81 | 166 |
| 35 654 | 79 | 79 | 81 | 197 |
| 35 655 | 135 | 135 | 135 | 205 |
| 171 006 | 103 | 105 | 135 | 242 |
| 67 108 864 | 376 | 376 | 376 | 593 |

La franja de cada extremo se toma sobre
\((\lfloor2L/3\rfloor,L]\), también si \(L\) no tiene la forma
\(\lfloor(3M+1)/2\rfloor\). Todo origen inferior o igual al borde
de la franja da su primer paso dentro de la base. La pérdida
significa que algún origen menor llega en plazo al destino del
corte. El primer cierre es la primera fecha que no añade vértices.

## Dos formas de contar ganadores

En la tabla siguiente se restringe el recuento a \(2\le n\le 2^{26}\).
En \(V_d\) se admiten rivales hasta la fecha \(d\). En \(G_d\) el
rival puede llegar a cualquier hora al mismo destino \(T^d n\).
El \(L\) de la segunda columna es el máximo del barrido. Es también
el [máximo global](CodexBAvocetasPuenteDeCierres.md) hasta 96 inclusive.

| \(d\) | Mayor \(L\) cerrado | Ganadores \(V_d\) | Ganadores \(G_d\) | Primer ganador de ambas listas |
|---:|---:|---:|---:|---:|
| 12 | 326 | 2 359 296 | 1 140 904 | 27 |
| 57 | 7 526 | 78 167 | 37 702 | 27 |
| 80 | 35 654 | 23 168 | 11 185 | 703 |
| 81 | 35 654 | 21 475 | 10 378 | 35 655 |
| 96 | 35 654 | 10 537 | 5111 | 35 655 |
| 103 | 171 006 | 7 592 | 3 654 | 35 655 |
| 200 | 6 204 542 | 98 | 58 | 1 394 431 |
| 266 | 47 687 102 | 9 | 7 | 13 421 671 |
| 375 | 63 728 126 | 1 | 1 | 63 728 127 |
| 376 | 67 108 864 | 0 | 0 | fuera del barrido |

El 0 en los campos `minimo` y `primero_libre` indica lista vacía.
Hay coincidencia de los mínimos durante las 593 fechas positivas,
incluidas las fechas con las dos listas vacías. En el corte cero
los mínimos son 2 y 3, respectivamente. Por R1477, desde 1 hasta
375 se tiene \(P_d=F_d\) también sin acotar los orígenes. En efecto
el primer ganador está dentro y se comprobó que llega al ciclo de
1 y 2. Para \(d\ge376\) la tabla sólo da una cota inferior de ambos.

## Algoritmo

El [barrido](control/CodexBAvocetasCierres.cpp) comienza con el ciclo
de dos vértices. Al incorporar \(n\) se sigue su trayectoria hasta
el primer valor del grafo anterior. Esa fecha, `enlace`, cuenta los
vértices añadidos y decide cuándo se pierde frente al rival sin
plazo. Si no se ve el enlace dentro del tope, el programa se detiene
sin certificar el barrido. Así se comprueba la pertenencia de cada
nuevo origen a la cuenca del uno.

Para cada valor se guarda además la fecha más temprana desde todos
los orígenes incorporados. Se actualiza mientras \(n\) llegue antes.
Cuando una visita antigua ya llega a igual o menor fecha, el resto
del camino no puede mejorar ninguna fecha. Ese primer empate o
derrota da la columna `perdida` y el final de \(V_d(n)\).
El histograma de primeras visitas da el primer cierre sumando uno
a la última fecha ocupada. La longitud de la parte nueva más el
plazo de repetición del vértice de enlace da la primera repetición
de \(n\).

En total hay 106 761 410 vértices, un máximo de 237 318 849 425 546
y 101 693 276 mejoras de fechas anteriores. La suma de los plazos
de pérdida para \(n\ge2\) es 208 454 684. Con los dos vértices del
ciclo inicial se recupera la identidad
\(208\,454\,684+2=106\,761\,410+101\,693\,276\).
En la tabla por fecha, `hasta_cierre` y `hasta_franja` son máximos
acumulados de extremos, sin afirmar que todos los extremos menores
cumplan la misma condición.

## Contrastes y reproducción

El [control Python](control/CodexBAvocetasCierres.py) rehace los
2 499 primeros intervalos desde cero por capas simultáneas y coteja
tres repartos de memoria. Se contrastaron también los trece
[recintos](CodexBAvocetasRecintoFinito.md), el límite justo de 82
frente a 81 en \(L=239\) y el sanitizador de comportamiento
indefinido hasta 150 000. Al comparar con el [otro mapa](CodexBAvocetasFranja.md)
se cotejaron en 376 fechas la cantidad, el mínimo, la suma y el XOR
de los ganadores, ajustando el uno. Son controles agregados.
La prueba de coincidencia en ese rango se explica mediante los
[períodos](CodexBAvocetasPeriodosComprobados.md).

Desde el directorio de la fase, las dos primeras órdenes Python
verifican el contraste pequeño y las tablas guardadas. Las cuatro
últimas órdenes rehacen los barridos grandes.

```sh
zona=$(mktemp -d)
f=control/CodexBAvocetasCierres
e=evidencia/CodexBAvocetas
g++ -O3 -std=c++17 -Wall -Wextra -Wconversion -Wshadow "$f.cpp" -o "$zona/c"
python3 -I -B "$f.py" --ejecutable "$zona/c" --directo 2500 \
    --plazo 1024 --recintos "$e"Recintos.csv
python3 -I -B "$f.py" --tabla "$e"Cierres.csv --indices "$e"PrimerIndice.csv \
    --muestras "$e"MuestrasDeCierres.csv --limite 67108864
"$zona/c" 67108864 1024 4 fechas > "$zona/serie"
cmp "$zona/serie" "$e"Cierres.csv
"$zona/c" 67108864 1024 3 intervalos 2 3 5 6 14 26 41 107 167 239 326 \
    446 702 7526 35654 35655 171006 270270 1400000 13421670 63728126 \
    67108864 > "$zona/muestras"
cmp "$zona/muestras" "$e"MuestrasDeCierres.csv
```
