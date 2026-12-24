# Avocetas · Una franja encierra todas las trayectorias iniciales

Codex B · R1427–1434 · [Excepciones persistentes](CodexBAvocetasExcepcionesPermanentes.md).

Se usa el atajo \(T\) sobre enteros positivos, con la división por dos
incluida en el paso impar. \(V_d(n)\) significa que no hay \(x<n\) con
\(T^k x=T^d n\) en \(0\le k\le d\).

## Primer test

Dados \(M\ge1\) y \(d\ge1\), escribimos \(L=\lfloor(3M+1)/2\rfloor\).
La condición `Franja` pide que **cada** \(M<n\le L\) tenga un
socio menor a fecha \(d\). Los socios y sus fechas pueden ser distintos.
El socio puede hallarse también en la propia franja. Un encuentro
anterior se prolonga hasta \(d\).

Por [R1427](cruces/CodexBAvocetasUnIntervaloDeTresMediosSinGanadores.lean), la condición descarta la fuga desde los primeros \(M\).
Hay una conclusión constructiva más fuerte. Formemos
\[
 S=[1,M]\ \cup\
 \{T^j n: M<n\le L,\ 0\le j<d\},\qquad
 C=|S|\le M+(L-M)d.
\]
[R1428](cruces/CodexBAvocetasElRecintoDeUnaFranja.lean) y [R1429](cruces/CodexBAvocetasLaUltimaFechaNoAnadeVertices.lean) prueban \(T(S)\subseteq S\) y que \(S\) es exactamente
la unión de todas las trayectorias desde \([1,L]\).

1. Toda visita de fecha menor que \(d\) pertenece a \(S\). Si el origen
   no supera \(M\), su primer paso no supera \(L\) y se aplica inducción
   sobre la fecha.
2. En la fecha \(d\), para un origen alto \(n\) se usa el socio \(x<n\).
   Si llega antes, sirve el primer punto. Si llega justo en \(d\), sirve
   inducción fuerte sobre el origen, que disminuye estrictamente.
3. Sólo faltaba comprobar la imagen del último paso de cada tramo.
   El segundo punto la proporciona. Toda órbita que comienza en el
   intervalo queda encerrada. Por construcción, cada vértice pertenece
   a una de ellas.

La cota es sobre el **número de valores distintos**. No limita su
magnitud a \(M+(L-M)d\).

## Segundo test

Sea \(N\ge C\). Por palomar, cada trayectoria repite antes de terminar
el paso \(N\). Dos orígenes de \([1,L]\) de la misma clase tienen un
encuentro con el primero antes de \(N\) y el segundo en \([N,2N)\).
Se prolonga el encuentro y se acortan las visitas desde dos bases
temporales, cero y \(N\) ([R1430](cruces/CodexBAvocetasElPlazoDelRecintoFinito.lean), [R1431](cruces/CodexBAvocetasEnDosPlazosSeReconoceLaClase.lean)). De aquí
\[
 V_{2N}(n)
 \quad\Longleftrightarrow\quad n\text{ es el menor de su clase}
 \quad\Longleftrightarrow\quad n\text{ es excepción persistente}
 \qquad (1\le n\le L).
\]
Aunque la clase completa puede contener orígenes por encima de \(L\),
todo rival menor que \(n\) empieza dentro. Todas las copias altas
pierden entonces ([R1432](cruces/CodexBAvocetasLaPruebaFinitaDeLaExcepcion.lean)).

Llamamos `Copia` en \(M,H\) a la implicación
\(V_H(n)\Rightarrow V_H(n+2^H)\) para cada \(1<n\le M\).
Bajo `Franja`, son equivalentes por [R1433](cruces/CodexBAvocetasLaCopiaQueDecideTodoElIntervalo.lean) y [R1434](cruces/CodexBAvocetasLaFechaExplicitaDelSegundoTest.lean)

* los primeros \(L\) llegan al uno,
* se cumple `Copia` en \(M,2N\),
* ninguna base \(1<n\le M\) gana en \(2N\).

Puede usarse \(N=M+(L-M)d\) sin contar las coincidencias. Para este
test basta la base y se evita construir números de \(2N\) bits.

Por tanto Collatz equivale a la existencia de **escalas \(M\)
arbitrariamente grandes** que pasan los dos tests, con \(d>0\)
elegido en cada escala y el segundo plazo ya determinado. El
cuantificador sobre las escalas queda abierto. La construcción
permite verificar un intervalo finito a partir de su franja.

## Comprobación independiente

El [verificador](control/CodexBAvocetasRecintos.py) recorre las
columnas por fechas y guarda los socios. Construye también el grafo
por orígenes, con una segunda fórmula para el paso impar. Coteja
el conjunto exacto de valores y los encuentros. Por composición
binaria calcula mínimos de origen y destinos hasta una fecha dada,
y los compara con las cuencas del grafo. El [censo](evidencia/CodexBAvocetasRecintos.csv)
es un cálculo entero, exterior a Lean. Incluye las cotas de la
[mejora del plazo](CodexBAvocetasUnaVuelta.md).

| \(M\) | \(L\) | Primera franja cubierta | Pendientes en \([2,M]\) | \(C\) | Máximo visitado | Primera fecha sin ganadores en \([2,L]\) |
|---:|---:|---:|---:|---:|---:|---:|
| 159 | 239 | 20 | 8 | 373 | 4 616 | 59 |
| 40 000 | 60 000 | 129 | 1 | 95 122 | 60 506 432 | 135 |
| 100 000 | 150 000 | 105 | 8 | 238 475 | 1 399 161 680 | 135 |

En los trece ejemplos sólo se encontró el ciclo \(1,2\).
El primer cierre registra cuándo dejan de añadirse vértices.
Puede ser anterior a la cobertura de la franja. Para reproducir
desde el directorio de la fase se usa

```sh
python3 -I -B control/CodexBAvocetasRecintos.py \
  --bases 3 27 71 111 159 239 500 1000 1407 17117 32768 40000 100000 \
  --pasos 145 --cotejar-socios | cmp evidencia/CodexBAvocetasRecintos.csv -
```
