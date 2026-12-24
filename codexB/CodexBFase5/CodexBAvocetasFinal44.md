# Avocetas · Los últimos once del mapa de 44 bits

Codex B · R1680–1683 · 24 de diciembre de 2026 · [Serie completa](evidencia/CodexBAvocetasFirmes44.csv)
· [Testigos](evidencia/CodexBAvocetasFinal44.csv)
· [Cruces entre ellos](evidencia/CodexBAvocetasEncuentros44.csv)
· [Dos relojes](CodexBAvocetasVentanasConExcepciones.md).

Para \(0\le n<2^{44}\) llamamos cruce al primer \(j\) con
\(3^{w_j(n)}<2^j\), donde \(w_j\) cuenta los impares antes de la
fecha \(j\) del atajo \(T\). Un origen es firme hasta \(d\) si su
primer cruce es posterior a \(d\). El cero cruza al primer paso.

**El último cruce se da en el paso 688.** Los dos programas de
[firmeza](CodexBAvocetasPeriodosComprobados.md#cómo-se-comprueba-la-firmeza)
parten el trabajo de forma distinta. Coincidieron en la cantidad y el
primer origen de cada una de las 55 filas. Una recurrencia por pesos
comprueba independientemente la primera cantidad. En las filas sin
firmes se deja vacío el primer origen.

| Hasta qué paso | Firmes | Menor |
|---:|---:|---:|
| 44 | 83 401 400 116 | 27 |
| 560 | 36 | 2 081 751 768 559 |
| 572 | 24 | 2 081 751 768 559 |
| 584 | 11 | 2 081 751 768 559 |
| 596 | 5 | 2 081 751 768 559 |
| 608 a 680 cada doce pasos | 2 | 13 179 928 405 231 |
| 692 | 0 | |

## Qué queda al leer las entradas una a una

A 584 pasos cada parte de la lectura por saldo tiene a lo sumo un
superviviente. Se extrajeron sus once mínimos. El
[control literal](control/CodexBAvocetasFinal44.py) vuelve a calcular
todo el trayecto de cada uno con enteros. Once testigos diferentes,
firmes a 584, agotan la cuenta de ambos programas. A partir de ahí
se comprueban los totales y mínimos de todos los bloques restantes
y el paso individual exacto. En cada uno de los once orígenes coinciden
primer cruce y primer descenso estricto.

La relación que se contó es compartir una visita antes o al cruzar.
Se permiten índices distintos en las dos órbitas. En estos datos
aparecen grupos de 4, 4, 2 y 1. Dentro de cada grupo de cuatro
se dan los seis encuentros. Los dos últimos orígenes comparten
**674 pasos desde su primera reunión hasta el cruce**.

| Origen | Fecha de reunión | Peso entonces | Cruce | Peso al cruzar |
|---:|---:|---:|---:|---:|
| 13 179 928 405 231 | 14 | 11 | 688 | 434 |
| 16 680 846 887 871 | 8 | 7 | 682 | 430 |

Se reúnen en 142 503 953 686 625 y ambos cruzan al llegar a
12 075 373 777 289. Las dos particiones aíslan cada uno en una
parte distinta desde la altura 608. El primer número apareció en
las partes 108 y 122, el segundo en las partes 83 y 90, respectivamente
por restos y por saldo. Tener el mismo destino al cruzar es una
observación de esta pareja.

## Qué permite certificar

La fila de 692 da la premisa `Censo 44 692` de [R1660](cruces/CodexBAvocetasDelCensoDeCuarentaYCuatroALosDosRelojes.lean) y [R1679](cruces/CodexBAvocetasDeLosDosConjuntosALaPeriodicidadEnDosRelojes.lean).
Basta usarla tal cual para el tramo \(N=2^{44}-1-\lfloor692/3\rfloor
=17\,592\,186\,044\,185\). El máximo individual de 688 suma un
origen más. El [informe de un reloj](evidencia/CodexBAvocetasPeriodo44.txt)
usa el criterio de tercios. Se explican por separado los
[bordes más ajustados](CodexBAvocetasSaltosDelMapa.md).
La enumeración de los dos programas y la reconstrucción literal
son evidencia de cálculo exacto fuera de Lean.

## Qué se verificó también en Lean

[R1680](cruces/CodexBAvocetasLeerElPrimerCruceYLaVisitaEnUnSoloRecorrido.lean) recorre el atajo desde el
origen conservando el valor, el peso y la firmeza de todos los prefijos
anteriores. [R1681](cruces/CodexBAvocetasLosDosCrucesFinalesDelMapaDeCuarentaYCuatro.lean) certifica las dos
últimas trayectorias. [R1682](cruces/CodexBAvocetasLosOnceTestigosDeLaFilaQuinientosOchentaYCuatro.lean) verifica
por entero los once primeros cruces y que los destinos son menores.

Para este mapa basta ahora una sola premisa de cálculo fuera de Lean.
La cantidad de entradas firmes hasta el paso 584 es **a lo sumo
once**. [R1683](cruces/CodexBAvocetasUnaSolaCuentaExternaParaElTramoDeCuarentaYCuatroBits.lean) deduce la igualdad
de la fila con los once testigos y el cruce hasta el paso 688.
La insuficiencia de 687 pasos está certificada sin premisas de censo.
Con los cuatro controles de 36 bits se obtiene el tramo hasta
17 592 186 044 186 y el cuadrado de lado 8 006 262.
La [pareja de los dos últimos](CodexBAvocetasPareja44.md)
pertenece a una familia con un calendario exacto de cruces.

## Reproducción

Desde la carpeta de la fase. Esta comprobación corta lee sólo la
tabla y los once testigos. La exhaustividad depende del barrido.

```bash
set -euo pipefail
t=$(mktemp -d)
e=evidencia/CodexBAvocetas
lector=(python3 -I -B control/CodexBAvocetasFinal44.py \
  --tabla "$e"Firmes44.csv --altura 584)
"${lector[@]}" --origenes "$e"Final44.csv > "$t/cola.csv"
"${lector[@]}" --origenes "$t/cola.csv" --encuentros > "$t/pares.csv"
cmp "$t/cola.csv" "$e"Final44.csv
cmp "$t/pares.csv" "$e"Encuentros44.csv
```

El barrido completo es costoso. Se puede conservar cada parte tras
terminar su programa. El número 120 reserva hasta 1484 pasos y la
salida de cada parte termina cuando no queda ningún origen.

```bash
set -euo pipefail
t=$(mktemp -d)
e=evidencia/CodexBAvocetas
f=control/CodexBAvocetasFirmesPorBloques
g=control/CodexBAvocetasFirmesPorSaldo
mkdir "$t/a" "$t/b"
g++ -O3 -std=c++17 "$f.cpp" -o "$t/restos"
g++ -O3 -std=c++17 "$g.cpp" -o "$t/saldo"
python3 -I -B "$f.py" --bits 44 --bloques 120 --umbrales > "$t/umbrales"
for i in $(seq 0 127); do
  "$t/restos" 44 12 120 "$t/umbrales" "$i" 128 > "$t/a/$i.csv"
  "$t/saldo" 44 120 "$i" 128 > "$t/b/$i.csv"
done
python3 -I -B "$f.py" --bits 44 --bloques 120 --partes 128 \
  --carpeta "$t/a" --contraste "$t/b" > "$t/f44.csv"
cmp "$t/f44.csv" "$e"Firmes44.csv
python3 -I -B control/CodexBAvocetasFinal44.py --tabla "$t/f44.csv" \
  --altura 584 --carpeta "$t/b" --partes 128 > "$t/cola.csv"
cmp "$t/cola.csv" "$e"Final44.csv
python3 -I -B control/CodexBAvocetasPeriodoDelSocio.py \
  --tabla "$e"PrimerIndice.csv --limite 67108864 \
  --ampliar "$e"Firmes36.csv --ampliar "$t/f44.csv" > "$t/periodo.txt"
cmp "$t/periodo.txt" "$e"Periodo44.txt
```
