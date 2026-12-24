# Avocetas · Tres cortes de 36 bits para los dos relojes

Codex B · R1608–1611 · [Regla del salto](CodexBAvocetasSaltoDelCuadrado.md)
· [Control del cuadrado](control/CodexBAvocetasCuadrado.py)
· [Lado 108](evidencia/CodexBAvocetasCuadrado108.txt)
· [Lado 12](evidencia/CodexBAvocetasCuadrado12.txt).

Con el atajo \(T\), se limita el plazo propio a \(D\) y el del
socio a \(K\), ambos desde cero. A partir de los datos de esta
página se obtienen dos resultados distintos de
[acuerdo entre encuentro y pendiente](CodexBAvocetasPendientesDeLosDosRelojes.md).

* Para **todo \(n>1\)** y \(0\le D,K\le301\,993\), el encuentro con
  un menor en esos plazos tiene período \(2^D3^K\) desde \(n\).
  El mismo paso conserva también todas las esquinas de la ventana.
* Para **\(1<n\le68\,719\,476\,551\)** se obtiene acuerdo sin
  limitar \(D,K\). Por ello la [prueba de repetición desde el
  origen](CodexBAvocetasInicios.md) se reduce a los dos extremos
  de la lista en todo ese tramo.

Se trata del período de una respuesta al variar la entrada. No
se afirma un ciclo de la órbita. El primer resultado extiende a
dos plazos el [mapa de un reloj](CodexBAvocetasPeriodosComprobados.md).

## Qué se comprobó y dónde

[R1608](cruces/CodexBAvocetasLosBordesQuePermitenPasarDeUnaAlturaAOtra.lean) y [R1609](cruces/CodexBAvocetasLosDosLadosDelSaltoEnTrescientosMilPasos.lean) certifican en el núcleo de Lean las seis evaluaciones
siguientes del borde \(B_H\).

| \(H\) | \(B_H\) | Uso |
|---:|---:|---|
| 108 | 17 244 | Cuadrado inicial |
| 180 | 28 740 | Primer salto |
| 552 | 179 952 | Segundo salto |
| 2 456 | 18 753 197 | Para contrastar con cotas de demora |
| 301 993 | 27 960 625 891 | Último lado garantizado por este borde |
| 301 994 | 1 560 511 011 187 | Fuera del alcance de estos datos |

[R1610](cruces/CodexBAvocetasTresTramosDeFirmesBastanParaTrescientosMilPasos.lean) usa cuatro premisas finitas agrupadas en `Datos36`.
La primera es el acuerdo para \(2\le n\le17\,244\) en el
cuadrado inicial. Las otras tres proceden de la
[tabla de firmeza](evidencia/CodexBAvocetasFirmes36.csv) con
[dos verificadores independientes](CodexBAvocetasPeriodosComprobados.md#reproducción-del-mapa-de-36-bits).
El cero cruza al primer paso y el uno al segundo.

| \(H\) | Cruzan por debajo de | Resta del margen \(\lfloor H/3\rfloor\) | Siguiente cuadrado |
|---:|---:|---:|---:|
| 108 | 35 655 | 35 618 | 180 |
| 180 | 1 027 431 | 1 027 370 | 552 |
| 552 | \(2^{36}\) | 68 719 476 551 | 301 993 |

La segunda columna es un límite **excluido** de los orígenes que
cruzan en el plazo de la primera. La tercera da el último origen
incluido en el tramo sin límite de tiempo. Cada borde siguiente
cabe en el tramo correspondiente. [R1611](cruces/CodexBAvocetasElPeriodoDesdeLaPrimeraColumnaPositiva.lean) transporta las respuestas
entre dos orígenes que cumplen acuerdo y deduce el criterio de los
dos extremos. **Lean certifica las implicaciones.** Las cuatro
premisas se comprobaron por cálculo entero fuera de Lean.

## Cómo se cotejó el primer cuadrado

Para cada fecha propia \(d\), basta guardar el mínimo plazo rival
que permite un encuentro en alguna fecha propia hasta \(d\).
Si falta, se guarda \(H+1\). Comparar las dos sucesiones de mínimos
equivale a comparar los \((H+1)^2\) rectángulos. Una vez que ambas
llegan a cero siguen allí. Los **77 000** pares de origen y fecha
propia leídos resuelven así **204 864 083** combinaciones de origen
y plazos. Aparecen 538 listas distintas en el cuadrado de lado 108.

1. Por fecha exacta de llegada y destino se guardan el menor origen
   y, por separado, la mayor pendiente con desempate hacia el menor.
   [R1601](cruces/CodexBAvocetasCuantosRivalesExigeCompararPendientes.lean) permite cortar en \(\lfloor 2^d T^d n/3^{w_d(n)}\rfloor\)
   para cada comparación. El máximo necesario fue 17 245.
2. Por orden creciente de origen, una segunda lectura mantiene la
   primera fecha de cada destino de todos los menores. Para la otra
   pregunta traslada a \(n+6^H\) y a los posibles socios siguiendo
   [R1594](cruces/CodexBAvocetasSePuedeDeshacerCualquierTrasladoDeLaImagen.lean) y [R1595](cruces/CodexBAvocetasElEmpateSeTrasladaSinCambiarDeGanador.lean). Coteja directamente cruce y descenso en cada
   prefijo examinado. [R1379](cruces/CodexBAvocetasLosRivalesQuePuedenGanar.lean) permite cortar en \(n+\lfloor H/3\rfloor\)
   y [R1604](cruces/CodexBAvocetasQuitarElPrefijoQuePierdePendiente.lean) permite retirar a los rivales que ya cruzaron. Se exigen
   las mismas listas, origen por origen.
3. Para \(2\le n\le96\) se enumeran literalmente los rivales sin
   esos recortes de prefijos. También se probó un cuadro de lado 12,
   con una lista vacía en la ventana y cinco casos sin descenso en
   el plazo. Son controles de las fronteras del cálculo.

Desde la carpeta de la fase se pueden regenerar los informes y
guardar la lista de cada entrada con `--listas`.

```bash
set -euo pipefail
t=$(mktemp -d)
f=control/CodexBAvocetasCuadrado.py
python3 -I -B "$f" --lado 108 --control 96 --listas "$t/listas.csv" > "$t/a"
python3 -I -B "$f" --lado 12 --control 19 > "$t/b"
cmp "$t/a" evidencia/CodexBAvocetasCuadrado108.txt
cmp "$t/b" evidencia/CodexBAvocetasCuadrado12.txt
```
