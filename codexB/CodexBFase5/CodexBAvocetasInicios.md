# Avocetas · Qué orígenes inician su progresión de copias

Codex B · R1598–1601 · [Prueba original](CodexBAvocetasPruebaDeRepeticion.md)
· [Control](control/CodexBAvocetasInicios.py)
· [Cuentas](evidencia/CodexBAvocetasInicios.csv)
· [Los 25 del borde](evidencia/CodexBAvocetasBordeDeLosInicios.csv).

Para el atajo \(T\) y \(2\le n\le 67\,108\,864\), se pregunta si
existe \(A>0\) tal que **todas las listas completas de los orígenes
\(n+Aq\), \(q\ge0\), sean iguales a la de \(n\)**. La lista guarda
los [pares de plazos mínimos](CodexBAvocetasDosPlazos.md) ante socios
menores, con ambos relojes admitiendo cero.

Se encontraron **42 908 819 inicios entre 67 108 863 orígenes**
(63,9391 %). En el mismo censo todos tuvieron algún descenso.
La repetición exacta del diagrama mide otra propiedad.

| Primera fecha propia que permite un encuentro | Orígenes | Inician una progresión |
|---|---:|---:|
| 0 | 31 451 660 | 31 451 660 |
| 1, origen múltiplo de tres | 11 457 159 | 11 457 159 |
| 1, otro origen | 6 854 904 | 0 |
| Posterior a 1 | 17 345 140 | 0 |

La tabla se refiere a iniciar en el origen observado. Como muestran
[dos de los ocho ejemplos](CodexBAvocetasOchoListas.md), la misma
lista puede llenar una progresión que empiece en otra base.

## Una prueba sin construir copias gigantes

Dada la lista completa \(I\) de \(n>0\), sea \([0,D]\times[0,K]\)
cualquier rectángulo que la contenga. Iniciar una progresión de
copias es equivalente al cumplimiento de estos dos requisitos.

1. Se cumplen los [dos extremos](CodexBAvocetasPruebaDeRepeticion.md)
   de [R1566](cruces/CodexBAvocetasDosExtremosDeUnaListaQueSeRepite.lean). Debe haber descenso y un encuentro a fecha propia 0
   o a fecha propia 1 con \(3\mid n\).
2. Hay acuerdo entre el encuentro real y la
   [ventaja por pendiente](CodexBAvocetasPendientesDeLosDosRelojes.md)
   en todos los subrectángulos del elegido.

Si hay progresión, tomando un índice suficientemente grande y
múltiplo de \(2^D3^K\), la copia tiene las respuestas reales de
\(n\) y las respuestas por pendiente de \(n\). En la copia ambas
coinciden por [R1593](cruces/CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo.lean). Esto demuestra incluso el segundo requisito
para cualquier rectángulo ([R1599](cruces/CodexBAvocetasLoQueUnaListaDebeConservarAlSubir.lean)).

Recíprocamente, basta un paso múltiplo de \(2^D3^K\) y de 3 tan
grande que desde la primera copia se supere el borde de
\(H=\max(D,K)\). Los extremos se conservan, las respuestas por
pendientes también y todas las esquinas quedan dentro ([R1598](cruces/CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular.lean) y
[R1600](cruces/CodexBAvocetasUnaPruebaDeRepeticionEnElPropioOrigen.lean)). Si \(n\) ya está por encima del borde, basta el primer
requisito. En ese caso con \(K>0\) sirve el propio \(2^D3^K\).

## Cómo se contrastaron los datos

El [censo de listas](CodexBAvocetasCensoDeEsquinas.md) da el primer
y último origen con cada lista e incluye el primer descenso.
La [lectura de enlaces](CodexBAvocetasEstadosMedidos.md) da, por
otra vía, el primer reloj propio de cada origen. Se cotejaron los
histogramas de todas las fechas y los extremos de cada lista.

Para poder tocar el borde, la primera aparición de la lista debe
estar en él o por debajo. En las listas que comienzan en 0 o 1
basta revisar \(n\le2320\). Se reconstruyeron por iteración directa
de todos los menores y se encontraron 25 inicios pendientes.
Cada uno se comprobó de tres maneras.

* Lista real por visitas hasta repetición.
* Lista por pendientes. Para el destino \(T^d n\), [R1601](cruces/CodexBAvocetasCuantosRivalesExigeCompararPendientes.lean) acota
  todo rival que pueda ganar por
  \(x\le\lfloor 2^d T^d n/3^{w_d(n)}\rfloor\). Se conserva la
  mayor pendiente por destino y fecha con desempate a favor del
  origen menor.
* Traslado real de cada candidato a la copia \(n+6^H\). Se
  construye el socio trasladado con su peso y se itera desde
  ese socio para comprobar que el destino coincide. Se comprueba
  que el socio sea menor en la nueva escala. Por [R1594](cruces/CodexBAvocetasSePuedeDeshacerCualquierTrasladoDeLaImagen.lean) y [R1595](cruces/CodexBAvocetasElEmpateSeTrasladaSinCambiarDeGanador.lean)
  la cota anterior alcanza para buscar las victorias trasladadas
  por encima del borde. Para estos casos se puede comprobar
  directamente que \(n+6^H>B_H\).

Las tres listas coincidieron en los 25 casos. Son cálculos con
enteros ajenos al núcleo de Lean. No se presupone que todo origen
futuro pase la prueba.

## Reproducción desde la fase 5

El directorio temporal guarda las horas en formato nativo de 16 bits.
Los censos completos requieren más memoria que los resúmenes.

```bash
set -euo pipefail
t=$(mktemp -d)
g++ -O3 -std=c++17 control/CodexBAvocetasFrentes.cpp -o "$t/frentes"
g++ -O3 -std=c++17 control/CodexBAvocetasEnlaces.cpp -o "$t/enlaces"
"$t/frentes" 67108864 1024 6 resumen >"$t/frentes.csv"
"$t/enlaces" 67108864 1024 16 >"$t/fechas.bin"
python3 -I -B control/CodexBAvocetasInicios.py \
  --fechas "$t/fechas.bin" --frentes "$t/frentes.csv" --plazo 1024 \
  --extremos 4096 65536 1048576 4194304 16777216 67108864 \
  --resumen "$t/inicios.csv" --casos "$t/casos.csv"
cmp "$t/inicios.csv" evidencia/CodexBAvocetasInicios.csv
cmp "$t/casos.csv" evidencia/CodexBAvocetasBordeDeLosInicios.csv
```
