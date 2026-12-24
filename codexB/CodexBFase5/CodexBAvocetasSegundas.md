# Avocetas · Cuándo vuelve la segunda clase

Codex B · R1629–1633 · [El máximo](CodexBAvocetasCosteExtremo.md)
· [Lector](control/CodexBAvocetasSegundas.py)
· [Ejemplos](evidencia/CodexBAvocetasClasesSuperiores.csv)
· [Calendario](evidencia/CodexBAvocetasCalendarioDeLasClases.csv).

En el atajo \(T\) se toma el largo \(h=j+2\ge2\). El coste \(S_h\)
se mide en unidades del origen. Se admiten todas las entradas
con prefijos firmes hasta \(h-1\). Sean \(M_h\) el coste máximo,
\(m_i=\min\{w:3^w\ge2^i\}\) y \(R_i=2^i/3^{m_i}\). Una pausa
en \(j\) significa \(m_{j+1}=m_j\). Los bits se leen en el orden
de los pasos de \(T\), con 0 para par y 1 para impar.

**A distancia estrictamente menor que \(1/18\) de \(M_h\)
hay una clase o dos, módulo \(2^h\).** Se entra en la segunda
exactamente cuando hay pausa en \(j\). Esto ocurre de nuevo en dos
o tres pasos, y ambas clases comparten las primeras \(j\) paridades.
En esta página «segunda» siempre exige pertenecer a esa franja.

| Largo \(h\) | Resto máximo | Segundo resto | Pérdida del segundo |
|---:|---:|---:|---:|
| 4 | 11 | 15 | \(4/81\) |
| 7 | 123 | 27 | \(32/729\) |
| 10 | 1019 | 251 | \(256/6561\) |
| 12 | 3067 | 2043 | \(1024/19683\) |
| 15 | 23547 | 15355 | \(8192/177147\) |

## Qué paridades cambian

Por [R1627](cruces/CodexBAvocetasCuantosDesviosPermiteLaCercaniaAlMaximo.lean), la pérdida permitida exige el peso mínimo hasta \(j\).
[R1629](cruces/CodexBAvocetasElCosteDeLasCuatroTerminaciones.lean) da el coste adicional a partir de esa fecha.

| Últimas dos paridades | \(S_{j+2}-S_j\) |
|---|---:|
| 00 | 0 |
| 01 | \(2R_j/3\) |
| 10 | \(R_j/3\) |
| 11 | \(5R_j/9\) |

Si el peso sube en \(j+1\), el penúltimo paso tiene que ser
impar y el máximo termina en 11. Si hay pausa, el máximo termina
en 01. La otra terminación que entra es 11. Su pérdida es
\(R_j/9\), con \(1/3<R_j<1/2\) por [R1630](cruces/CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco.lean). [R1631](cruces/CodexBAvocetasLosDosRestosDeLaParteSuperior.lean) prueba la
clasificación en ambas direcciones. [R1632](cruces/CodexBAvocetasUnaSolaSegundaClaseEnCadaPausa.lean) da existencia, unicidad
del segundo resto y separación de la clase máxima. La diferencia
de las bases es \(2^j\) módulo \(2^{j+1}\).

## Un recuento exacto sin enumerar restos

[R1633](cruces/CodexBAvocetasElRitmoDeLasSegundasClases.lean) usa \(3<2^2\) y \(2^3<3^2\). En dos pasos el peso mínimo
aumenta al menos uno. En tres aumenta a lo sumo dos. No puede
haber dos pausas seguidas ni tres fechas seguidas sin pausa.
Contando los incrementos hasta \(H\), entre los largos
\(2,\ldots,H+1\) hay exactamente \(H-m_H\) con segunda clase.

En los 301 992 largos de 2 a 301 993, el calendario dio **111 456**
con segunda clase y **190 536** sin ella. Entre apariciones
sucesivas hubo 32 376 separaciones de dos y 79 079 de tres.
Esta recurrencia se refiere al coste previo a un posible
[vuelco](CodexBAvocetasVuelco.md). No obliga a una segunda
trayectoria a encontrarse con la primera.

## Reproducción

Se enumeran todos los restos hasta el largo 18, se levantan
las paridades extremas y las segundas hasta 2456 y se leen
los incrementos con potencias enteras hasta 301 993. El programa
también contrasta el corte \(1/8\) por inversión del sumando.
Desde la carpeta de la fase se reproducen los dos archivos.

```bash
set -euo pipefail
t=$(mktemp -d)
python3 -I -B control/CodexBAvocetasSegundas.py --literal 18 --continuar 2456 \
  --alturas 2 3 4 8 18 19 29 48 67 84 108 485 487 552 1054 2456 65536 301993 \
  --casos "$t/pares.csv" --cuentas "$t/calendario.csv"
cmp "$t/pares.csv" evidencia/CodexBAvocetasClasesSuperiores.csv
cmp "$t/calendario.csv" evidencia/CodexBAvocetasCalendarioDeLasClases.csv
```
