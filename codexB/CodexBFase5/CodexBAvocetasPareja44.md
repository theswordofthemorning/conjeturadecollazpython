# Avocetas · Qué se repite en la última pareja de 44 bits

Codex B · R1693–1695 · [Serie final](CodexBAvocetasFinal44.md)
· [Regla general](CodexBAvocetasCrucesEnLaCola.md)
· [Fechas](evidencia/CodexBAvocetasCalendario44.csv)
· [Ejemplos](evidencia/CodexBAvocetasCopias44.csv).

Las dos últimas entradas del mapa son la copia \(t=804\,438\,989\)
de estas dos progresiones, para todo entero \(t\ge0\).
\[
 X(t)=9455+16384t,\qquad Y(t)=11967+20736t.
\]
[R1693](cruces/CodexBAvocetasLaProgresionQueContieneLaUltimaPareja.lean) prueba en el atajo que \(81X(t)+33=64Y(t)\), \(1<X(t)<Y(t)\)
y que siempre se reúnen
\[
 T^{14}X(t)=T^8Y(t)=102242+177147t.
\]
Los dos prefijos son firmes, con 11 y 7 pasos impares, respectivamente.
La razón entre pendientes es \(81/64\). Así, el mayor de la pareja
ya tiene un socio menor a plazos **8 y 14**. Su primer descenso
puede tardar arbitrariamente más.

## El calendario

Tras la reunión se quieren \(h\ge1\) pasos comunes hasta los
primeros cruces. Las fechas de esos cruces serían \(14+h\) y \(8+h\).
Con \(m_j=\lceil j\log_3 2\rceil\) la condición exacta es
\[
 h\ge3,\qquad m_{14+h}-m_{7+h}=5.
\]
En Lean se usa \(i=h-1\). [R1694](cruces/CodexBAvocetasDosPesosDecidenElCalendarioDeLosDosUltimosFirmes.lean) aplica la [regla de los dos
mínimos](CodexBAvocetasCrucesEnLaCola.md). El peso mínimo gana
cuatro o cinco en siete pasos porque \(3^4<2^7<3^5\).
Cada largo permitido se realiza en una progresión de parámetros
de paso \(2^h\). En ella basta omitir como máximo los primeros
\(14+h\) parámetros para asegurar también los dos primeros
descensos en el mismo destino.

Los primeros largos son \(4,7,10,12,13,15,18,21,23,26,\ldots\).
El hueco máximo es tres. Para \(h=674\), el peso pasa de 430
a 435. La pareja observada da las fechas 688 y 682 con el mismo
destino menor. Si se elige cualquier otro parámetro cuyo segundo
origen tenga primer cruce 682, el primer origen cruzará en 688.

| \(h\) | Un parámetro | \(X\) | \(Y\) | Reunión |
|---:|---:|---:|---:|---:|
| 4 | 10 | 173 295 | 219 327 | 1 873 712 |
| 7 | 51 | 845 039 | 1 069 503 | 9 136 739 |
| 10 | 631 | 10 347 759 | 13 096 383 | 111 881 999 |
| 674 | 804 438 989 | 13 179 928 405 231 | 16 680 846 887 871 | 142 503 953 686 625 |

## Catorce pesos bastan

Sea \(a\ge2\) el primer índice en la convención \(i=h-1\).
Para contar las fechas permitidas en \([a,a+n)\) se escribe
\(B(a)=\sum_{s=0}^{6}m_{8+a+s}\).
[R1695](cruces/CodexBAvocetasCatorcePesosBastanParaContarUnIntervaloDeFechas.lean) prueba que el número \(C\) cumple \(C+4n+B(a)=B(a+n)\).
La suma telescópica cuenta las ganancias de cinco. Por tanto
\(C/n\) tiende a \(7\log_3 2-4\), alrededor del 41,65 %.
Esta consecuencia escrita describe fechas. Para contar parámetros
en una misma fecha se necesita además la multiplicidad de las
palabras, que varía mucho con \(h\).

Entre \(h=1\) y 674 hay 280 fechas posibles. Hasta 2456 hay 1022.
El [control](control/CodexBAvocetasPareja44.py) cuenta las palabras
de cola por su peso y excluye las que ya cruzaron. El recuento
`simultaneos` en cada fila usa como denominador \(2^h\) parámetros
equiprobables. Se coteja con las órbitas de los primeros 65 536
parámetros para \(h\le16\). Aparte verifica el caso del mapa y
construye ejemplos con unos seguidos de ceros. Su parámetro a
674 pasos puede ser muy distinto del encontrado en el mapa.

```bash
set -euo pipefail
t=$(mktemp -d)
e=evidencia/CodexBAvocetas
python3 -I -B control/CodexBAvocetasPareja44.py --hasta 2456 --literal 16 \
  --muestras 18 20 21 24 30 33 34 49 64 81 96 128 160 256 512 673 674 675 \
  676 688 1024 1054 2048 --salida "$t/par"
cmp "$t/par/fechas.csv" "$e"Calendario44.csv
cmp "$t/par/ejemplos.csv" "$e"Copias44.csv
```
