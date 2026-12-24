# Avocetas · Recuento de los últimos cruces

Codex B · [La lista](CodexBAvocetasFinalesFinitos.md)
· [El filtro ternario](CodexBAvocetasFichaDelRival.md)
· [CSV por largo](evidencia/CodexBAvocetasUltimosCruces.csv).

Se cuentan ternas \((r,b,D)\) de `Ficha E 131` en [R2028](cruces/CodexBAvocetasUnaListaFinitaDeFinalesParaTodasLasReunionesOrdenadas.lean), con su
intervalo completo de fases. Una terna representa todos los traslados
\(b+t2^r\). La última columna descarta \(3\mid D\) por [R2036](cruces/CodexBAvocetasLaListaSePuedeRecortarAntesDeBuscarLasEntradas.lean).

| \(E\) | Fichas | Rango de \(r\) | Rango de \(D\) | Con \(3\nmid D\) |
|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 | 1 |
| 1 | 8 | 2–8 | 5–15 | 5 |
| 2 | 24 | 4–12 | 23–73 | 14 |
| 3 | 84 | 5–25 | 85–531 | 50 |
| 4 | 1 009 | 7–76 | 319–4 897 | 666 |
| 5 | 3 449 | 8–88 | 1 085–17 147 | 2 264 |
| 6 | 13 084 | 10–131 | 3 767–80 989 | 8 777 |

Son recuentos exactos externos a Lean. Los rangos indican los extremos.
Para \(E=6\) hay 712 parejas \((r,b)\) y 9 006 valores distintos de
\(D\) antes del filtro. El menor se da en \((10,1019,3767)\) con
fase \([1,256/243)\). Ninguno de estos datos asegura que se pueda
llegar desde una distancia de cuatro módulo seis.

## Dos recorridos independientes

1. [Últimos cruces](control/CodexBAvocetasUltimosCruces.py) parte
   de la reunión y deshace la visita de ambos lados conservando
   \(q,D\), el intervalo y la expresión afín de la guía. En la primera
   subida inversa a \(q=3^{E+1}\) resuelve el resto binario por
   inversión del coeficiente impar. Comprueba la ficha paso a paso.
2. [Preimágenes](control/CodexBAvocetasContrastePorPreimagenes.py)
   recorre los intervalos de fase de la guía en \([1,2)\).
   Con \(f_i=\lfloor i\log_3 2\rfloor\), los pesos son
   \(f_i+[\,\beta<2^i/3^{f_i}\,]\). Se elige cada bit de la guía
   por la paridad pedida. Desde el destino de cada uno de los 5 520
   perfiles \((r,b)\) se enumeran sus preimágenes naturales con el
   peso requerido. El paso impar inverso sólo existe en resto dos
   módulo tres. Una visita múltiplo de tres impide todo paso impar
   anterior. Se compara el conjunto completo de ternas y extremos
   racionales con el primer archivo.

```sh
python3 -I -B control/CodexBAvocetasUltimosCruces.py --excesos 0 1 2 3 4 5 6 --pasos 131 --salida /tmp/cruces.csv --lista /tmp/lista.csv
cmp /tmp/cruces.csv evidencia/CodexBAvocetasUltimosCruces.csv
python3 -I -B control/CodexBAvocetasContrastePorPreimagenes.py --excesos 0 1 2 3 4 5 6 --pasos 131 --lista /tmp/lista.csv
```
