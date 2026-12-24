# Avocetas · Los récords sí bastan con una franja distinta

Codex B · R1342–1345 · [El árbol](CodexBAvocetasArbolDeRecords.md)
· [La pareja fija anterior](CodexBAvocetasUnaPareja.md).

Sea \(D=2^d\), \(U_d=(d+1)D\). Se itera \(T(x)=x/2\) en pares y
\(T(x)=(3x+1)/2\) en impares sin detenerse en 1. Escribimos \(x\sim z\)
cuando \(T^jx=T^kz\) para algunas fechas independientes \(j,k\ge0\).
En cada altura \(d\), una fila por récord \((w,y)\) del piso exige
\[
          y+3^w(b+1)\sim y+3^wb
          \qquad (b\ge1,\quad d\le b\le2d+2).
\]
Se incluye el récord de la raíz \((0,0)\) en altura cero. Desde \(d=1\)
cada fila tiene \(d+3\) comparaciones de vecinos.

**Equivalencia exacta.** Las filas de alturas \(0,\ldots,d-1\)
se cumplen si y sólo si **todos** los positivos \(x<U_d\) llegan
a 1. En particular, Collatz equivale a que se cumplan todas las filas
de todos los récords ([R1345](cruces/CodexBAvocetasCollatzSoloConLasFilasDeLosRecords.lean)).

Esto da un uso de los récords distinto de leer los últimos tritos de
una salida. Cambian las parejas consultadas. La equivalencia deja
abierto exigir exclusivamente las dos ramas de coeficientes 2 y 3
en los récords.

## Demostración

Un \(n>1\) de la franja \(U_d\le n<U_{d+1}\) se escribe de manera
única \(n=i+D(b+1)\) con \(0\le i<D\) y el intervalo de \(b\)
de la fórmula ([R1342](cruces/CodexBAvocetasLaFranjaQueCorrespondeACadaAltura.lean)). En particular, \(b+1>w\) para el peso
\(w\) de las primeras \(d\) entradas desde \(i\).

* Si todos los positivos menores que \(U_{d+1}\) llegan a 1,
  también lo hacen \(n\) y \(n-D\). Sus salidas al corte son los dos
  lados de la fórmula por la identidad afín. Luego se cumple
  la fila de cada récord ([R1343](cruces/CodexBAvocetasLaFilaDeUnRecord.lean)).
* Supongamos cubiertos los positivos inferiores a \(U_d\) y
  consideremos el primer entero de la franja que no llega a 1.
  El 1 queda descartado. Ningún positivo menor puede alcanzar
  \(T^dn\) en hasta \(d\) pasos, pues compartirían clase. El cero
  tampoco lo alcanza. [R1341](CodexBAvocetasArbolDeRecords.md)
  implica que \(i\) es la copia elegida de un récord. Su fila
  implica \(n\sim n-D\), contradicción con la elección de \(n\)
  ([R1344](cruces/CodexBAvocetasCuandoElRecordBastaParaElIntervalo.lean)).

Se parte de \(U_0=1\) y se aplica inducción. El resultado habla de
reuniones a plazo libre. En una altura hay finitas comparaciones,
pero hace falta encontrar sus fechas o una demostración común.
El árbol permite generar los candidatos del paso siguiente con sólo
dos extensiones por nodo.
