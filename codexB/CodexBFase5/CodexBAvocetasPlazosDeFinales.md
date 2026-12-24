# Avocetas · Diez bits de final y un plazo de 149

Codex B · Comprobación de [R1765–1782](CodexBAvocetasTablasDeFinales.md)
· [Resumen](evidencia/CodexBAvocetasFinales.csv)
· [Intervalos](evidencia/CodexBAvocetasTablasDeFinales.csv)
· [Principios cortos](evidencia/CodexBAvocetasTablasIniciales.csv).

Con diez pasos de final y pérdida máxima de \(2/9\), **67 de los
1024 restos** pueden ser finales en algún largo. Los otros 957
quedan excluidos para siempre con ese presupuesto. Cada tabla de
la parte recurrente permite entre cinco y diez. Hay 21 tablas
distintas. Cualesquiera 149 largos consecutivos de esa parte
incluyen las 21. Para 148 hay fallos.

Se usa \(i\) para el largo del comienzo y \(h\) para el del final.
En cada fila se recorre el período binario completo de \(i+h\)
pasos del atajo. Se impone firmeza hasta \(i+h-1\). Cada entrada
es el resto de \(T^i z\bmod 2^h\), con un testigo \(z\) que puede
cambiar de una entrada a otra. Todas las pérdidas de esta ficha
se comparan con **igualdad incluida**.

| \(h\) | Pérdida | \(B\) usado | Tablas desde \(i=B\) | Cantidades | Unión | Menor plazo común |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | \(2/9\) | 4 | 7 | 3 a 5 | 6 | 27 |
| 8 | \(2/9\) | 12 | 17 | 5 a 8 | 44 | 149 |
| 10 | \(1/9\) | 16 | 10 | 1 a 2 | 13 | 27 |
| 10 | \(1/8\) | 16 | 14 | 2 a 4 | 26 | 27 |
| 10 | \(2/9\) | 16 | 21 | 5 a 10 | 67 | 149 |
| 10 | \(1/3\) | 16 | 47 | 15 a 27 | 149 | 1054 |
| 10 | \(1/2\) | 16 | 189 | 39 a 78 | 306 | 25 781 |
| 10 | 1 | 16 | 904 | 262 a 435 | 665 | 50 508 |

La unión incluye también los principios cortos por [R1781](cruces/CodexBAvocetasTodosLosAciertosDelPrincipioReaparecenJuntos.lean).
Las cantidades mínima y máxima y los plazos se refieren a los
largos \(i\ge B\). Un final imposible bajo el corte puede existir
con una pérdida mayor. Las cifras de las filas son cálculos con
enteros y fracciones, externos al núcleo de Lean.

## Una excepción inicial

Para \(h=3,\ \omega=2/9\), la tabla de \(i=0\) admite exactamente
los restos 3 y 7. La de \(i=1\) admite 1, 3 y 7. La pareja de
aciertos vuelve a estar incluida completa, pero la primera tabla
nunca se repite exactamente. Las filas de \(i=1,2,3\) ya pertenecen
a la lista recurrente de \(i\ge4\). Se ve en las máscaras
hexadecimales de los CSV. El bit \(y\) indica si entra \(y\),
empezando por la derecha en el bit cero. Aquí las dos primeras
máscaras son `88` y `8a`.

## Certificado del plazo

El [programa](control/CodexBAvocetasFinales.py) toma el menor \(B\)
con \(2^{B+h-1}\le3^B\). En cada intervalo de guía, calcula el
[principio óptimo](CodexBAvocetasFinalPrescrito.md) por final. Los
costes locales se expresan en unidades de \(3^{-(B+h)}\). Al
crecer la fase, una entrada deja de pertenecer a la tabla justo
después de sobrepasar su umbral. Las tablas idénticas en intervalos
adyacentes se juntan.

Para cada tabla se calcula el mayor cociente \(c/a\) de un
intervalo \((a,c]\) donde aparece. [R1714](cruces/CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque.lean) da el plazo para ese
intervalo. El máximo entre tablas de esos plazos da una cota
superior al plazo común. Las tablas que sólo ocupan un intervalo
dan una cota inferior. Si coinciden se tiene el valor exacto.

Para las tablas de varios intervalos que aún podrían decidir el
plazo, se parte de \((1/3,1]\). Se retiran todas las fases que
dan esa tabla y se propaga el resto por \(\theta\mapsto2\theta\)
hasta \(1/2\) inclusive y \(\theta\mapsto2\theta/3\) por encima.
Se repite hasta que no quede nada. Si queda un intervalo
no vacío, por [R1714](cruces/CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque.lean) se alcanza desde alguna fase real y se
certifica que ese plazo todavía falla. Se hace también este
control directo cuando la cota común es a lo sumo 160.

## Reproducción

El ensayo literal recorre todos los orígenes de los períodos hasta
18 pasos, contrastando óptimo, unicidad y pesos para cada final.
Para finales de hasta seis pasos se ensayan además todos los
restos del tramo libre en cada intervalo de guía. Por otro camino
se vuelve a calcular el óptimo desde la fecha cero hasta \(i=B+144\).
Se comprueban separadamente las tablas de \(i<B\).

```bash
set -euo pipefail
t=$(mktemp -d)
python3 -I -B control/CodexBAvocetasFinales.py \
  --finales 10 --anchos 0 1/9 1/8 2/9 1/3 1/2 1 \
  --enteros 18 --libres 6 --fechas 144 --directo 160 --salida "$t"
e=evidencia/CodexBAvocetas
cmp "$t/finales.csv" "$e"Finales.csv
cmp "$t/intervalos.csv" "$e"TablasDeFinales.csv
cmp "$t/tempranas.csv" "$e"TablasIniciales.csv
```
