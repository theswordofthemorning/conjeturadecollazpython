# Avocetas · Esquinas observadas hasta 67 108 864

Codex B · Cómputo independiente de [R1533](cruces/CodexBAvocetasLasEsquinasDeLosDosPlazos.lean)–[R1536](cruces/CodexBAvocetasElDescensoYLaHoraDelPrimerSocio.lean) · [Definiciones](CodexBAvocetasDosPlazos.md)
· [Resumen de 20 bits](evidencia/CodexBAvocetasAnchuras20.csv)
· [Resumen de 26 bits](evidencia/CodexBAvocetasAnchuras26.csv).

Se tomaron los orígenes \(2\le n\le2^{26}\), con igual peso cada uno.
Se admiten encuentros con \(x<n\) a tiempos independientes del
atajo \(T\), incluido cero. Se agruparon los orígenes por su lista
completa de esquinas \((d,k)\), sin conservar la identidad del socio.
El ancho es la cantidad de esquinas. La altura máxima de los dos
relojes es otra medida.

| Ancho | Orígenes | Listas distintas | Listas vistas una sola vez | Primer origen |
|---:|---:|---:|---:|---:|
| 1 | 32 787 774 | 146 | 15 | 3 |
| 2 | 33 524 416 | 19 609 | 8108 | 2 |
| 3 | 769 062 | 55 276 | 34 025 | 91 |
| 4 | 27 006 | 16 261 | 13 553 | 991 |
| 5 | 597 | 578 | 563 | 61 287 |
| 6 | 8 | 8 | 8 | 12 852 703 |

En total, **91 878 diagramas distintos**. El récord de seis se
vio en [ocho orígenes](evidencia/CodexBAvocetasSeisEsquinas.csv).
En el primero las esquinas fueron
\((0,9),(7,5),(12,4),(64,2),(68,1),(118,0)\). Hasta \(2^{20}\)
el mayor ancho había sido cinco. Ninguno de estos máximos observados
acota lo que puede pasar al aumentar el intervalo.

El primer cuadrado con reunión se adelantó al primer fallo del
test de destino exacto \(V_d\) en 13 241 535 orígenes. El mayor
adelanto fue de 302 pasos, en \(n=64\,040\,575\). En el conjunto
completo tanto el máximo de la primera fecha de reunión del origen
con rival sin plazo, como el del primer cuadrado, el del primer
descenso y el del lado mínimo para contener todas las esquinas
valieron 376.

## Método

El [barrido](control/CodexBAvocetasFrentes.cpp) mantiene para cada
valor la fecha más temprana en que lo visita algún origen anterior.
Al seguir al nuevo origen se anota una esquina cada vez que esa
fecha baja estrictamente. Al llegar a un número menor el reloj
rival marca cero. En ese punto todas las esquinas están decididas.
Si el descenso faltase en el plazo de seguridad el programa daría
error. La actualización de las visitas puede terminar en cuanto
otra visita anterior sea de fecha menor o igual a la actual, pues
domina también la continuación.

El [control](control/CodexBAvocetasFrentes.py) siguió literalmente
cada camino hasta su primera repetición en 4095 orígenes y obtuvo
las esquinas por comparación de todos los pares. Coincidieron las
227 listas distintas y las filas individuales con tres particiones
de la memoria. Hasta \(2^{20}\) se contrastó una segunda compilación
con UBSan. Una ejecución con tope 18 dio error antes de emitir el
resumen. En \(2^{26}\) se cotejaron las 594 cuentas por fecha de
\(G_d\) con el [censo de cierres](CodexBAvocetasCensoDeCierres.md).

## Reproducción desde la fase 5

```bash
set -euo pipefail
t=$(mktemp -d)
g++ -O3 -std=c++17 -Wall -Wextra -Wconversion -Wshadow \
  control/CodexBAvocetasFrentes.cpp -o "$t/frentes"
p=control/CodexBAvocetasFrentes.py
python3 -I -B "$p" --ejecutable "$t/frentes" --plazo 1024 --directo 4096
"$t/frentes" 1048576 1024 4 resumen >"$t/base"
python3 -I -B "$p" --datos "$t/base" --limite 1048576 --salida "$t/20"
"$t/frentes" 67108864 1024 6 resumen >"$t/grande"
python3 -I -B "$p" --datos "$t/grande" --limite 67108864 \
  --cierres evidencia/CodexBAvocetasCierres.csv --salida "$t/26"
cmp "$t/20" evidencia/CodexBAvocetasAnchuras20.csv
cmp "$t/26" evidencia/CodexBAvocetasAnchuras26.csv
awk -F, 'NR==1 || split($9,a," ")==6' "$t/grande" |
  cmp - evidencia/CodexBAvocetasSeisEsquinas.csv
```
