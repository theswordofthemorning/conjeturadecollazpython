# Avocetas · Un techo explícito para cada franja y tamaño de origen

Codex B · R1747–1749 · [Dos bits](CodexBAvocetasCiclosYDosBits.md)
· [Grados](CodexBAvocetasGrado.md)
· [Límite anterior](CodexBAvocetasOrigenesPequenos.md)
· [Últimos largos](evidencia/CodexBAvocetasUltimasClases.csv).

Sea \(h=d+2\) en el atajo, \(y>1\) entero y \(w_i(y)\ge m_i\)
para todo \(0\le i<h\). El sumando en unidades del origen es
\(S_h(y)=2^hT^h y/3^{w_h(y)}-y\). Sea \(M_h\) su máximo
sin límite de origen bajo las mismas condiciones de peso.
Escribimos \(\Delta=M_h-S_h(y)\).

**Para cualesquiera enteros \(k\ge1,\ D\ge8k+2\),**
\[
 y\le2^D,\quad 9\Delta\le k
 \quad\Longrightarrow\quad h\le k(2D+6)+1 .
\]
Se puede subir \(D\) para cubrir los tamaños pequeños. La
desigualdad vale para cada \(D\) permitido. El argumento prescinde
de los censos de orígenes y no exige una fecha de copia de la guía.

## Precio de un intervalo

Sea \(e_i=1\) si \(w_i(y)>m_i\) y cero si hay igualdad. El
[gasto](CodexBAvocetasDosConjuntos.md) en el paso \(i\) es
\(g_i=e_{i+1}(2-m_{i+1}+m_i)\).
Si \(V=\sum_{i<d}g_i>0\), [R1669](cruces/CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores.lean) da \(V<18\Delta\).

[R1747](cruces/CodexBAvocetasDesplazarUnaFichaHastaElCierreDelExceso.lean) pasa a \(c_i=g_i+e_i-e_{i+1}\). Es entero no negativo.
Vale al menos uno si hay exceso en algún extremo de la arista.
En efecto, para salir de la igualdad hacia un exceso la guía tiene
que pausar. La suma de los \(c_i\) hasta \(d-1\) es \(V-e_d\).

Póngase \(N=k(2L+2)\). Si \(N\le d\) y \(3y+N+2\le2^L\), se
aplica [R1746](cruces/CodexBAvocetasDosVecesLaLongitudBinariaSinHipotesisDeAcuerdo.lean) al prefijo de \(N+1\) posiciones. En cada bloque
de \(2L+2\) aristas, las que parten de índices relativos pares
cubren las primeras \(2L+2\) posiciones. Las impares cubren las
últimas \(2L+2\). Cada grupo paga al menos una unidad aunque
el mismo exceso sirva para ambos. Así [R1748](cruces/CodexBAvocetasLasParejasParesYLasImparesCobranPorSeparado.lean) da \(V\ge2k\).
De ahí \(9\Delta>k\). Con \(L=D+2\), el margen \(2^D\) alcanza
para \(N+2\) por la cota de [R1740](cruces/CodexBAvocetasOrigenesExponencialmenteGrandesEnUnaSucesionDeLargos.lean). Esto prueba [R1749](cruces/CodexBAvocetasElOrigenDeTodaClaseConPocosCambiosCreceExponencialmente.lean).

## Del límite a los últimos largos

Para un origen entre 2 y \(2^D\) se da el mayor \(h\ge2\)
que cumple las condiciones, admitiendo distintos orígenes para
distintos largos. Las tres columnas cuentan pasos del atajo.

| \(D\) | \(\Delta\le1/9\) | \(\Delta<1/8\) | \(\Delta\le2/9\) |
|---:|---:|---:|---:|
| 18 | 20 | 20 | 22 |
| 44 | 47 | 48 | 51 |
| 256 | 258 | 261 | 264 |

Con \(D=44\) y \(\Delta\le2/9\), \(1\,485\,685\,283\,835\)
sirve a los 51 pasos. Entre 52 y 189 el menor origen admisible
es \(40\,496\,336\,362\,491>2^{44}\). Por encima de 189 rige el
teorema. El largo 51 no es el primer cruce de ese testigo. Su
primer índice con \(3^{w_i}<2^i\) es 53.

El [control](control/CodexBAvocetasPequenos.py) compara dos
recorridos con enteros hasta \(h=1037\). El primero alza el origen
un bit a la vez, calcula \(S_h\) con la visita y poda por la
pérdida parcial de [R1638](cruces/CodexBAvocetasElPrimerDesvioCuestaMasQueLosSiguientes.lean). El segundo construye las palabras de
gasto \(V\le3\) hasta \(d\), prueba los dos últimos dígitos y
recupera el resto a partir del sumando por la fórmula afín.
También se recorren literalmente todos los restos hasta \(h=18\).
Para cada clase se usa su menor representante mayor que uno.

La [tabla por largo](evidencia/CodexBAvocetasMinimosPorLargo.csv)
da la cantidad total de clases módulo \(2^h\) y su menor origen.
La columna `clases_en_ultima` de la tabla de cierres usa esa
misma cuenta sin recortar al tamaño del origen. En cambio, para
hallar el último largo se exige que el mínimo sí quepa. Se
comprueba cada testigo por su órbita. La finitud se refiere al
presupuesto fijado y deja abiertos los desvíos de coste creciente.

```bash
set -euo pipefail
t=$(mktemp -d)
python3 -I -B control/CodexBAvocetasPequenos.py \
  --bits 18 20 24 26 32 36 40 44 48 52 56 60 64 72 80 88 96 104 \
  112 120 128 144 160 176 192 208 224 240 256 --literal 18 --salida "$t"
cmp "$t/minimos.csv" evidencia/CodexBAvocetasMinimosPorLargo.csv
cmp "$t/cierres.csv" evidencia/CodexBAvocetasUltimasClases.csv
```
