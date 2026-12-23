# El primer nivel ternario que permite simplificar un padre

Codex B · 21 de diciembre de 2026 · [Cadena](CodexBCadenaAguda.md) · [Forma reducida](CodexBPizarra.md) · [Inicio](README.md)

## Una recta puede ganar todas las filas

Fijar \(r\) entre los 6800 padres y cualquier \(x=r+589824t\).
Dejar cero bits adicionales y tomar h tritos. El viajero y sus posibles
compañeros son
\[
 X(n)=x+589824\cdot3^h n,\qquad Y(n)=y+Bn,\quad y\ge0,\ B>0.
\]
Los coeficientes son enteros. Pedimos un plazo finito común para que
\(X(n)\) y \(Y(n)\) se encuentren para cada \(n\ge0\). Los dos
relojes pueden variar con n. Una recta mejora a X si \(Y(n)<X(n)\)
en **alguna** fila.

Tomar c en la [tabla](CodexBCadenaAguda.md) para \(j=16\) y sea
\(h_0=\Delta-2\). El veredicto completo hasta el primer nivel es
el siguiente.

* Para \(h<h_0\), ninguna recta mejora a X. X ya minimiza el paso y
  el inicio.
* Para \(h=h_0\), las únicas dos posibilidades son que X siga siendo
  mínima o que haya **una sola** recta que mejore a X. En ese caso
  mejora todas las filas. Su inicio es el único z de la cadena y su
  paso vale \(2^{16+c+\Delta}\). Los dos viajeros se juntan en las
  fechas fijas \(16\) y \(16+c+\Delta\) del atajo T.
* En particular, todo \(X(n)\) que tenga esa recta queda descartado
  como mínimo individual de su clase y como menor contraejemplo.

Nada obliga a que un viajero sin esa recta sea el mínimo individual.
Una subfamilia más fina o un plazo sin cota común cambian la pregunta.

**Demostrado en Lean.** [Separación entre pasos](cruces/CodexBPrimerTrito.lean) ·
[Unicidad, mejora y descarte](cruces/CodexBSocioUnico.lean).
La clave es que la [forma reducida](CodexBPizarra.md) agota las opciones
incluso para dos relojes variables con plazo común. Al invertir con un
trito menos, la pendiente todavía es demasiado grande. Al alcanzar
\(h_0\), gastar un solo par más también la haría demasiado grande.

## Cómo se localizan las subfamilias

Para la fecha \(j\) y el coste c, tomar todos los u que llegan a
\(T^j r\) en \(j+c+2\) pasos con \(w_j(r)+2\) impares. Para cada u
resolver una sola congruencia
\[
 u+1+2^{18+c}t\equiv0\pmod {3^{h_0}}.
\]
Hay un resto por u. Son disjuntos por la unicidad del origen. Al
añadir q al exponente se obtiene exactamente el resto donde la cadena
alcanza al menos q inversas impares adicionales. Cada eslabón exige
un trito más. También se puede prefijar cualquier número k de bits
sustituyendo \(t=b+2^k n\). En ese caso se describe la visita al
sitio j, sin imponer que sea el primer nivel útil para el nuevo
paso binario. La longitud es finita para todo viajero individual y
no tiene cota común en la progresión.

**Demostrado en Lean.** [Congruencias y existencia con cualquier ancho binario](cruces/CodexBTritosCadena.lean).
La correspondencia con la mejora de una recta en el primer nivel
ternario se aplica en la fecha 16 y con cero bits.

## Cruce con las cifras de diciembre

**Recuento exacto.** A fecha 16 se clasifica cada padre por el primer
nivel y el número de restos de t que permiten la mejora allí.

| Tritos h₀ | Módulo de t | Restos favorables | Padres |
|---:|---:|---:|---:|
| 2 | 9 | 1 | 2720 |
| 4 | 81 | 1 | 4000 |
| 4 | 81 | 2 | 76 |
| 5 | 243 | 1 | 2 |
| 7 | 2187 | 1 | 2 |

Las dos primeras columnas de información por padre, profundidad inicial
y número de restos a esa profundidad, coinciden en los 6800 casos con
[el registro de F4-76](../../depuracion/fase4_20261218/evidencia/76.csv).
Ese trabajo ya contabilizaba las retiradas directas. La comparación
actual muestra que **no faltaba ninguna otra recta entera con plazo
común en el primer nivel**. No se ha añadido cobertura a la fase 4.

[Control independiente](control/CodexBGruposPadres.py) ·
[Recuento y ejemplos](evidencia/CodexBGruposPadres.txt).

