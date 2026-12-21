# Codex B · Qué puede repetirse cuando se conserva el hijo que mantiene al entero

[Pregunta de Omar](../../papers/fase4_20261220/PATRONES.md) ·
[Precios de F4-256](../../depuracion/fase4_20261218/lean/PrecioLibre.lean) ·
[Resultados formales](CodexBEtiquetas.lean) · [Axiomas](CodexBLean.txt)

**Dos nodos distintos sin pase directo pueden tener a lo sumo una
rama infinita común que conserve simultáneamente el bit del parámetro
local y la paridad de la trayectoria.** En particular, cuando quedan
dos ramas infinitas, la repetición exacta de un subárbol con las dos
etiquetas obliga a que sea el mismo nodo. Se permiten fechas y
precisiones ternarias diferentes.

Ejemplo finito dentro de un mismo padre. Raíz → 212383 →
\(t=35+128q\) y \(t=60+128q\), siete bits bajo el padre.
Desde la fecha 23 ambas subfamilias dan **las mismas cinco paridades
y distinta sexta para todo q**. Es una coincidencia completa hasta
esa profundidad. A continuación se explica también el caso de 28.

## Dos comprobaciones bastan para todas las continuaciones

Usar el atajo T de la fase 4. Sea un nodo
\(x+2^j3^u q\) con \(x>0\). Para la lectura de bits de t, sin
tritos adicionales, \(u=2,\ j=16+K,\ x=r+589824a\) y
\(t=a+2^Kq\), con \(0\le a<2^K\). Así la próxima etiqueta q par
conserva al entero a. Tras fijar además tritos la etiqueta se
entiende en el parámetro local de la progresión elegida.

**Demostrado en Lean**, `afin`, `dosPruebas`, `todas`.
Sean \(W=w_j(x), Z=T^jx, G=3^{W+u}\). A la fecha j se llega a
\(Z+Gq\). Dos enteros tienen iguales las n próximas paridades si
y sólo si coinciden módulo \(2^n\). Por tanto son equivalentes

* que coincidan las n próximas paridades para todo q,
* que coincidan en \(q=0\) y en \(q=1\),
* que coincidan las parejas \((Z,G)\bmod 2^n\).

Esto compara las aplicaciones completas, antes de descartar ramas.
No presupone que el filtro deje pasar a q=0 o a q=1.

## Rigidez en dos ramas

**Demostrado en Lean**, `pendienteMod`, `identifica`, `rigidez` y
`ramas`. Si dos valores de q difieren en \(2^i\) por un impar y se
dan las dos coincidencias de longitud \(i+n\), al restar se obtiene
\(2^n\mid G-G'\). Para n suficientemente grande se sigue \(G=G'\)
y después \(Z=Z'\). Se admite que los dos valores de q cambien con n.
Así dos ramas infinitas que divergen en el bit i dan las hipótesis
del lema en todos los cortes, incluso si ninguna representa un natural.

Entonces \(W+u=W'+u'\). Si uno de los dos pasos \(2^j3^u\) es
menor, su origen da un pase directo de precio estricto hacia el otro
en el destino común. En efecto, el peso del visitante cabe en el
presupuesto y el cociente de precios es el cociente de pasos.
En caso de empate coinciden j y u, y el menor origen da el pase si
son distintos. La ausencia de pase directo en ambos fuerza igualdad
de los tres datos \(j,u,x\). La definición de pase usada es la de
[PrecioLibre](../../depuracion/fase4_20261218/lean/PrecioLibre.lean).
El precio estricto puede dejar excepciones iniciales al traducirlo
a encuentros de enteros pequeños.

**Consecuencia escrita**. En el [árbol común de F4-265](../../depuracion/fase4_20261218/ARBOL_COMUN.md),
cada nodo se prolonga con dos ramas infinitas y está sin pase directo
a la precisión estudiada. Se puede usar la versión de precisión fija
y el parámetro local de ese árbol. Por tanto, a profundidad k hay
tantos tipos de subárboles con las dos etiquetas como nodos, de orden
\(2^{H_2(\log_3 2)k}(k+1)^{-3/2}\), usando el recuento de esa ficha.
Quedan posibles las semejanzas que olviden alguna etiqueta, trasladen
el parámetro o conserven sólo cantidades. En particular se pueden
seguir agrupando las consultas de cobertura de Astra.

## Cuánto dura el parecido en los cortes actuales

**Recuento exacto externo por dos vías**. Se toman los 97399 prefijos
con saldo de la fecha 23 y los 112928 de la fecha 34 del
[cálculo con precisión 14](../CodexBPrecision/CodexBTodos.md).
Para cada prefijo binario y cada uno de sus cinco padres se toma el
representante \(x=r+589824a\) indicado arriba. Se mide el árbol de
continuaciones completas en esas posiciones, antes de cruzar las
columnas. Tener saldo en esta lista no certifica ausencia de todo
pase directo. La comparación finita vale sin esa hipótesis.

Grupo | Corte | Nodos | Primer n que los distingue a todos
---|---:|---:|---:
0 · padre 212383 | 23 | 32 | 6
1 · los 6795 padres | 23 | 486995 | 29
2 · padre 262143 | 34 | 112928 | 24
3 · los cinco de peso 16 | 34 | 564640 | 29
4 · unión | ambos | 1051635 | 29

A 28 bits la unión tiene 1051572 aplicaciones distintas.
[Las 200 cuentas](CodexBGrupos.csv) coinciden al comparar
[las rutas físicas para q=0,1](CodexBDos.cpp) y al reducir
[los coeficientes obtenidos por saltos de once](CodexBAfin.py).
En el primer programa \(x+9\cdot 2^j<2^{39}\) y hay a lo sumo
74 pasos, cada uno a lo sumo el doble. Bastan los 128 bits usados.

**Demostrado en Lean**, `ejemplos`. Cada fila exhibe para **todo q**
la igualdad de las primeras n paridades tras el corte y la diferencia
de la siguiente. El [archivo de testigos](CodexBPares.txt) da los
dos enteros iniciales de q=0.

Corte | Padre y t | Padre y t | n
---:|---|---|---:
23 | 212383, \(35+128q\) | 212383, \(60+128q\) | 5
23 | 413119, \(48+128q\) | 81147, \(19+128q\) | 28
34 | 262143, \(249406+2^{18}q\) | 262143, \(129878+2^{18}q\) | 23
34 | 524287, \(50658+2^{18}q\) | 262143, \(238936+2^{18}q\) | 28

La diferencia de llegadas de la segunda fila es \(3\cdot2^{28}\)
y las dos pendientes son \(3^{20}\). La separación ocurre en el
mismo sitio de la lectura para todos los parámetros. Esta prueba
no obliga al representante mínimo a ser retirado.

## Reproducción local

Tras [el cruce de los padres](../CodexBPrecision/CodexBTodos.md#repetición),
el [control formal](CodexBFormal.py) se puede ejecutar aparte.
El [recuento](CodexBRepetir.sh) verifica también las
[huellas de las entradas](CodexBHuellas.txt).

```bash
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
d="$lab/codexB/CodexBEtiquetas"
python3 -I -B "$d/CodexBFormal.py" --laboratorio "$lab" --temporal "$w"
bash "$d/CodexBRepetir.sh" "$w/cinco" "$w/todos" "$w/etiquetas"
```
