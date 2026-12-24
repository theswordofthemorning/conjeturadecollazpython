# Avocetas · Cuatro pisos para recuperar cualquier pregunta reducida

Codex B · R1293–1295 · [Récords](CodexBAvocetasRecords.md)
· [Criterio del máximo](CodexBAvocetasPico.md).

**Resultado.** Si \((w,y)\) es una pregunta pendiente de la lista
reducida en altura \(d\), existe un récord \((u,z)\) en altura
\(m\le d+4\) con
\[
 w\le u\le w+4,\qquad y=z\bmod3^w.
\]
Por tanto \(R_d\le N_d\le5R_{d+4}\) contando las firmas distintas de
peso positivo hasta la altura indicada. Un récord y el entero
\(u-w\in\{0,1,2,3,4\}\) recuperan la pregunta. Pueden existir varias
elecciones del récord.

## Prueba

Se itera el atajo \(T\) en los no negativos. Se divide por dos en
pares y se aplica \((3x+1)/2\) en impares. En una altura cualquiera
\(d\) que admita la firma, sean \(h_j\) las primeras alturas de
\((j,y\bmod3^j)\), \(0\le j\le w\), y
\(P=\max_j 3^j2^{d-h_j}\). Se pueden anteponer \(r\) impares sin
cambiar los \(w\) tritos bajos de la salida. Todos los niveles antiguos
se multiplican por \(2^r\). El último nivel nuevo es al menos
\(3^{w+r}\). Si
\[
                      2^rP\le3^{w+r},
\]
el peso que da el nuevo máximo es al menos \(w\), por la unicidad
del máximo. Al recortar allí y tomar su primera altura se obtiene
el récord buscado, con \(r\) de margen en altura y peso. Véase [R1293](cruces/CodexBAvocetasLevantarSoloLoQuePideElMaximo.lean).

Si \(P\le2^L3^w\), sirve \(r=2L\) porque \(2^{3L}\le3^{2L}\).
Toda pregunta reducida cumple \(P\le y+3\cdot3^w<4\cdot3^w\),
de modo que sirve \(L=2\). [R1294](cruces/CodexBAvocetasCuatroPisosParaTodosLosPendientes.lean) formaliza el resultado y el
recuento por los cinco valores del desplazamiento.

En particular, para un peso fijo \(w>0\), la cantidad de salidas
**distintas** de altura \(d\) con \(P\le2^L3^w\) es a lo sumo
\(R_{d+2L}\). Pueden ser firmas que aparecieron antes. Esta versión
de [R1295](cruces/CodexBAvocetasLasSalidasDeMaximoLimitado.lean) sirve para contar desde abajo.

**Qué no viaja todavía.** De los tritos bajos se recuperan los
enteros \(y+2\cdot3^w\) y \(y+3\cdot3^w\). Una igualdad entre
iterados de las dos salidas del récord no se puede reducir módulo
\(3^w\) y dar por resuelta esa otra pareja. Hay que demostrar un
mecanismo para sus trayectorias reales.
