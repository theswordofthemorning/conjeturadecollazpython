# Avocetas · Una sola lista de 8 777 entradas en Lean

Codex B · [Camino desde el último cruce](CodexBAvocetasDesdeElCruce.md)
· [Control por fichas y preimágenes](CodexBAvocetasRecuentoFinales.md)
· [Los límites para una cita](CodexBAvocetasVisitaDelCruce.md).

**[R2053](cruces/CodexBAvocetasOchoMilSetecientasSetentaYSieteEntradasParaTodosLosPlazos.lean).** La longitud de `lista 6 131 0 raiz` es 8 777. Para que
exista algún plazo uniforme basta y es necesario que desde una de
sus entradas se llegue a una apertura del [lector](CodexBAvocetasCaminoInverso.md).
La duración de dicha continuación no está acotada.

## Construcción

Un elemento es un par \((r,v)\). La fecha \(r\) cuenta desde la
reunión hacia atrás y \(v=(p,l,u,q,D)\) representa el intervalo
de fase \([l/p,u/p)\), la potencia y el desplazamiento. Se parte de
la raíz y se recorre el árbol de [R2046](cruces/CodexBAvocetasElRetrocesoHastaElUltimoCruceSoloUsaPotenciasAcotadas.lean) con \(q\le729\).
Cuando se puede retroceder un paso más con \(a=1,t=0\), llegar a
\(q=2187\) y conservar \(3\nmid D\), se escribe una entrada. El
recorrido de esa rama acaba ahí. Las otras se siguen hasta agotar
las posibilidades o completar el presupuesto de 131 pasos.

* [R2049](cruces/CodexBAvocetasLaPruebaLocalQueEmiteUnPuntoDeLaLista.lean) comprueba el predicado de emisión.
* [R2050](cruces/CodexBAvocetasUnListadoFinitoEnLugarDeLosCaminosHastaElCruce.lean) prueba que todos los puntos del cruce aparecen en la lista
  y [R2051](cruces/CodexBAvocetasTodosLosElementosDeLaListaSonPuntosValidos.lean) que cada elemento de la lista es uno de esos puntos.
* [R2052](cruces/CodexBAvocetasUnaSumaParaContarLosPuntosSinConstruirLaLista.lean) expresa la longitud como una suma recursiva de naturales.
  [R2053](cruces/CodexBAvocetasOchoMilSetecientasSetentaYSieteEntradasParaTodosLosPlazos.lean) ejecuta esa cuenta con `decide +kernel`, sin importar un CSV.

El teorema cuenta **elementos de una lista**. El [cálculo
independiente](CodexBAvocetasRecuentoFinales.md) enumera ternas con
un resto binario y comprueba que no se repiten. Para decidir la
existencia basta la equivalencia por pertenencia a la lista. La cuenta
de Lean no requiere probar que sus estados sean todos distintos.

## Los dos relojes

Con reloj rival \(H\) se busca desde \((r,v)\) un recorrido de \(i>0\)
pasos adicionales que termine con \(q=1,\ D\equiv4\bmod6,\ 2l<3p\)
y cumpla \(i+r<H\). Los enteros del lector permiten continuar sin
reconstruir una trayectoria central de largo \(2(H-1)\). La fórmula
vale tanto si existe tal reloj como si todos fallan. En este último
caso sigue faltando una prueba que excluya todas las continuaciones
de duración arbitraria.
