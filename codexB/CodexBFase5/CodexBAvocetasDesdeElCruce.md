# Avocetas · La búsqueda puede empezar en los últimos pasos

Codex B · [El camino inverso](CodexBAvocetasCaminoInverso.md)
· [La última bajada](CodexBAvocetasUltimaBajada.md)
· [Las fichas en la matriz](CodexBAvocetasFinalesFinitos.md).

Para la raíz \((1,1,3,1,0)\) del lector de \(T\), construir
`Punto E F r v` de [R2047](cruces/CodexBAvocetasLosPuntosDePartidaParaSeguirRetrocediendo.lean) en dos tiempos.

* Deshacer \(r-1\) pasos, con \(1\le r\le F\), conservando
  \(1\le q\le3^E\) en cada estado de ese tramo.
* Deshacer un paso más, con \(a=1,t=0\), y guardar \(v\) si
  \(q=3^{E+1}\) y \(3\nmid D\). Siguen vigentes las divisiones
  exactas, el intervalo no vacío y el desplazamiento positivo.

Con \(E=6,F=131\) la lista de estos puntos sirve a **todos** los
plazos. Por [R2048](cruces/CodexBAvocetasLaMismaListaIniciaTodasLasBusquedasSinOrigenElegido.lean) son equivalentes

1. `Plazos H` para el reloj rival \(H\).
2. Desde alguno de los puntos \((r,v)\), en \(i>0\) pasos más
   con \(i+r<H\), se llega a una apertura del lector.

En efecto, la última bajada garantiza que las visitas posteriores
tienen exceso a lo sumo seis. [R2046](cruces/CodexBAvocetasElRetrocesoHastaElUltimoCruceSoloUsaPotenciasAcotadas.lean) reconstruye el tramo desde el
destino. En el cruce el rival ya dio algún paso impar, así que su
visita no puede ser múltiplo de tres. Como \(q=2187\), tampoco
puede serlo \(D\). La vuelta consiste en concatenar los caminos y
aplicar [R2045](cruces/CodexBAvocetasUnCaminoDesdeLaRaizEquivaleALosPlazos.lean).

Para `ConAtajo` basta preguntar si se llega **alguna vez** a una
apertura desde la lista. No hace falta construir el origen de la
matriz de un reloj ni elegir antes la distancia. Los estados
iniciales son finitos, pero en la continuación aún pueden crecer
el intervalo expresado con enteros, el desplazamiento y la potencia.
No se ha demostrado que la búsqueda completa acabe.
