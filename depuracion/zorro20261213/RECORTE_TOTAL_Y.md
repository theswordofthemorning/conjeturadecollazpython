# Ratón, Leonas, Cigarras y Vicuñas · Recorte por rutas y visitas

16 de diciembre de 2026 · C97, B88 y A87 · [Criterio anterior](CORTE_LOCAL_Y.md) · [Giros](GIRO_Y.md) · [Control](CONTROL_FIBRA_TOTAL.md)

Con el mismo T positivo y las mismas bajadas, diremos que x toca A si existe i∈[0,H] con una ruta de bajadas de Tⁱx a A. Se admite la ruta vacía. El selector f escoge una hoja de cada valor positivo. Para a≥0, la fuente s es la única hoja de 16a+11 y el otro extremo es t=f(18a+13).

## La bifurcación necesaria

Si en el grafo dirigido de terminales no hay camino de t a s, para todo lado admitido x se tiene

**s,t∈S(H,x) ⇔ x toca 24a+17.**

Las bajadas R y D dan la suficiencia. Para la necesidad, suponer que x no toca la bifurcación. En toda bifurcación usada por ese lado la propiedad de alcanzar s se conserva entre los extremos de la flecha. Sólo la flecha de s podría cambiarla y su índice a determina precisamente la bifurcación excluida. Por inducción sobre las bajadas, todas las hojas de una misma fecha coinciden en esa propiedad. Las fechas consecutivas comparten una hoja por P o R. Tener s y t contradice la separación. Véase [BifurcacionGiroY](BifurcacionGiroY.lean).

## Dos visitas suficientes

En un giro de yₙ a yₘ ponemos a=3m, A=72m+17, E=ν₃(4m+1) y l el [índice izquierdo](RELEVO_Y.md). Si m<L, un lado conservado que toque A une la marca s a yₘ. Se usan las dos ramas de A y la bajada de yₘ a 54m+13. Esto basta aun sin separación. Para una [familia recortable](RED_GIRO_Y.md), bajo separación también es necesario por el criterio local. La llegada a uno de s implica separación, pero no se supone en general.

Hay dos certificados sencillos para un lado conservado x.

- Si Tⁱx=yₙ, basta i+E+3≤H.
- Si Tⁱx=xₗ, basta i+E+1≤H, aunque l≥L.

Los relojes terminan en A o 2A+1, desde donde V permite bajar a A. [RecorteTotalY](RecorteTotalY.lean) prueba que, si cada enlace requerido tiene uno de estos certificados desde algún lado que se mantiene, se puede retirar la familia simultáneamente. Cada origen recortado conserva su incidencia inicial.

## Un desvío certificado

En la red completa con h=13 y H=15, el giro n=9864, m=6242 tiene A=449441. El elegido y de índice 14597 llega en fecha 14 a 38352325. La ruta DPPVPVP pasa por 28764244, 14382122, 7191061, 3595530, 1797765 y 898882 hasta A. En las fechas de 0 a 15 no visita A ni 2A+1. [DesvioGiroY](DesvioGiroY.lean) certifica el caso. Por ello el éxito de las dos visitas en las componentes pendientes medidas no autoriza a sustituir en general la búsqueda de rutas por una búsqueda de visitas.

[Evidencia](evidencia_fibra_total.txt)
