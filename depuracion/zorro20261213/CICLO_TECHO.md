# Ratón, Leonas, Cigarras y Vicuñas · Componentes y ciclos

17 de diciembre de 2026 · C118, B109 y A108 · [Techo de valores](TECHO_TERMINAL.md) · [Tiempo](TIEMPO_TECHO.md) · [Evidencia](evidencia_ciclo_techo.txt)

Para M≥1 sea C(M) el número de componentes entre los positivos hasta M con las aristas P, D, R, V en ambos sentidos. Escribir U(M) para el número de terminales mayores que 1 hasta M. Una fuente sₙ es cerrada si 24n+17>M. El exceso E(M) cuenta las componentes que no contienen ni 1 ni una fuente cerrada. Se cumple

    C(M) = 1 + U(M) − ⌊(M+7)/24⌋ + E(M).

La cuenta de las fuentes cerradas y su separación se probaron en [Techo de valores](TECHO_TERMINAL.md). **E(M) es no decreciente. Su anulación para todo M equivale a que no haya ciclos de T ajenos al 1.** Se toma T(a)=a/2 para a par y (3a+1)/2 para a impar, incluso en el 1. Un ciclo tiene período positivo, sin exigir que el período indicado sea el menor.

## Del exceso a la repetición

Sea m el mínimo de una componente de exceso. Toda flecha de la lista libre que sale de un terminal de esa componente está activa. La fuente sₙ se conecta con 18n+13 por el vértice 24n+17≤M y de allí con la hoja elegida e(18n+13). Por inducción, todo avance libre desde la componente acaba en ella. El reloj de T da en particular e(Tʲ(m)) en la misma componente para toda j≥0, aunque Tʲ(m) salga del techo. Como e(a)≤a, resulta Tʲ(m)≥m>1. Véase [FronteraTecho](FronteraTecho.lean).

Las parejas (a,i) de [Tiempo](TIEMPO_TECHO.md) representan ahora una colección estable por T. Al agotar las posiciones de a se llega a Q(a). Por inducción estrictamente descendente se obtiene una pareja que representa Q(a). En P o D sirve la posición 1 del hijo, en R o V se usa la del hijo para el mismo Q, y en un terminal sₙ sirve la posición 1 de 18n+13. El caso terminal 1 está excluido. [InvarianteTecho](InvarianteTecho.lean) prueba la estabilidad y cubre toda la órbita de m.

Entre las fechas 0,…,3M+2 dos usan el mismo código de pareja. Así existen i≥0 y d≥1 con i+d≤3M+2 y Tⁱ(m)=T^(i+d)(m). Desde i empieza un ciclo ajeno al 1, acaso iniciado antes. Este argumento excluye una órbita divergente desde una componente de exceso.

## Del ciclo al exceso y persistencia

Si un ciclo ajeno al 1 cabe bajo M, su componente queda separada del 1 porque cada arista conserva la llegada a 1. Tampoco tiene fuente cerrada, pues obligaría a visitar 27n+20>M. Todo ciclo cabe bajo algún techo por periodicidad. [CicloTecho](CicloTecho.lean) verifica ambas direcciones.

Dos mínimos de exceso bajo M cuyas órbitas se encuentran tienen la misma hoja e del valor de encuentro en sus respectivas componentes. Por tanto son iguales. Como compartir componente implica encuentro ordinario, ninguna ampliación puede fusionar dos de esas componentes. Tampoco puede una de ellas adquirir una fuente cerrada bajo N≥M. En tal caso la marca bajo N daría un avance libre desde e(m) hasta esa fuente. Esto la situaría en la componente original bajo M, donde ya sería cerrada. Finalmente m nunca llega a 1. La componente ampliada sigue contando para el exceso y su mínimo puede ser menor.

[PersistenciaTecho](PersistenciaTecho.lean) prueba la conservación y la separación. La traducción a recuentos es escrita. E(M) está al menos a la altura del número de ciclos ajenos al 1 con máximo ≤M y a lo sumo a la del número total de tales ciclos, contados por órbitas periódicas. En particular su supremo es el número total, admitiendo infinito. Aun si se demostrara E(M)=0 en todos los techos quedaría la posibilidad de divergencia.

## Verificación por incrementos

    python3 -B control_ciclo_techo.py --hasta 4194304

El [programa](control_ciclo_techo.py) añade cada entero con todas sus bajadas y cuenta las uniones efectivas. Contrasta por separado la clasificación terminal mediante la valoración de a+1 y las congruencias. Para cada 1≤M≤4194304 se obtuvo E(M)=0. En el último techo hay 349525 terminales mayores que 1 y 174764 componentes. Es un [control finito](evidencia_ciclo_techo.txt), independiente de la equivalencia universal.

El [criterio al añadir un vértice](CIERRE_TECHO.md) determina en qué techos puede aumentar el exceso.

La [suma de períodos](SUMA_PERIODOS.md) acota el exceso y prueba que el número total de componentes es asintótico a M/24.
