# Ratón, Leonas, Cigarras y Vicuñas · Los terminales son visitas a veinte módulo veintisiete

16 de diciembre de 2026 · C122, B113 y A112 · [VisitaFuente](VisitaFuente.lean) · [DiccionarioFuente](DiccionarioFuente.lean) · [Evidencia](evidencia_extremos.txt)

## Identidad exacta

En T positivo continuado tras 1 usar [las notaciones del grafo](RETORNO_FUENTE.md). Poner Zₙ=27n+20. Para cualquier x positivo y n≥0,

    x ⇝ sₙ  ↔  existe j≥2 con Tʲ(x)=Zₙ.

El extremo izquierdo permite una fecha cualquiera y todas las bajadas. El derecho exige una visita ordinaria a un valor determinado. Las fechas 0 y 1 se excluyen. Por ejemplo 20 visita 20 en cero y 13 visita 20 en uno. Ambas órbitas van luego por 10, 5, 8, 4, 2, 1 y no vuelven a 20. En ninguno de los dos casos se alcanza el terminal s₀=7 por prefijo y bajadas.

## Por qué dos pasos

Definir previa de n como cualquiera de 36n+26 y 108n+80. Son exactamente los dos valores positivos a con T²(a)=Zₙ. En el primero se baja por R a cₙ=24n+17. En el segundo se baja por R a 72n+53 y otra vez por R a 48n+35=2cₙ+1. V lleva entonces a cₙ. Desde cₙ, R lleva a 16n+11 y de allí a sₙ. Esto demuestra la recuperación de la hoja en la fecha j−2.

En la dirección directa el propio sₙ llega por su racha impar a 36n+26. La existencia de una visita a alguna de las dos previas se conserva al remontar una bajada. P y D anteponen pasos de T. R elimina una entrada impar, que no puede ser una previa. En V, desde 2b+1 sobre b se siguen en paralelo las entradas impares de b. Al llegar b≡2 módulo 4 hay tres posibilidades.

- Si b es previa, es 36n+26 y T(2b+1)=108n+80.
- T(b) es impar, así que no puede ser previa.
- Para una visita dos o más pasos después, sirve T³(2b+1)=T²(b).

[VisitaFuente](VisitaFuente.lean) prueba el transporte y [DiccionarioFuente](DiccionarioFuente.lean) la equivalencia.

## Orden y literatura

Como T(wₙ)=Zₙ, un camino no vacío de sₙ a sₘ equivale a una visita de Zₙ a Zₘ en tiempo estrictamente positivo. En particular, wₙ ⇝ sₙ equivale a que **Zₙ mismo sea periódico**. Por el [criterio cíclico](RETORNO_FUENTE.md), todo ciclo no trivial tiene una visita a 20 módulo 27. En efecto, se puede iniciar la traza en un miembro del ciclo y el Zₙ obtenido pertenece a su misma órbita futura.

[Monks, Monks, Monks y Monks, teorema 6.4](https://arxiv.org/pdf/1204.3904#page=22) prueban suficiencia hacia adelante y para ciclos de esa progresión. La equivalencia identifica además cada etiqueta con sus visitas físicas, sin premisa de terminación. Para una órbita sin repetición la traza tiene infinitos terminales distintos y todos dan visitas distintas, por lo que se recupera también el caso divergente. La comparación con el artículo se limita a esos enunciados. No se atribuye prioridad a esta vía de prueba.
