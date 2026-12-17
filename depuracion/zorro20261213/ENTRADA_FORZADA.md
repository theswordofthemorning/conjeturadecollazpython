# Ratón, Leonas, Cigarras y Vicuñas · Cuándo la ampliación debe venir de fuera

16 de diciembre de 2026 · C140, B131 y A130 · [EntradaForzada](EntradaForzada.lean) · [Evidencia](evidencia_barrera.txt)

Usar T positivo, k<L, lados 9k+2 y 81k+20, plazos 0…H y el grafo de incidencias de hojas. En una componente de Red(L,H) suponer un terminal sₙ de fuente n cuya marca 24n+17 no se ha usado en el corte. Es la hipótesis de sumidero antiguo. No se conoce I y no se presupone que llegue a existir.

## Prueba desde el corte

Para cada lado x de la componente, la [orientación al sumidero](PROLONGACION_TOTAL.md) da acceso a sₙ. El [diccionario](DICCIONARIO_FUENTE.md) da una visita física a Zₙ y se toma la primera K. Si alguna hoja se sale, existe primera salida y su fuente coincide con n por unicidad de sumidero. Se le aplica la [demora](DEMORA_VISITAS.md).

En particular, para b≥0 basta encontrar b+2 visitas en [H+3,K) para que todas las hojas del lado hasta H+3b+3 sigan en la componente inicial. El intervalo exigido excluye K, que aporta otra visita al recuento B. El criterio vale aun cuando K se haya obtenido como primera aparición y sólo se disponga de una parte de las fechas de visita.

## Si todos los lados cumplen la condición

Fijar H≤J≤H+3b+3, con L sin cambio. Si aparece una conexión a un vértice exterior, existe un lado z exterior en la red inicial que lee por sí mismo antes o en J una hoja de la componente antigua. Esta lectura ocurre después de H.

En efecto, sin tal entrada, en cada incidencia lado-hoja de la red ampliada se preservaría en los dos sentidos la pertenencia a la componente antigua. De lado a hoja se usa el bloqueo de todos los miembros. De hoja a lado se usa la ausencia de entrada. La propiedad se transmite por inversión y concatenación. Contradicción con la conexión exterior.

El resultado no exige que z sea elegido ni que pertenezca inicialmente a una componente con elegido menor. El [caso de cinco fechas](CONTROL_ENTRADA.md) permite una descripción más concreta. Queda por controlar las entradas externas cuando también crece L.
