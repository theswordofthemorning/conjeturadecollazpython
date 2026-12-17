# Ratón, Leonas, Cigarras y Vicuñas · Cuatro visitas impiden salir en seis fechas

16 de diciembre de 2026 · C139, B130 y A129 · [DemoraVisitas](DemoraVisitas.lean) · [BarreraVisitas](BarreraVisitas.lean) · [Evidencia](evidencia_barrera.txt)

Sean T positivo y las [visitas a 20 módulo 27](VISITAS_SALIDA.md). En Red(L,H), fijar un lado x que añade una hoja ajena a su componente por primera vez en I=m+1. Sea n la fuente de salida y K la primera aparición de Zₙ en su órbita. B es el número de visitas en [H+3,K], con los dos extremos incluidos. La primera posición viene de excluir lo ya leído físicamente hasta H+2.

**Si B≥3, entonces I−H≥3B−5.** En particular, con cuatro visitas no hay salida en las seis fechas siguientes. La cota se [alcanza](CONTROL_BARRERA.md) para tres y cuatro.

## Prueba

K existe por la reducción del valor a=Tᵐx. Si K≤m, todas las hojas de Zₙ serían antiguas. Incluyen las de 18n+13 por R y, por [la forma de la salida](SALIDA_TERMINAL.md), Ta tampoco podría salir. Por tanto K>m.

Sean i<j<K dos fechas de visita cualesquiera. Si j≤m+1, la separación de tres da i≤m−2. Si j>m+1, la [única excepción](VISITAS_SALIDA.md) impone j=m+4 y la fecha m+1 queda prohibida. Otra vez i≤m.

Se aplica a las dos visitas inmediatamente anteriores a K. La antepenúltima no puede caer antes de H+3+3(B−3) ni después de m. Sumando uno queda la desigualdad. En Lean, Lista x H K (b+2) exige al menos b+2 visitas anteriores a K desde H+3. Basta tomar b=B−3. La demostración permite visitas repetidas a una misma etiqueta y tampoco exige conocer el número exacto.

## Cerca de la igualdad

Si I−H≤3B−4, la penúltima visita cae en m+4 y la anterior en m o m−1. En efecto, con j≤m+1 se perderían al menos dos fechas. Se fuerza entonces a=16k+3 con k≡2 módulo tres. La [versión desde el corte](ENTRADA_FORZADA.md) usa el sumidero inicial sin asumir una salida. El descenso del mínimo puede deberse a otro lado.
