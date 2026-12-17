# Ratón, Leonas, Cigarras y Vicuñas · Llegar a la componente del uno por otra etiqueta

16 de diciembre de 2026 · C137, B128 y A127 · [Evidencia](evidencia_ventana_exacta.txt)

Usar [los mismos 138 194 mínimos](ESTRATOS_VISITAS.md) con T positivo, h de 13 a 21, L=2^(h+1), H=⌊6h/5⌋ y mínimo elegido w en [L,2L). La base es la componente que ya contiene 1 en Red(L,H). Sólo se aumenta H en cinco. Un voto por mínimo y altura. Las alturas no son ensayos independientes.

## Qué basta prolongar

De 41 429 descensos a código elegido menor, 41 011 bajan de franja y 40 445 llegan a la base. El [calendario](control_ventana_exacta.py) leyó las fechas con la [ventana exacta](PREFIJO_EXACTO.md) en todos los lados ajenos a la base, incluso sin elegido. Con la fecha K del último terminal de la componente en la órbita de cada lado, leyó las visitas posteriores a K y el indicador de 1. Se usan aquí las comprobaciones de llegada a 1 y ausencia de repetición de fuentes del [censo de extremos](CONTROL_EXTREMOS.md). Coincidieron las 234 279 ternas de lado, etiqueta exterior y primera fecha adicional, en 167 964 de 419 655 lados, con el [cálculo por ramas](CONTROL_PROLONGACIONES.md).

| Condición observada | Mínimos |
|---|---:|
| Algún lado propio añade una etiqueta exterior | 96 193 |
| Algún lado propio toca una componente antigua con elegido menor | 40 910 |
| El lado w logra ese contacto por sí solo | 36 822 |
| Basta la primera etiqueta exterior para tocar un elegido menor por su componente | 35 374 |
| Algún lado propio toca la base antigua | 39 986 |
| Basta la primera etiqueta exterior para tocar la base | 34 531 |
| Algún lado propio añade la etiqueta 1 | 56 |

Son condiciones que se solapan. Propio significa de la componente inicial de w. La primera etiqueta se ordena por fecha de visita física incluso cuando varias entran en la misma ampliación. Se comprobó que coincide entre todos los lados que salen de esa componente. De los 39 986 contactos directos con la base, 39 930 se producen sin añadir 1 por ningún lado propio. Quedan 459 de los 40 445 que requieren la intervención de otros lados para llegar a la base en este plazo.

Para 30 140 mínimos una etiqueta exterior tiene ella misma un código distinguido menor que w. En 17 886 basta la [desigualdad](MARCAS_ANIDADAS.md) sobre n de una etiqueta distinta de 1. La comparación se hace con w aunque otro lado aporte la visita. El primer renglón mide salida, que por sí sola no asegura descenso.

## Visitas hasta el extremo colectivo

B cuenta las fechas con valor 20 módulo 27 entre H+3 y K, incluidas. En los aislados se obtiene de [la tabla completa](ventana_exacta_20261216.txt)

| B | Mínimos | Sale el propio lado | Descienden |
|---:|---:|---:|---:|
| 1 | 80 328 | 63 962 | 27 938 |
| 2 | 25 032 | 10 658 | 3 935 |
| 3 | 2 040 | 68 | 38 |
| 4 | 79 | 0 | 1 |
| 5 | 2 | 0 | 0 |

El descenso con B=4 llega desde fuera. En componentes con varios lados hay que distinguir cuál de ellos aporta la salida. En el fichero, tipo 0 es aislado, tipo 1 múltiple con el mismo extremo y tipo 2 múltiple con extremo posterior. La fila 6 reúne B≥6. Se conservan [seis cruces por altura](cruce_ventana_exacta_20261216.jsonl) y las [órdenes de reproducción](CONTROL_VENTANA.md). Falta explicar la barrera de las cuatro visitas para un lado y determinar el alcance del mecanismo exterior.
