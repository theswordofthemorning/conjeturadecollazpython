# Ratón, Leonas, Cigarras y Vicuñas · Cuándo el contacto anticipa el propio origen

16 de diciembre de 2026 · C145, B136 y A135 · [Evidencia](evidencia_barrera.txt)

Tomar el [corte inicial](CONTROL_BARRERA.md) con T positivo. Se consideran los mínimos elegidos w de la franja para los que basta prolongar un solo lado v de **otra** componente que ya tiene elegido menor. Es una de las direcciones del [control por lados](CONTROL_PROLONGACIONES.md). Se leen las hojas exteriores de v que pertenecen a la componente inicial de w. Para cada una se conserva la primera fecha Iₜ de incorporación, entre H+1 y H+5, y la visita física correspondiente al valor de su fuente, en fecha k.

## Un caso sin salida propia

Con h=21, H=25 y w=8 134 871, el único lado de la componente es el propio w. Sus cuatro visitas pendientes caen en 28, 33, 38 y 41. Su primera salida requiere trece fechas adicionales. Sin embargo, el mínimo pasa a 4 453 515 al prolongar cinco fechas.

* El origen de w es 329 462 255. R da su hoja inicial 219 641 503.
* El lado 4 453 515 sale de 180 367 337. En fecha 30 pasa por 585 710 675. Una vertical seguida de una doble lleva a la misma hoja.
* En fecha 34 llega exactamente a 329 462 255. En fecha 40 visita 1 250 927 003, la etiqueta física que ya había acreditado la hoja.

El descenso queda dentro de la franja. El miembro que recibe el contacto conserva su propio conjunto de hojas durante esas cinco fechas.

## Todas las entradas suficientes desde una componente menor

El [control](control_entrada_forzada.py) comprueba cada ruta por ramas, la pertenencia antigua y la fecha de la [ventana física](RECONSTRUCCION_HOJAS.md). Son 634 ternas de emisor, hoja y primera fecha. Se cuenta una vez cada mínimo y altura con al menos una terna válida para la condición.

| Condición | Mínimos |
|---|---:|
| Contacto desde componente con elegido menor | 519 |
| El emisor mismo es el mínimo elegido de la otra componente | 352 |
| El código emisor es menor que w | 451 |
| La hoja está en la huella propia de w hasta H | 452 |
| La hoja ya está en w en fecha cero | 332 |
| El emisor visita el origen de w hasta k | 361 |
| El emisor visita el origen de w hasta Iₜ | 37 |

Las filas se solapan. En 324 de los 361 se anticipa el encuentro con el origen y no se observa ninguna terna que lo realice ya en la fecha de incorporación. No se imputa ese origen como causa de los otros contactos. Tampoco se exige que la componente receptora esté bloqueada en esta tabla. [Datos y testigos](entradas_forzadas_20261216.txt) y [reproducción](CONTROL_BARRERA.md).
