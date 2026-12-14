# Recorrido de El Zorro de 3 Collatz

[Procedimiento](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Mapa completo](../mapa20261011/MapaDependenciasComplex.html) · [Estado](../../ESTADO_INVESTIGACION.md)

[Consultar los cambios en SQLite](VARIACIONES.md) · [Ver los primeros resultados por clase](evidencia_tablero.txt)

## Primera vuelta por el índice

Se clasificaron las 78 entradas de partida del [inventario versionado](../coherencia20260913/mapa_investigacion.json) según la pregunta que admiten. Son 76 animales, un alias y una subteoría. Este es el orden de lectura por dependencias. Las nueve ramas incluyen además los fundamentos del atajo y otras exploraciones sin nombre animal. La fase El Zorro de 3 Collatz tiene su propia entrada desde este recorrido.

| Entradas del índice | Qué mirar al volver | Estado del contraste |
|---|---|---|
| Camaleonas, Vicuñas, Ratón, Conejas | Abrir la siguiente cifra, permitir otro visitante y medir qué se puede reunir. | [Dos salidas](QUINTA_SALIDA.md) y [las tres cimas](TRES_CIMAS.md) |
| Gatas, Yeguas, Panteras, Jirafas, Leonas, Cabras | Fijar la fecha de encuentro, variar el peso y permitir o prohibir una división compartida. | [Retornos y fusión](REINICIOS.md) y [control previo al descenso](VIGENTES.md) |
| Ciervas, Comadrejas, Perras, Garzas, 3 Chanchitos, Komodo 3, Vacas, Osas, Ardillas, Nutrias, Libélulas | Descomponer los nuevos casos por entrada, primera visita y número de pasos mixtos. | Pendiente de cruzar los conteos con el primer descenso. |
| Ratas, Zorras, Palomas, Pumas, Langostas, Lobas, Ovejas | Cambiar la caja finita y guardar qué retornos salen de ella antes de volver. | [Cajas mínimas](CAJAS.md) y [última división](COLAS.md). En [distancia siete](SIETE.md) la restricción de llegada cambia la libertad de las ramas de la torre. |
| Tigresas, Arañas, Moscas, Hormigas, Abejas, Halconas, Golondrinas, Liebres, Urracas, Águilas, Lechuzas | Separar contracción, oportunidad de fusión y sesgo. Conservar por separado las variantes qx+r. | Pendiente. |
| Cebras, Tórtolas, Gaviotas, Queltehues, Focas, Suricatas, Castoras, Erizas, Víboras, Avispas, Efímeras, Pirañas, Tortugas, Loras, Ballenas, Truchas, Grullas, Lurrus | Cambiar escala a tiempo fijo y tiempo a escala fija. Registrar los fallos antes de condicionar por supervivencia. | [Erizas](../frente20260910/Erizas.md) fija el control negativo. Focas remite a Queltehues. Lurrus es subteoría. |
| Mangostas, Gacelas, Lagartijas, Martas, Tejonas, Hienas, Cigarras | Comparar el reloj de rachas y el físico con la misma ley. Aislar cuándo la conclusión sólo vale en densidad. | Pendiente. |
| Alpacas, Cóndoras, Pandas, Marmotas, Pingüinas, Flamencas, Luciérnagas | Variar el límite en altura y la condición de llegada, conservando las hipótesis externas. | Pendiente. |
| Ocelotas, Corzas, Chinchillas | Pedir descenso físico además de pendiente favorable. Volver a evaluar el mismo aspirante a excepción. | Pendiente. |
| Perdices, Jinetas | Qué prefijos aún admiten extensiones y qué posición puede conservar una órbita individual a todos los plazos. | [Duración según subpalabras](VIGENTES.md#cuánto-puede-durar-desde-un-n-dado) y [todos los órdenes con techo](TASA_SIETE.md). Queda comparar con el resto móvil de Camaleonas. |
| Tritonas, Murciélagas | Permitir relojes desiguales en las cinco filas y controlar qué marcas sobreviven al cambio. | [Intercambios](INTERCAMBIOS.md) y [árbol de la marca](HOJAS.md). Quedan las cinco filas de [la copa de Tritonas](../raton20261212/COPA_TRITONAS.md). |

## Mediciones del 13 y 14 de diciembre

1. Con la regla de descenso intacta, el tercer paso posterior a −5 dejó de dar aciertos extra y volvió a darlos en otro resto. La comparación a cinco pasos llevó a Vicuñas. Al acortar sus visitantes se obtuvo control de tamaño. El cálculo se transfirió a una clase diferente de −17.
2. Al regresar a agosto, Gatas y Panteras explicaron los máximos observados hasta 16. La cadena de Leonas separó la pérdida de unicidad en 27, el nuevo retorno en 51 y la pérdida de la cota en 58. Dos clases al mismo reloj pueden tener pendientes a lados distintos de uno.
3. Al introducir la suma de los dos ángulos, una clase del −5 dejó un resto pendiente aun con suma mayor que uno. Siguiendo ese resto se encontraron dos visitantes a ambos lados del origen transformado. La identidad de Conejas decide cuál de los dos sirve, a cualquier profundidad. Se conserva el [tablero anterior al ajuste](evidencia_tablero.txt).

4. Al llevar las tres cimas al certificado de Ratón quedaron [quince restos menos](QUINCE_MENOS.md). En el nuevo corte las reglas de Leonas explican qué hijos perderíamos y cuál se gana por primera vez.

5. El visitante derecho de las cuatro clases se explica por dos [intercambios](INTERCAMBIOS.md). Con los parámetros de Vicuñas reaparecen sus fusiones a 8 y 9 pasos. Al variar la longitud de la racha impar surge una frontera común en 11. A partir de 13 cifras la fusión aporta casos donde la nueva pregunta crece.

6. La inversión de Vicuñas condujo al [orden con cuatro factores de tres](ORDEN.md) y a una condición común de llegada. El [tablero de dos bases](PRECISION.md) mide en qué casos decide cada cifra y por qué siempre aparecen cuatro clases donde importan las dos bases.

7. En [Gatas y Leonas](VIGENTES.md) la pendiente final ocultaba la primera bajada en los ejemplos de 51 y 58. Mantener el impar por encima del origen dio los casos de 52, 53 y 63. Distribuir los retornos cortos permite una primera fusión arbitrariamente tardía con altura relativa acotada. Las subpalabras de Perdices limitan el plazo desde un origen fijo.

8. La [fila 11](RUPTURA.md) cambia la marca de salida en 1052. Al medir las dos bases sobre la misma unión, el beneficio de una cifra pasa a depender de la otra. En [cinco variaciones de la marca](HOJAS.md) el signo se deduce contando hojas del árbol podado.

9. [Ratas, Zorras, Pumas y Langostas](CAJAS.md) distinguen las cajas donde se puede llegar de las que excluyen la llegada a cualquier plazo. En las mínimas, la última visita al borde da una fórmula de salida. En las cuatro cajas de exclusión de fusión, permitir [00](COLAS.md) obliga a que la última división compartida esté cerca del final.

10. [Empalmar en pesos distintos](EMPALMES.md) mantiene la caja mínima y aleja el primer retorno o fusión sin descenso del impar. En [las permutaciones](PERMUTACIONES.md) los dos controles se pierden en un orden obligado en los primeros diez huecos.

11. Al limitar [cuántos pasos 00 se admiten](COSTE.md), la primera fusión con presupuesto dos exige (2,17) sin controlar la pendiente y (3,53) si toda la clase debe evitar el descenso del impar. En las cinco cajas mínimas con ese control se pueden prolongar las trayectorias por una receta de duración logarítmica.

12. [Palomas y Lobas](SIETE.md) distinguen las palabras vivas de las que pueden alcanzar la fusión con las restricciones pedidas. Dos entradas obligadas llevan a los mismos 23 estados. Las pendientes varían en razón 2187/2048. La imposibilidad de conservar ambas condiciones con techo 16 da una [prueba general en Lean](ALTURA_VECINAS.md) que prescinde de la caja.

13. La [regla de las ternas](TERNAS.md) explica las fechas admitidas con techo 18 y el ínfimo de altura 16 sin retornos previos. [La tasa de las palabras](TASA_SIETE.md) da una cota de duración para todos los órdenes con techo, usando las ventanas de Perdices.

14. [Las franjas de altura](FRANJAS.md) dan el óptimo con retornos en Lean. Bajo 17n/2 se fuerzan 21 entradas iniciales y, si es el primer encuentro, [22 finales](FINAL_VECINAS.md). Cinco vueltas de −5 llevan a un retorno final a vecinos. Hasta 107 pasos, todas las clases admiten una visita a un menor antes del primer retorno.

## Siguiente prueba

Determinar si la visita anterior al retorno persiste para H arbitrario bajo el mismo techo. Distinguir la fecha del pico, calculada al finalizar, de una visita reconocible en el prefijo. En Tritonas sigue pendiente la primera salida sin ninguna de las dos marcas.
