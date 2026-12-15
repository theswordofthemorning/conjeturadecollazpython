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

8. La [fila 11](RUPTURA.md) cambia la marca de salida en 1052. Al medir las dos bases sobre la misma unión, el beneficio de una cifra pasa a depender de la otra. En [cinco variaciones de la marca](HOJAS.md) el signo se deduce contando hojas del árbol podado. La [tercera marca](TRES_MARCAS.md) aparece en la fila de 740. Para las 30 clases de primer intercambio hasta doce pasos, los pesos 13,21,43 minimizan la densidad con el orden H₄ ponderado.

9. [Ratas, Zorras, Pumas y Langostas](CAJAS.md) distinguen las cajas donde se puede llegar de las que excluyen la llegada a cualquier plazo. En las mínimas, la última visita al borde da una fórmula de salida. En las cuatro cajas de exclusión de fusión, permitir [00](COLAS.md) obliga a que la última división compartida esté cerca del final.

10. [Empalmar en pesos distintos](EMPALMES.md) mantiene la caja mínima y aleja el primer retorno o fusión sin descenso del impar. En [las permutaciones](PERMUTACIONES.md) los dos controles se pierden en un orden obligado en los primeros diez huecos.

11. Al limitar [cuántos pasos 00 se admiten](COSTE.md), la primera fusión con presupuesto dos exige (2,17) sin controlar la pendiente y (3,53) si toda la clase debe evitar el descenso del impar. En las cinco cajas mínimas con ese control se pueden prolongar las trayectorias por una receta de duración logarítmica.

12. [Palomas y Lobas](SIETE.md) distinguen las palabras vivas de las que pueden alcanzar la fusión con las restricciones pedidas. Dos entradas obligadas llevan a los mismos 23 estados. Las pendientes varían en razón 2187/2048. La imposibilidad de conservar ambas condiciones con techo 16 da una [prueba general en Lean](ALTURA_VECINAS.md) que prescinde de la caja.

13. La [regla de las ternas](TERNAS.md) explica las fechas admitidas con techo 18 y el ínfimo de altura 16 sin retornos previos. [La tasa de las palabras](TASA_SIETE.md) da una cota de duración para todos los órdenes con techo, usando las ventanas de Perdices.

14. [Las franjas de altura](FRANJAS.md) dan el óptimo con retornos en Lean. Bajo 17n/2 se fuerzan 21 entradas iniciales y, si es el primer encuentro, [22 finales](FINAL_VECINAS.md). Cinco vueltas de −5 llevan a un retorno final a vecinos. Hasta 107 pasos, todas las clases admiten una visita a un menor antes del primer retorno.

15. [Cuatro pasos antes del retorno](VISITA_CUATRO.md) resuelve la pregunta a todo plazo y elimina la necesidad de fusión. En xᵢ≡20 módulo 27 con yᵢ=3xᵢ+11, el visitante (16xᵢ−23)/27 sirve ya en el prefijo completo. Lean comprueba la cota óptima de altura hasta el retorno, la visita y una familia que necesita los cuatro pasos.

16. [El techo exacto de la visita](MARGEN_VISITA.md) amplía la garantía individual a 27M<256n+462 y da 256m+462≤27M en Lean con igualdad posible. Para 4≤J≤64 la rotación de dos bloques y un control finito de las inversas dan el ínfimo 256/27 sin visitas de hasta J pasos antes del primer retorno.

17. [Visita de un paso](UN_PASO.md) distingue dos plazos. El ínfimo sin visitas antes del primer retorno es 2048/243 para uno a tres pasos del visitante. Si se busca hasta la primera fusión, sube a 12 para uno a 64. En el primer retorno con izquierdo par de altura al menos 2n, el visitante llega al paso siguiente.

18. [El último intercambio](ULTIMO_INTERCAMBIO.md) permite eliminar las treinta filas enteras. Al [desempatar por el menor origen](EMPATES.md) se obtiene una selección decidible de tamaño sublineal hasta X.

19. [Tabla A/B/C/D de Tritonas, Gatas y Ratón](TABLA_FASE3.md). Al cambiar el tope de 26 a 30 el empate aporta 5160 casos nuevos, aunque 10576 empates previos ya tienen adelanto. Las pérdidas de Corto en todas las bandas de 9 a 44 se cuentan por el borde. En las visitas afines a fecha 27, 28 y 35 quedan los mismos 75 casos que requieren más de cuatro pasos.

20. [El quinto paso de Gatas y Ratón](CINCO_PASOS.md) explica los 75 casos mediante un solo resto en 26 cifras. En la primera fusión 126 el quinto paso deja 24 preguntas a fecha 66 y permitir doce deja las mismas. [Seguir esas clases](CINCO_PASOS.md#continuación-de-las-51-clases) fija los cortes de cobertura total en 85 y 103.

21. [Plazos de fusión](PLAZOS_FUSION.md) fija en Lean los márgenes óptimos de 4 y 41 fechas según el presupuesto de la visitante. En H=164 quedan 84813 preguntas al corte 112 con un paso y cero con cuatro.

22. [Primeras visitas físicas](PRIMERAS_VISITAS.md) separa los presupuestos de la visitante del corte izquierdo. Con j≤i la cobertura coincide para uno y tres pasos, y para cinco y quince. Si se libera j, en una clase de H=107 aparecen 1007 casos adicionales al pasar de cinco a quince.

23. [Del sitio físico al prefijo](ESCALA_PREFIJO.md) prueba en Lean que las primeras visitas coinciden hasta K=1617916032 con j≤i y J≤15. En H=256 y K=195, pasar de cuatro a cinco pasos reduce las preguntas de 14879896 a 2369920. Un corte después ambas reglas cubren todas las clases.

24. [Umbral de la visitante](LEVANTAMIENTOS.md) da el primer levantamiento L de cada rama corta y prueba L≤⌈i/30⌉ sin límite en i. En H=164 y primera visita de un paso en 160 la cota módulo 8 deja 2305 preguntas, el salto real deja 368 y el umbral exacto ninguna.

25. [Las dos firmas del quinto paso](ADELANTO_QUINTO.md) prueba en Lean que si cinco pasos adelantan la primera visita frente a cuatro, la visitante vale desde t=0 sin tope en K. Cuatro cifras ternarias y el corte 500x≤1013n deciden el aviso. En H=126 y K=26 usar sólo tres cifras añade 6383 avisos falsos a las 6383 visitas reales.

26. [El adelanto de cuatro frente a uno](ADELANTO_CUATRO.md) reduce la transferencia para J≤15 al caso de un paso. Cuando cuatro se adelanta en H−41, la primera visita de uno es en H−23. Hasta 1100 hay nueve fechas de adelanto y las nueve se realizan. La cota de altura descarta 421 y 505 después de los primeros cuatro términos separados por 84.

27. [Tamaño óptimo de la visitante](TAMANO_VISITANTE.md) elimina el límite de fecha para presupuestos de 4 a 15. Para todos ellos la primera visita tiene un certificado válido por debajo del 89,65 % del origen en todo levantamiento. Un ejemplo de 2483 cifras binarias impide el 89,64 %. En el censo hasta H=256 bastaba el 89,27 % para J=4 y 5.

28. [El límite físico](ROTACION_VISITA.md) es 1 para uno a tres pasos y 459/512 para cuatro a quince. Al mover el corte de 896480 a 896482 millonésimas se cierra la última de las 6935 salidas de 16384 vueltas. La vuelta 87345 rompe incluso 896484. Para cuatro a quince pasos, 896485 es el corte óptimo en millonésimas en todos los levantamientos. El límite superior afín al crecer la fecha es 459/512.

29. [Calendario de un paso](CALENDARIO_UNO.md) decide las primeras fechas desde 384 para orígenes arbitrariamente grandes. Once ventanas dan el plazo mínimo adicional hasta la fusión. El peor es 47. Bajo la separación de Rhin, la transferencia sólo puede fallar en el levantamiento cero.

30. [Reloj de cuatro](RELOJ_CUATRO.md) clasifica las fechas de adelanto y coincidencia hasta 1617915882 para cualquier tamaño del origen. En las fechas comunes desde 384, exigir el empate aumenta el mínimo de pasos hasta la fusión en 19, 27, 38, 46, 57 o 65.

31. [Transferencia al representante](CUPO_RESTO.md) hasta K=2⁴⁰⁹⁶ y J≤15. Una excepción de uno exigiría un denominador q mayor que ese corte y una distancia inferior a 1/(2048(q+1)^α), con α=23/9 en general o α=21/4 en el empate.

32. [Las dos primeras fechas](FECHAS_JUNTAS.md). Con las fases de cuatro y uno compatibles sólo fallan los adelantos de 2 y 5 pasos. Desde i=123 se puede elegir un adelanto de 38 a 354 sin retrasar la fusión mínima. En caso de fallo de transferencia con h²⁵≥i²¹ se requiere α=17/4.

33. [Las visitas intermedias de cuatro](INTERMEDIAS.md). Con primera y última fechas compatibles se elige cualquier subconjunto de las candidatas interiores. La fusión admite 57 pasos tras la última. Omitir una candidata y volver en la siguiente por debajo de 51/32 puede ahorrar 19 o 27.

34. [Patrón completo y primera fecha de uno](PATRON_UNO.md). Los patrones posibles admiten fusión hasta 69 pasos después de uno. Con h=85, desde i=123 basta reservar seis decisiones entre las de los 53 pasos anteriores a i para alcanzar el mínimo. En 439 se necesitan ambas cotas.

35. [Reservar sitios y corregir el patrón](SITIOS_UNO.md). Los costes de los patrones y de las reservas tienen idéntica distribución. Desde i=123 bastan cuatro posiciones prefijadas. Desde i=188 se puede garantizar el óptimo con una lectura y tres cambios dentro de los 351 pasos anteriores.

36. [Volver a una franja estrecha](RETORNO_ESTRECHO.md). Transferencia hasta K=2^65536 para J≤15 sin límite adicional de H. Un fallo en la primera visita de uno exige r>2^275994 y exponente de brecha 61/19 en general, 89/21 si h²⁰≥i¹¹ y 179/21 en el empate.

37. [Frecuencia de cuatro](FRECUENCIA_CUATRO.md). Un solo tramo de 2^⌊19L/100⌋ fechas con al menos una visita por cada 16 en promedio exige exponente 81/19 en caso de fallo, aunque h sea temprana. También hay restricciones para frecuencias muy bajas.

38. [El orden de las visitas](ORDEN_CUATRO.md). En 7m saltos con 3m+1 visitas, para m≥2 se garantizan cuatro en 66 fechas y pueden faltar en 65. Entre las pendientes en 64, el número de pares tiene la misma distribución que las ocupaciones de tres posiciones. La varianza de la proporción de pares tiende a 2/315.

39. [Visitas y pares en un origen](PAREJAS_LOCALES.md). En ausencia de la aproximación correspondiente a g=2250 un fallo exige 271P<171V en cada tramo. Con g=2373 exige 16/201<P/V<47/120. En los calendarios de 85 a 218 hay 1112 máscaras con P/V=1/2.

40. [Margen de los dos cortes](MARGEN_CORTES.md). Conservar los márgenes de 14 y 13 en dos rondas eleva el mínimo necesario de L a 276095. Un fallo exige una aproximación de exponente 190657/59343. Para g=2373 sólo queda estudiar hasta L=887579.

41. [Enlazar las ventanas](ENLACE_CORTES.md). Al mantener el estado común y acortar ocho paridades se exige L≥276214 y exponente 76273/23727 ante un fallo. En g=2372 la ausencia de la aproximación exige 15/199<P/V<95/241.

42. [Ventanas con pasado y futuro](VENTANAS_INTERIORES.md). Al reservar 64 fechas a cada lado y condicionar el corte largo se exige L≥276243 y exponente 152551/47449. Sin aproximación de exponente 1907/593, la última longitud abierta es 521817.

43. [El lugar del corte largo](ITINERARIOS.md). En las longitudes pendientes cabe a lo sumo un corte largo. Su posición y el recuento de cada tramo final exigen L≥276272 y exponente 762773/237227. Si falta la aproximación de exponente 1907/593 quedan 98686 longitudes hasta 389113.

44. [Una fase para toda la palabra](FASE_CONSTANTE.md). Cada código se cuenta al abrirse su intervalo de fases. Un fallo exige L≥276285 y exponente 381393/118607. Si falta la aproximación de exponente 1907/593 quedan 29609 longitudes hasta 315966.

45. [Cuántos sitios caben por palabra](CONTINUACIONES.md). Las continuaciones cierran la escala 2372. Con hasta cuatro sitios se resuelven las 29609 preguntas pendientes. Un fallo exige L≥276307 y una aproximación de exponente 1907/593.

## Siguiente prueba

En Gatas y Ratón, cuantificar las preguntas en la escala 2371 y comparar las continuaciones por altura con las que conservan información del estado terminal. Separar la libertad de variar el origen al fijar un patrón de las restricciones físicas sobre la palabra de un único origen. Estudiar si los bloques admiten inversas de ganancia suficiente cuando crece J y si el techo individual se extiende al prefijo completo. En Tritonas, la [primera salida fuera de S sin fusión corta](FUERA_MARCAS.md) no admite un plazo uniforme de fusión o vuelta a la forma afín, ni con relojes libres. El [descenso desde el origen](DESCENSO_MARCAS.md) permite eliminar preguntas fuera de la imagen. La [inducción simultánea](DOS_DESCENSOS.md) admite descenso de ambos lados en el interior de la inducción. Con [plazo individual](PLAZO_LOGARITMICO.md) se puede admitir la llegada a 1 en el corte. En [las potencias de dos](POTENCIAS.md) el corte tras un impar lleva a [tres progresiones](PROGRESION.md) que agotan d≤34. El [análisis por peso](PESO_POTENCIAS.md) excluye las mejoras hasta H=255 y clasifica todas las de g≤36 en 2396 progresiones. El [término intermedio](PREFIJO_PESO.md) completa la [reducción al orden cruzado](ORDEN_DIRECTO.md) hasta peso directo 38 y amplía la exclusión a H=269. El [cruce inverso](CRUCE_INVERSO.md) acota la cobertura incluso con d libre y plazo o peso logarítmicos. Estudiar los testigos que superan ambos ritmos.
