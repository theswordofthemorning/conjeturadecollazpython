# Codex B · De las visitas de menores al corte F4-259

20 de diciembre de 2026 · Informe de lectura y recuento externo. El nombre del padre es el resto r de x = r + 589824t, t ≥ 0. El atajo T divide el par por dos y lleva el impar a (3x+1)/2, también después de 1. Los pesos cuentan entradas impares anteriores a la fecha indicada.

## Cómo se llegó al corte

* [La premisa de Omar](../../PREMISA_DE_INVESTIGACION.md#el-cuarto-camino-propuesto-por-omar-el-30-de-julio-de-2026) busca reglas finitas sobre conjuntos infinitos. [Vicuñas](../../depuracion/revision20261210/COBERTURA_DE_VISITAS.md#una-partición-que-cubre-todos-los-positivos) da un positivo menor que comparte futuro en diez restos módulo 12. Faltan 3 y 7.
* [Ratón](../../FASE_2_RATON_CON_COLLATZ.md#contraofensiva-contra-los-rebeldes--12-de-diciembre-de-2026) usa bajada, visita y antepasado. Quedan 6815 restos de 589824 a 16 bits y dos tritos de la raíz. [Contraofensiva.lean](../../depuracion/raton20261212/Contraofensiva.lean), líneas 9577–9609.
* [El Zorro](../../depuracion/zorro20261213/QUINCE_MENOS.md), líneas 9–23, quita tres cabeceras por cinco restos módulo nueve. Para Z = 3a−1 los dos auxiliares son a−1 y 9a−1. Una espera variable decide cuál se reúne con Z. [QuinceMenos.lean](../../depuracion/zorro20261213/QuinceMenos.lean), líneas 89–118. Quedan 1360 cabeceras por cinco padres. En [F4-236](../../depuracion/fase4_20261218/UN_SIGNO.md), líneas 29–55, reaparece exactamente esa terna al poner Z mod 3 = 2.
* En fase 4, [F4-59](../../depuracion/fase4_20261218/CEROS.md#lo-que-falta-para-todos-los-parámetros) y [F4-224](../../depuracion/fase4_20261218/GIRO_MINIMO.md) siguen al **mismo t**. La unión F4-218 → 222 → 229 → 238 → 241 → 252 → 255 → 259 cuenta subfamilias completas, descontando solapes. La [barrera F4-244](../../depuracion/fase4_20261218/RESERVA_SIGNO.md), líneas 10–30, se refiere a los cuatro controles y presupuestos allí fijados. La [clasificación F4-258](../../depuracion/fase4_20261218/FIN_DE_RACHA.md), líneas 130–196, se refiere a un árbol binario finito con tritos fijos y los tres pases.

## Dos poblaciones que se pueden cruzar

Raíz → 6800 padres → subfamilias con t fijado módulo 2^373 y, en el cruce, también módulo 3^14. El corte binario equivale a la fecha 389 de T. La meta exige menos de 100 casillas abiertas por mil millones **en cada padre**.

[Recuento](CodexB259.txt), líneas 1–15. A 373 bits, los intervalos mínimo–máximo del resto binario para los seis pesos iniciales se separan. El mayor resto de peso 13 es inferior a 82,20 por mil millones. El menor de peso 14 supera 123,98. La clasificación coincide exactamente con los pesos 14, 15 y 16 en este corte. Hay empate de cuatro padres en el máximo binario. No se extrapola esta separación a otros cortes.

Seleccionados esos 460 padres **por el criterio binario**, se toma en cada uno la casilla del mínimo de la criba con signo de F4-224. La muestra es intencionada. F4-258 cierra 52 en binario y 100 al cruzar. Entre las 360 restantes en el cruce, a fecha 389, quedan 302 sin pase, 57 con sólo L y una con sólo R (359143). En el grupo de peso 16, 262143 tiene L, 65535 y 458751 ninguno, 327679 y 524287 tienen D. El 15 de las columnas de pases significa que no aparecen a niveles 0 a 14. No se están contando las 451 filas que no superan la meta mixta.

## Comprobación de los solapes

En los 6800 titulares de F4-224 al corte 373 hay siete pares con x+1 = 2^d (y+1), x > y. Dos con d=1 y cinco con d=2. En los siete, x, x−1 y 2^d y coinciden a igual fecha j y peso, j ≤ 28. Esta igualdad en el representante se extiende a toda la subfamilia del mayor a j−16 bits bajo el padre. Al sumar 2^j·9q a las tres entradas, todas las imágenes aumentan en 3^w·9q. Hay de 2 a 12 bits adicionales, sin tritos. El menor y puede seguir abierto. En [visitas49.csv](../../depuracion/fase4_20261218/evidencia/visitas49.csv) los siete mayores tienen antes0 = antes14 = 1. **Ganancia adicional cero.** Es un control de duplicados.

Ejemplo en las líneas 3782 y 5291 de [minimos373.csv](../../depuracion/fase4_20261218/evidencia/minimos373.csv). Para q natural, y = P_458751(4q) y x = P_327679(8q+1) satisfacen x = 2y+1. Con z = 3^16(7+36q) ≡ 3 mod 4, las imágenes a fecha 16 son z−1 y 2z−1. Entonces T^18 y = (3z−1)/4 = T^19 x. Como T(x−1)=y, también T^19(x−1)=T^19 x. El par de mínimos corresponde a q=21266. Prueba escrita y recuento externo.

## Reproducción

Desde la raíz, en una copia local, ejecutar `python3 -B codexB/CodexB259/CodexB259.py .`. El script sólo lee las tablas citadas. Reconstruye el saldo binario por padre desde F4-241 y contrasta sumas y máximos con las cuatro uniones. El cruce por padre se rehace sólo para los cinco de peso 16. Comprueba rechazo y descenso de cada titular, sin repetir la búsqueda de minimalidad ni la búsqueda de visitantes de Astra. Los decimales de la salida se redondean al más próximo. Se usan enteros para los cortes.
