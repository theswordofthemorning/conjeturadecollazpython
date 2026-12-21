# Qué dieron las primeras veinte tandas

[Reglas fijadas antes del piloto](PRUEBA.md) · [Planilla con los dos niveles vecinos](tandas.json) · [Referencia razonada](referencia.json) · [Verificación](CONTROL.md)

| Serie | Estructural | Muro | Control | Padres enteros retirados |
| --- | ---: | ---: | ---: | ---: |
| Referencia de fase 3, A307 a A326 | 9 | 7 | 4 | 0 |
| Fase 4, F4-01 a F4-20 | 4 | 4 | 12 | 0 |

**La hipótesis de más reglas por tanda no recibió apoyo en esta serie.**
Las A son conclusiones de bloques con pruebas y ensayos anteriores. La
fase 4 numera también los ensayos por separado. Las preguntas difieren
y los lotes no fueron aleatorizados. No se puede atribuir la diferencia
a la caja, ni usar estas dos frecuencias como pronóstico.

Los seis niveles intervinieron. Se usaron seis exploraciones breves,
siete ensayos amplios, tres dobles recuentos y cuatro formalizaciones.
La lectura preparatoria no se contó. Cada regla general se acredita
una sola vez. Una revisión de axiomas o un cambio de imports conserva
el número de la prueba.

## Planilla breve

| F4 | Nivel | Marcha | Resultado | Evidencia de la pregunta |
| --- | --- | --- | --- | --- |
| 01 | 0 · Cajón | 4ª | control | [¿Cuándo se separan los dos vecinos de sus fantasmas?](evidencia/01.txt) |
| 02 | 1 · Casa | 3ª | control | [¿Se mantiene la relación de alturas al salir?](evidencia/02.txt) |
| 03 | 2 · Barrio | 2ª | control | [¿Cuántos padres tienen las entradas compatibles?](evidencia/03.txt) |
| 04 | 3 · Ciudad | 3ª | control | [¿Qué relación conservan las dos alturas al salir?](evidencia/04.txt) |
| 05 | 4 · Planeta | 4ª | control | [¿Cuántos hijos prolongan simultáneamente las copias?](evidencia/05.txt) |
| 06 | 5 · Especie | 4ª | control | [¿Queda por debajo de uno toda rotación trasladada de la vuelta de 13?](evidencia/06.txt) |
| 07 | 5 · Especie | 3ª | control | [¿Alguna palabra compatible con un retorno de 5x+1 da una raíz positiva entera en 3x+1?](evidencia/07.csv) |
| 08 | 5 · Especie | 1ª | estructural | [¿Qué ocurre en 3x+1 para cualquier longitud y el mismo número de impares que en una vuelta hermana?](lean/EntreMapas.lean) |
| 09 | 4 · Planeta | 4ª | control | [¿Qué cambia en el denominador al rotar la palabra?](evidencia/09.txt) |
| 10 | 2 · Barrio | 1ª | estructural | [¿Cuándo coinciden los finales de las imitaciones a −5 y −1?](lean/SalidasJuntas.lean) |
| 11 | 1 · Casa | 4ª | muro | [¿Basta comparar directamente el piloto con n−1 hasta 31?](evidencia/11.txt) |
| 12 | 0 · Cajón | 3ª | muro | [¿Cuáles son las primeras reuniones equilibradas en cada terminación de tres bits?](evidencia/12.txt) |
| 13 | 1 · Casa | 4ª | muro | [¿Siempre es menor la visita izquierda tras repetir 110 y salir por 100?](evidencia/13.txt) |
| 14 | 2 · Barrio | 3ª | control | [¿Las otras cuatro familias comparten el umbral y la elección del visitante?](evidencia/14.txt) |
| 15 | 2 · Barrio | 1ª | estructural | [¿Hay una reunión con menor en las nueve primeras salidas del segundo baile?](lean/SegundaVuelta.lean) |
| 16 | 2 · Barrio | 2ª | control | [¿Qué proporción de las nueve clases ya estaba cubierta en el corte 30?](evidencia/16.csv) |
| 17 | 3 · Ciudad | 3ª | muro | [¿Queda ganancia frente a la criba de los 6800 en 46 y hasta 128?](evidencia/17.csv) |
| 18 | 3 · Ciudad | 2ª | control | [¿Se recupera la ganancia de 46 leyendo orígenes físicos?](evidencia/18.txt) |
| 19 | 2 · Barrio | 3ª | control | [¿Se puede cambiar de socio a partir de la novena vuelta?](evidencia/19.txt) |
| 20 | 2 · Barrio | 1ª | estructural | [¿Permite una cita de a con a+1 resolver el origen aun si a>n?](lean/Relevo.lean) |

## Qué cambió de manera comprobable

* La [especie](ESPECIE.md) dio una restricción de peso independiente
  del orden de las paridades. La rotación de una vuelta desmintió la
  primera explicación por tamaño.
* El [barrio](SEGUNDA.md) dio una regla para los relojes, nueve
  progresiones completas por casa en cinco casas y un relevo que
  funciona con un número arbitrario de vueltas, sujeto a condiciones.
* La [ciudad](DESCUENTO.md) permite evaluar la cobertura sin cobrar
  dos veces los aciertos de la misma progresión. La mejora al corte 46
  está en las últimas cifras.

## Cómo se auditaron las decisiones

La [caja](caja.py) se escribió antes de los ensayos. La planilla se
consolidó con las evidencias de ejecución. Al reproducir las decisiones
con sus prefijos, los 20 niveles y marchas cumplen las reglas. Esto
comprueba coherencia de la planilla. No existe telemetría que pruebe
una selección automática en tiempo real para cada tanda.

| Señal registrada | Siguiente decisión |
| --- | --- |
| Sorpresa en 01, 03, 06, 11, 13 y 16 | 3ª en 02, 04, 07, 12, 14 y 17 |
| El reloj de la pareja vuelve en 12 | Subir del cajón a la casa en 13 |
| Tres muros en 11 a 13 | Subir al barrio en 14 |
| Ensayos favorables de 07, 04, 14 y 19 | Lean en 08, 10, 15 y 20 |
| Salir de 1ª | 4ª en 09, 4ª en 11 y 2ª en 16. El próximo paso tras 20 debe salir de 1ª. |

No hubo un recuento existencial sin identificación que forzara bajar
de nivel. Se prueba ese caso con entradas de control que quedan fuera
de la planilla.

## Coste local

Los [tiempos medidos](evidencia/coste.csv) suman 107,58 s de duración
de comandos, con 101,31 s de usuario y 5,94 s de sistema. El máximo
individual fue 4329584 KiB de RSS. Las cuatro compilaciones de las
tandas suman 23,84 s. Son 26,895 s por regla si se reparten también
los demás comandos. Son medidas de la última ejecución exitosa de cada
tanda en el ensayo inicial, con dependencias compiladas. Excluyen
lectura, razonamiento, intentos previos, controles de reproducción y la
recompilación externa en paralelo. El servicio no entregó consumo de
saldo por resultado. No se infiere de los segundos locales.
