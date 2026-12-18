# Controles de las primeras reuniones

[Plazo](PLAZO.md) · [Puentes](PUENTES.md) · [Sesgo](SESGO.md) · [Átomos](ATOMOS.md) · [Paso 37](PILOTO37.md)

## Qué verifica cada control

Los objetos se cuentan en el mapa T positivo con paso impar (3x+1)/2, sin terminar en 1. Se usa el ciclo 1,2 para cortar la enumeración de sitios distintos. Todos los ejemplos se refieren a ese mapa. La lista de [axiomas](evidencia/axiomas_plazo.txt) se obtuvo con Lean 4.32.2 mediante comprobación de núcleo.

* [Protección](lean/Proteccion.lean) prueba el traslado de la legalidad de una inversión al término entero cuando la diferencia contiene suficientes factores 3. La contracción y el caso cero fuerzan el término −1 con presupuesto suficiente. Los desenlaces son el nivel no negativo o, con el corte adelantado y la hipótesis de término admisible, el propio centro.
* [Anclas](lean/Anclas.lean) comprueba **para todo origen y todo reloj** la afirmación de los nueve blancos concretos del apartado 2 de Átomos. La desigualdad de ganancia limita el origen a menos de 32. El núcleo comprueba la tabla hasta la entrada en {1,2} y la prueba inductiva cubre todos los tiempos. También verifica las tres familias del visitante impar y la unicidad condicionada a ausencia de visita al centro y unicidad a la izquierda.
* [Piloto37](lean/Piloto37.lean) comprueba la identidad en el padre, la desigualdad, los pasos y la implicación desde dos exclusiones hacia la primera fecha y la unicidad. No presupone que una visita sea temprana por el hecho de tener un testigo corto.

Las estimaciones probabilísticas, la elección simultánea de los extremos de palabra, las sumas de errores, la parte asintótica y las densidades permanecen en **prueba escrita**. El [presupuesto anterior de niveles](../NIVELES_SIN_TOPE.md), con sus dos programas y su techo 0,494787516527, es un insumo de cómputo externo. No hay una formalización en Lean del teorema de orden de las fechas individuales.

## Cotejo aritmético de los extremos

El [control de puentes](control/puentes.py) obtiene el término C de dos maneras. Evalúa la progresión física en cada clase binaria y lo reconstruye desde −1. Para los pesos máximos usa tanto inversión entera como actualización de todos los términos al añadir una letra. En k=18 hay 2652 puentes críticos antes de los vetos y 20 de ellos cambian al lado derecho por peso. En k=1 el centro y el derecho pueden coincidir en término formal. Se compara el peso y se conserva el centro en empate. Las fórmulas de aditivos y los topes de multiplicidad se cotejan hasta ocho impares y nueve pares adicionales entre todas las clases ternarias. [Cuentas](evidencia/puentes.txt).

El [control de las anclas](control/anclas.py) recorre hasta 65536 por avance y encuentra las seis llegadas fuertes de la tabla. Para cada sitio v con umbral b se obtiene la suma de los cuadrados (ganancia/b)² de los orígenes impares de ese tramo que llegan al presupuesto exacto en su primer paso impar leído desde el origen. Los mayores de 65536 añaden a lo sumo (v/b)²/65536 por comparación con la integral de x⁻². Así [basta tomar E=h+2](evidencia/anclas.txt) en los tres casos, con pérdidas agregadas inferiores a 0,118, 0,168 y 0,143 respectivamente. Este cotejo permite una elección concreta aunque para la prueba baste la sumabilidad.

En el [ejemplo de índice 62 en el padre piloto](PILOTO37.md) se usan dos cálculos independientes, [por paso](evidencia/piloto37.txt) y [por bloque](evidencia/contraste37.txt). Coinciden los nodos, la población cubierta por las inversiones competidoras y el coste de prolongar. Para el resto por encima del número de pares se conservan las dos mayoraciones distintas.

## Un censo con visitantes de reloj ilimitado

El [primer recorrido](control/plazos.cpp) abre en orden los orígenes 1≤n<2²⁹. Antes de insertar n se ha guardado la unión de **todos** los sitios futuros de los anteriores. Al llegar al primero ya presente se conoce J y la parte posterior ya estaba incluida. Por inducción, con inicio en 1 y 2, se han considerado todos los relojes de todos los menores. Si apareciera otra vuelta o no terminara el recorrido dentro del presupuesto, el programa interrumpiría el control. Se marcan los sitios sólo después de las consultas, también cuando el recorrido nuevo llega a uno de los lados. Dₙ se obtiene por otra iteración. Los enteros se verifican antes de multiplicar.

En [las octavas](evidencia/plazos29.csv) la fila con primera columna k cuenta 2ᵏ≤n<2^(k+1). El plazo h es el de la segunda columna. La última columna cuenta h<J₃ y Dₙ≤h+16. En la última octava y h=28 quedan 948697 sin terna de 3094769 orígenes de los padres. Es una muestra finita que incluye valores por encima del rango con margen A de la prueba. Las [910 entradas del piloto](evidencia/piloto29.csv) tienen J₃>⌊log₂ n⌋ en 97 casos. La que más tarda, 535772575, tiene J₃=J=Dₙ=111.

La [tabla de testigos](evidencia/primero29.csv) guarda para cada padre el primer n desde 2¹⁶ con J₃>⌊log₂ n⌋ y el primer n que obtiene el máximo observado de J₃ en ese rango, con los tres relojes de este último. El [segundo recorrido](control/primera_llegada.cpp) reconstruye desde cero el menor origen para los 75214 blancos consultados. De cada origen sólo necesita el tramo hasta la primera caída. Si la primera visita a un blanco pasara antes por un menor, ese menor ya lo visitaría. Se usa el caso separado del ciclo desde 1. Se cotejan los 9743 ensayos hasta los primeros testigos, la fecha y el paso precedente de cada testigo de máximo y las 910 filas del piloto. Los [resultados](evidencia/llegada29.txt) confirman **en los 6800 padres** un ejemplo de J₃>2⌊log₂ n⌋. El menor máximo observado es 62. La maximalidad en el rango la da el primer barrido.

El [diagnóstico por fecha](control/atomos.hpp) exige J₃=J=t+1, peso y descenso del teorema, las divisiones finales, u_h múltiplo de 3 y 2u_h>n. Para j<h comprueba que uⱼ>n y que 2uⱼ no haya sido visitado desde ningún menor. Así desde un menor sólo se llega a u₀ por la rama pura de impares. Hay [26328 ejemplos](evidencia/plazos29.txt) en 4844 padres y en [81 de las 95 fechas de t=16 a 110](evidencia/atomos29.csv). El [cotejo de tablas](control/revisar.py) calcula otra vez la relación del primer ejemplo guardado de cada fecha y la del piloto. Los ceros de esa muestra y las constantes de existencia para fechas y octavas suficientemente grandes se deben distinguir.

## Repetición

Desde esta carpeta, `bash comprobar.sh local` recompila las dependencias, coteja los axiomas y repite los controles pequeños. Para el censo hasta 2²⁹ y su contraste usar `bash comprobar.sh plazos`. Los archivos se generan en un temporal y se comparan con los archivados. Se necesitan Python 3, g++ con enteros de 128 bits y Lean 4.32.2 para el tramo local.
