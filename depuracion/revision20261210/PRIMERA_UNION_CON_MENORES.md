# Vicuñas. La primera baldosa visitada por un menor en cada una de 99 999 rutas

Para cada origen x entre 2 y 100 000 se buscó el primer j≥0 tal que Tʲ(x)=Tʰ(a) para algún 1≤a<x. El reloj h del visitante puede tomar cualquier valor. Todas las órbitas del rango llegan al ciclo 1,2, de modo que se conoce su recorrido completo. El mapa T cuenta un paso por cada división par o por cada operación impar (3n+1)/2.

| Momento de la primera visita | Orígenes |
|---|---:|
| En el propio x | 46 858 |
| Después de salir y antes de bajar de x | 4262 |
| Al bajar por primera vez de x | 48 879 |
| Total | 99 999 |

En total, 51 120 recibieron visita antes del descenso. Ninguna primera cita puede quedar después del descenso, pues el propio valor menor también cuenta como origen en su reloj cero. El mayor j del rango es 135. Desde 35 655, la primera cita sucede en 29 405, al que llega 19 603 en un solo paso. Los sucesivos récords estrictos (x,j) son (3,4), (7,7), (27,59), (703,81) y (35655,135). En 367 una visita en el paso nueve permite ver las dos ramas a mano. [Ejemplos y ventanas](VENTANAS_SIN_MENORES.md).

El primer cálculo añade las órbitas por orden de semilla y se detiene en cuanto encuentra un sitio marcado. Todos los pasos posteriores ya pertenecen a una ruta anterior. El segundo cálculo ordena los sitios por su distancia al 1 y propaga el menor origen de cada rama hacia la raíz. Se incluye explícitamente la visita de 1 a 2. En cada origen, el segundo cálculo comprueba la ausencia de cualquier menor en todos los sitios previos y el menor visitante en la primera cita. El plazo de ejecución aborta un camino sin resolver. Se cerraron los 159 036 sitios de la unión. Es un conteo exacto de este rango. El [censo de todas las parejas](PRIMERAS_INTERSECCIONES.md) usa otro denominador. [Código](cotejar_primera_union_con_menores.py) y [evidencia](evidencia_primera_union_con_menores.txt).
