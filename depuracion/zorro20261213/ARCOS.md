# Ratón y Leonas · Extremos de dos colores bajo un giro

15 de diciembre de 2026 · [Aplicación a las reuniones](MULTIPLICIDAD_BANDA.md)

El círculo se mide en vueltas, con longitud total 1. Colorearlo con una función f de valores 0 y 1 constante a trozos, con intervalos cerrados a izquierda y abiertos a derecha. Suponer presentes los dos colores. Hay 2r cambios, r entradas al color 1 y r salidas. Llamar m a la longitud del color menos abundante. Para un giro de ángulo α, sea ε la longitud total donde f(x) y f(x−α) difieren.

**Lema.** Se cumple al menos una de estas condiciones.

1. m ≤ rε.
2. Existe un entero h entre 1 y r con ‖hα‖ ≤ ε, donde ‖·‖ mide la distancia al entero más próximo.

Es una disyuntiva válida también para giros racionales. Cuenta la longitud total del desacuerdo una sola vez, aunque los extremos individuales estén muy cerca.

## Demostración

En cada salto original x de signo s=±1 dibujar una arista entre x y x+α. Si s=+1 va hacia x+α y si s=−1 va hacia x. Entonces sale de un salto positivo de f(x)−f(x−α) y entra en uno negativo, contando las contribuciones **antes** de cancelarlas.

Formar el segundo grupo de aristas así.

- Cuando dos contribuciones opuestas coinciden, unirlas a coste cero.
- La diferencia de las dos funciones sólo toma los valores 0, 1 y −1. Cada arco maximal constante de valor 1 o −1 tiene una contribución en cada extremo de signos opuestos. Unirlas al coste de la longitud de ese arco. En un cambio directo de 1 a −1 hay dos contribuciones negativas, una para cada arco. Lo análogo vale en el sentido inverso. Si la diferencia es idénticamente cero, ya se emparejó todo. Por integral cero nunca es una constante no nula.
- Orientar cada pareja desde la contribución negativa hasta la positiva.

El coste total del segundo grupo es ε. Cada contribución individual tiene exactamente una entrada y una salida. Se obtienen circuitos que alternan los dos grupos. Recorrer uno y sumar +1 por cada giro directo y −1 por cada giro inverso. Si el saldo es t, entonces |t|≤r y ‖tα‖ no supera el coste del circuito, pues el desplazamiento total es cero módulo 1. Un solo t distinto de cero prueba la segunda alternativa.

Queda el caso de saldo cero en todos los circuitos. En cada uno, iniciar un contador entero en cero y cambiarlo sólo al recorrer un giro, según su signo. Para cada nivel j se cruza de j a j+1 tantas veces como de j+1 a j. Emparejar esos cruces en cualquier orden. El extremo **original** del giro directo está al nivel j, y el original del inverso también está al nivel j. Entre ambos, los giros se cancelan y sólo queda un desplazamiento cuya distancia al entero más próximo no supera el coste del circuito.

Así quedan emparejadas las r entradas con las r salidas originales a distancia a lo sumo ε por pareja. Entre cada pareja colocar el arco más corto, con signo positivo si al recorrer el círculo en sentido positivo va de la entrada a la salida y negativo si va de la salida a la entrada. La suma de los indicadores con signo tiene los mismos saltos que f. Fuera de la unión de estos arcos, f es por tanto constante. Si la unión cubre el círculo, la desigualdad es inmediata. En ambos casos m≤rε. Esto termina la prueba.

## Contraste independiente

[control_multiplicidad.py](control_multiplicidad.py) enumera directamente las funciones binarias no constantes sobre 2 a 16 celdas iguales y cada giro no nulo de la misma cuadrícula. Mide m, r y ε mediante conteo y comprueba la disyuntiva sin construir los circuitos. Incluye coincidencias exactas, periodos menores que la cuadrícula y cambios directos de signo. Los [1 834 772 casos](evidencia_multiplicidad.txt) son una comprobación finita. La prueba del lema es escrita.
