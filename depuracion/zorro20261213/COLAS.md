# Leonas y Cabras · Cuánto puede faltar después del último 00

[Cajas](CAJAS.md) · [Empalmes](EMPALMES.md) · [Presupuesto de 00](COSTE.md) · [Control](control_colas.py) · [Resultados](evidencia_colas.txt)

Tomar el mismo T, estados y cajas de [Cajas](CAJAS.md). Desde vecinos positivos se permiten ahora entradas pares simultáneas 00. Si la primera igualdad es equilibrada en el tiempo H, sea j el tiempo **de salida** del último paso 00. Las cuatro cajas siguientes obligan a que exista tal paso. El máximo de H−j es exacto incluso si se exige n impar, ningún retorno equilibrado anterior y Tⁱ(n)≥n hasta H. Se puede alcanzar a plazos H arbitrariamente grandes.

| K | C | Máximo del tramo sin 00 desde un estado de la tabla | Exigiendo que entre por 00 | Máximo desde vecinos |
|---:|---:|---:|---:|---:|
| 6 | ∞ | 12 | 12 | 12 |
| 7 | 53206 | 38 | 36 | 33 |
| 8 | 43648 | 33 | 31 | 21 |
| ∞ | 40444 | 33 | 31 | 21 |

## Prueba del límite

La exclusión sin 00 está en Lean. Un 00 desde sitios distintos no puede ser el paso de fusión. Retroceder desde la fusión hasta j por la tabla positiva de la caja, empezando por (1,1). La tabla contiene todos esos estados. El [control](control_colas.py) calcula L(1,1)=1 y L(e)=1+max L(f) sobre hijos f de e en la tabla. Sólo procesa un estado una vez conocidos todos sus hijos y verifica que no queda ciclo. Así H−j≤L(e) en el estado e de salida del último 00.

Para e=(k,c) la entrada al 00 era (k,2c), que también debe caber. Para cada posible violación del último límite de la tabla reunimos estas entradas y cerramos hacia atrás, ahora **con** 00. Se usan las [inversas con signo](control_reinicios.py), incluyendo k=0, y el padre adicional (k,2c) de (k,c). Se eliminan los estados incompatibles con Cabras, los que salen de la caja y una igualdad equilibrada anterior. Los tamaños iniciales son 0, 12, 379, 431. Las clausuras tienen respectivamente 0, 36, 4031, 3857 estados y ninguna contiene (0,1). La clausura termina incluso en el último caso sin imponer cota artificial a k. Esto excluye los cuatro excesos para todo plazo. Es una prueba con cálculo finito exacto, fuera de Lean.

## Alcanzar los límites sin descenso

En cada fila se lee el par (r,r+1) desde el tiempo local 1. En las salidas siguientes el [control físico](evidencia_colas.txt) verifica pesos finales iguales, primera fusión y distancia exacta desde 00. Las dos últimas cajas comparten salida.

| K | h | r | H−j |
|---:|---:|---:|---:|
| 6 | 55 | 22140327793349959 | 12 |
| 7 | 75 | 16049927424787879690175 | 33 |
| 8 o ∞ | 61 | 1472006953789030368 | 21 |

Para alargar se vuelve al estado (1,−1) como en [Empalmes](EMPALMES.md). Estas tres piezas adicionales caben en (3,188). En las dos primeras el lado izquierdo sigue siendo el de peso mayor al terminar. La tercera deja el izquierdo con peso menor, junto con el estado (1,2) necesario para leer la salida de r par. No hay igualdad ni retorno equilibrado interior.

| h | r | Pasos añadidos | Factor de W | Estado final |
|---:|---:|---:|---:|---|
| 34 | 2778398715 | 33 | α=3²¹/2³³ | (1,−1) |
| 4 | 3 | 3 | β=3/8 | (1,−1) |
| 33 | 4254793723 | 32 | 2α | (1,2) |

Desde el primer paso con n impar se empieza con W=1. Repetir 22 veces la primera pieza. Su pendiente local izquierda es ≥1 en todo prefijo y α>1. Se obtiene 64≤α²²<208. Añadir tantas piezas como se quiera, usando β cuando βW≥64 y α en otro caso. El intervalo [64,208) se conserva porque α<39/32 y (64/β)·39/32=208. Para la salida par añadir la tercera pieza y para las impares pasar directamente a la salida. En (1,2) el sitio de menor peso es v y el otro 3v+2. Se fija v≡r/2 módulo 2^(h−1), por el mismo coeficiente impar de antes.

En las tres piezas adicionales la pendiente local izquierda es ≥1/2 y el máximo de ambos lados <74. En las salidas finales la izquierda es ≥1/40 y el máximo <1700. La identidad de los lados coincide al entrar en cada tramo. Se conserva el control inferior y el superior, pues 64/40>1 y 208·(39/16)·1700<2²⁰. Cada salida contiene al menos un 00 propio, por lo que los anteriores no cambian H−j.

    python3 -B control_colas.py --hasta 24

El programa coteja también el mínimo representante y su primer levantamiento con cero y 24 piezas extras. La prolongación a todo número de piezas se basa en el intervalo invariante y en el transporte afín. El límite local sobre la distancia al final deja abierto cuánto puede tardar un n arbitrario en llegar a un menor.
