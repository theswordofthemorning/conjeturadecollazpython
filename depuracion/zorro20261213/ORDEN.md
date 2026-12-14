# Tritonas y Vicuñas · Elegir dónde medir el descenso

[Intercambios](INTERCAMBIOS.md) · [Parejas de cimas](../revision20261210/PAREJAS_DE_CIMAS.md) · [Orden.lean](Orden.lean) · [Control](control_orden.py) · [Datos](evidencia_orden.txt) · [Precisión en dos bases](PRECISION.md)

**Resultado.** En dos familias, la pregunta de inducción vuelve a ser la misma después de intercambiar los lados de un par. Si se compara el siguiente argumento par con el anterior, la fracción sin descenso es 1/24. Si antes de comparar se deshacen los pasos impares que dejan más de cuatro factores de tres, baja a 97/78732. Aparecen tanto ganancias como pérdidas. El nuevo orden funciona en una única inducción fuerte.

## Qué pregunta se cambia de sitio

En positivos usamos T(n)=n/2 en pares y (3n+1)/2 en impares. La relación ∼ permite dos relojes independientes del mapa clásico. Adelantar cualquiera de los orígenes por T preserva ∼ en ambos sentidos. Escribimos P(x) para x∼3x+2, el [vecino derecho de Tritonas](../raton20261212/TRITONAS.md#el-otro-vecino).

Basta demostrar P(x) en el conjunto S de x positivos con 4∣x y 3∣x+1, es decir, x≡8 mod 12. En efecto, [Ratón](../raton20261212/Contraofensiva.lean) sólo pide un menor para n≡3,7 mod 12. Ahí n=2u+1 con u impar positivo y T(n)=3u+2. Durante los pasos impares comunes de (u,3u+2), se mantiene la forma del par. Al llegar al primer argumento par x, se tiene 3∣x+1 porque hubo al menos un paso impar. Si x≡2 mod 4, la pareja se junta en dos pasos. Si x≡0 mod 4 se aplica P(x) y se concluye n∼u.

Aquí se enlaza el resultado de [Vicuñas del 10 de diciembre](../revision20261210/PAREJAS_DE_CIMAS.md#una-regla-que-puede-volver-a-aplicarse-tras-intercambiar-los-dos-caminos). Para x=4a los dos pasos iniciales dan a y 9a+2. La condición de sitio físico a≡2 mod 3 coincide con x∈S. La primera fila de la tabla siguiente corresponde al intercambio de aquella ficha, incluyendo la alternativa de fusión. Se cambia la medida de descenso y se incorpora la segunda fila.

## Dos filas en la misma población

En cada fila se restringe b≥0 a x∈S. Tras L pasos comunes se obtiene (3y+2,y). Para y+1=2ˢq con q impar, al cabo de otros s pasos el argumento par es v=3ˢq−1. Tenemos P(x)⇔P(y)⇔P(v). Se cuenta desde cero y se continúa después de 1.

| L | x | y | b mod 3 | k′=v₃(v+1) | Peso en S |
|---:|---:|---:|---:|---:|---:|
| 6 | 64b+56 | 9b+8 | 0 | s+2 | 1/16 |
| 7 | 128b+108 | 27b+23 | 1 | s+1 | 1/32 |

La última columna sale de fijar L−2 cifras binarias adicionales. Las dos familias son disjuntas. En **su unión** los pesos son 2/3 y 1/3 respectivamente. Los resultados sobre la unión dejan fuera los otros 29/32 de S.

Sea k=v₃(x+1). En cada fila, bajo densidad natural relativa, k=i tiene peso 2/3ⁱ para i≥1. El suceso s=j pesa 1/2^(j+1) para j≥0. Son independientes por el teorema chino del resto, pues y+1 es afín de pendiente impar en b y x+1 lo es de pendiente potencia de dos. Las colas se controlan por sus correspondientes progresiones. No se usa azar en una órbita.

## Elegir un orden que valga en todos los pasos

Si a+1 es múltiplo de tres se puede retirar un factor tres y poner en su lugar un dos. El argumento obtenido es impar y vuelve a a en un paso de T. El segundo sitio del par hace el mismo cambio. Para d≥0 ponemos

    H_d(x)+1 = (x+1)·(2/3)^max(0,k−d).

Es un entero y H_d(x)>0 para x>0. Se tiene P(x)⇔P(H_d(x)). Usamos el mismo d en todo el recorrido. La comparación es H_d(v)<H_d(x). Sin deshacer ningún paso se compara directamente v<x.

Para probar el umbral se pone

    D = L+s+max(0,k−d)−max(0,k′−d).
    (H_d(v)+1)/(H_d(x)+1) = (3/2)^D · (x+B)/(81(x+1)),
    B = 8 en L=6 y B = 52/9 en L=7.

Se obtiene sustituyendo y+1 en la tabla. A D=10 el primer factor incluyendo el divisor 81 es 729/1024. Incluso en el mínimo x de cada fila el cociente completo es menor que uno. A D=11 el factor es 2187/2048 y el cociente es mayor que uno. Por monotonía hay descenso **si y sólo si D≤10**. Sin corrección D=L+s, como en [la primera reducción](INTERCAMBIOS.md#una-reducción-con-466-restos).

Con d=4, poner m=L−4 y r=min(s,m). Entonces D=L+r+max(0,k−4). Para decidir si **falta** descenso basta este cuadro.

| L | Condición binaria | Condición ternaria para que falte |
|---:|---|---|
| 6 | s=0, s=1, s≥2 | k≥9, k≥8, k≥7 respectivamente |
| 7 | s=0, s=1, s=2, s≥3 | k≥8, k≥7, k≥6, k≥5 respectivamente |

Se necesitan como máximo **10 cifras binarias y 9 ternarias de x**. Las dos precisiones son necesarias para este veredicto sobre la unión. En L=7, a k=5, las clases s=2 y s≥3 coinciden en 9 cifras binarias. En L=6 con s=0, k=8 y k≥9 coinciden en 8 cifras ternarias. Se pueden fijar las cifras de la otra base al mismo tiempo. La comparación anterior exigía 11 cifras binarias, además de la condición de entrada en S.

## Comprobación del orden y de las pérdidas

| d | Sin descenso en L=6 | En L=7 | En la unión |
|---:|---:|---:|---:|
| 0 o 1 | 1/729 | 1/81 | 11/2187 |
| 2 | 1/729 | 2/243 | 8/2187 |
| 3 | 2/2187 | 7/1458 | 29/13122 |
| **4** | **7/13122** | **23/8748** | **97/78732** |
| Sin corrección | 1/32 | 1/16 | 1/24 |

Para 0≤d≤4, D=L+min(s,d+L−8)+max(0,k−d). El fallo equivale a k≥11−L+d−min(s,d+L−8). Sumar las colas geométricas de k en cada capa de s da la tabla. Para d≥5 falla toda la rama L=7, s≥4, de peso 1/48 en la unión. Por tanto d=4 minimiza la fracción sin descenso **en esta familia de órdenes enteros y para estos pesos**.

Cruce sobre los 314928 restos de la unión módulo 2¹¹·3⁹. Las filas son el descenso anterior y las columnas el descenso de H₄.

| | Baja H₄ | No baja H₄ |
|---|---:|---:|
| Baja el argumento par | 301508 | 298 |
| No baja el argumento par | 13032 | 90 |

Por ejemplo, x=4088 lleva a v=6560, pero sus representantes son 4088 y 1295. Ocurre al revés en x=24056, que lleva a v=11420 mientras los representantes pasan de 7127 a 7613. En los dos ejemplos v es múltiplo de cuatro y la fusión inmediata no interviene. Escoger en cada flecha la comparación que baja dejaría 90 casos en la tabla. Eso requeriría probar que se pueden alternar los órdenes sin circularidad.

## Qué demuestra Lean

[Orden.lean](Orden.lean) formula el fallo de H₄ como `Borde x y m`. Se pide algún r≤m con 2ʳ∣y+1 y 3^(11−m−r)∣x+1. El r máximo admisible facilita más la divisibilidad por tres, así que es el mismo cuadro de arriba. `Pendiente` incluye el exterior de las filas y esos bordes.

El teorema `reduccion` demuestra que Collatz equivale a P(x) para x∈S que cumplen `Pendiente`. La inducción opera en el entero z del que se parte, con 3∣z+1 y, si z es impar, 81∣z+1. Si j pasos impares llevan de z al siguiente argumento par x, se tiene j≤max(0,k−4). En la salida se toma w tras r=min(s,m) pasos impares desde y. Si faltan pasos para llegar a v, ya se tiene 81∣w+1. En caso contrario w es par y 3∣w+1. Así w es una entrada válida. Fuera del borde, L+r+j≤10 y la comparación da w<z. Esta versión admite también partir de x directamente.

El teorema `seleccion` permite [dos exclusiones adicionales](PRECISION.md). Los once controles de axiomas de Lean 4.32.2 usan como máximo `propext`, `Classical.choice` y `Quot.sound`. La optimización entre d, las densidades y la necesidad de cifras están demostradas por escrito. El control evalúa directamente el par en el módulo común y contrasta las reglas en las dos unidades ternarias y hasta k=64 como borde adicional.

Después de [compilar las dependencias de Intercambios](INTERCAMBIOS.md#alcance-de-la-comprobación), en la carpeta de esta nota y con el mismo LEAN_PATH temporal.

```bash
lean -o "$LEAN_PATH/Intercambios.olean" Intercambios.lean
lean -o "$LEAN_PATH/Orden.olean" Orden.lean
python3 -B control_orden.py --hasta 13 --maximo 64 --salida "$LEAN_PATH/orden.jsonl"
cmp "$LEAN_PATH/orden.jsonl" orden_20261213.jsonl
```
