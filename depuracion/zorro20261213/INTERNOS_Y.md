# Ratón, Leonas, Cigarras y Vicuñas · Enlaces entre apoyos perdidos

16 de diciembre de 2026 · C84, B75 y A74 · [Antecedentes](ANTECEDENTES_Y.md) · [Cadenas](CADENAS_Y.md) · [Evidencia](evidencia_derechas.txt)

En positivos, T(a)=a/2 al par y (3a+1)/2 al impar, incluso después de 1. En la [red de huellas](RED_HUELLAS.md) se admiten xₖ=9k+2 e yₖ=81k+20 con 0≤k<L=2ʰ⁺¹, códigos 2k y 2k+1, y fechas de 0 a H. Sea w el menor [código elegido](INDUCCION_IMPARES.md) de una componente, K=⌊w/2⌋. Sus apoyos perdidos son los yₘ de esa componente con m<K.

## Caminos y ciclos

Pedir H≥D(h) y H≥13, en particular H≥⌊6h/5⌋ para h≥13 según el [plazo de las fuentes](PLAZO_FUENTE.md). Trazar n→m si el primer regreso de yₙ a un x da yₘ y ambos son apoyos perdidos de w.

Si m es apoyo perdido y existe ese antecedente yₙ con n<K, también es apoyo perdido. En efecto, está admitido y el [máximo de la fecha](ORDEN_REGRESO.md#máximo-de-las-fechas-de-regreso) es E+8≤13 para E=ν₃(4m+1)≤5. Los dos lados comparten una hoja de yₘ. Véase [InternoY.hereda](InternoY.lean).

Hay a lo sumo una salida por unicidad del primer regreso y a lo sumo una entrada por la [exclusión de la pareja](ANTECEDENTES_Y.md#aplicación-a-un-apoyo-perdido). Al seguir sucesores y predecesores en el conjunto finito se obtienen caminos, incluidos puntos aislados, o ciclos dirigidos sin ramas. Un ciclo daría una órbita periódica de T que contiene yₙ≥20 y por tanto distinta de la de 1. **La clasificación no descarta los ciclos.** Tampoco tiene por qué conectar entre sí todos los apoyos de la componente original.

## Las dos filas interiores

Escribir 4m+1=3ᴱv con 3∤v, Q=2ᴱ⁺²v. Sea l el menor índice izquierdo que regresa a yₘ. Por el [orden](ORDEN_REGRESO.md#los-dos-menores) y la [restricción de reloj](APOYO_OMITIDO.md#la-restricción-ternaria), w≤V(l)≤2l y 9l+3 es 3Q o 6Q. Aquí V(l)=2⌊l/9⌋+1 si l≡2 módulo 9 y 2l en otro caso.

En las [seis filas inversas](ANTECEDENTES_Y.md#seis-ecuaciones), p=0 haría l=9n+2 y V(l)=2n+1<w. Con p=2, 81n+36≥72Q y 9l+3≤6Q dan n>l, imposible. Queda p=1. En la primera de las filas restantes Q≡2 módulo 3 y 9l+3=6Q. En la otra Q≡1 módulo 3 y 9l+3=3Q. Sustituir en w≤2l da las cotas siguientes, formalizadas en [InternoY.ramas](InternoY.lean).

| c | Ecuación | Cota | Fecha t |
|---:|---|---|---|
| 0 | 27n+8=4Q | w≤9n+2 | E+6 |
| 1 | 27n+8=8Q | 4w≤9n | E+7 |

En ambas n≡8 módulo 16. La ecuación equivale a 27n+8=2^(E+4+c)v. Con r=E+2+c, b=1−c, a=(81n+20)/4 se tiene a+1=2ʳ·3v, con 3v impar. La ficha certifica la fecha del primer regreso aun sin imponer pertenencia a la red. [ArcoY.interno y fecha](ArcoY.lean) distinguen ambos sentidos.

El [giro derecho](GIRO_Y.md) extiende estas fórmulas a E arbitrario. La información de sus hojas permite [recortar intermedios](PLAZO_PAR_Y.md).

## Las doce progresiones

Sea D=2ᵗ y M=3ᴱ⁺³. Para E entre 0 y 5 y c entre 0 y 1, la ecuación anterior y 4m+1=3ᴱv implican

    Dm + D/4 = Mn + 8·3ᴱ.

Como M es impar, n está en una sola clase módulo D. Para **q entero no negativo** las soluciones exactas del tipo son n=n₀+Dq, m=m₀+Mq. La primera solución de cada fila satisface las dos ecuaciones con v impar no múltiplo de tres. Levantar q unidades añade 108q a v. [TablaArcoY.tabla](TablaArcoY.lean) prueba esta parametrización.

| i=2E+c | E | c | t | n₀ | m₀ | D | M |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 6 | 24 | 10 | 64 | 27 |
| 1 | 0 | 1 | 7 | 72 | 15 | 128 | 27 |
| 2 | 1 | 0 | 7 | 8 | 5 | 128 | 81 |
| 3 | 1 | 1 | 8 | 168 | 53 | 256 | 81 |
| 4 | 2 | 0 | 8 | 40 | 38 | 256 | 243 |
| 5 | 2 | 1 | 9 | 232 | 110 | 512 | 243 |
| 6 | 3 | 0 | 9 | 488 | 695 | 512 | 729 |
| 7 | 3 | 1 | 10 | 104 | 74 | 1024 | 729 |
| 8 | 4 | 0 | 10 | 616 | 1316 | 1024 | 2187 |
| 9 | 4 | 1 | 11 | 1384 | 1478 | 2048 | 2187 |
| 10 | 5 | 0 | 11 | 360 | 1154 | 2048 | 6561 |
| 11 | 5 | 1 | 12 | 872 | 1397 | 4096 | 6561 |

Estas filas generan regresos efectivos. [El corte por escala](CADENAS_Y.md) elimina la última como enlace interno. Ser un regreso de una fila admisible tampoco asegura que w sea mínimo.
