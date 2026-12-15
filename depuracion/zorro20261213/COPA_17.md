# Ratón y Leonas · Las primeras ternas tras la salida

15 de diciembre de 2026 · [Barrera por la posición de los pares](BARRERA_SALIDA.md) · [Tandas](TANDAS.md) · [Recuentos](evidencia_copa17.txt) · [Las firmas](firmas_copa17_20261215.jsonl)

**En las rachas largas la primera terna afín aparece en el paso 17 desde la salida.** Hay dos palabras posibles. En una de ellas los dos lados juntos cubren 4005 clases donde la fórmula directa aún falla. En la otra cubren 5015, de las cuales 1915 ya tienen fórmula directa. Cada combinación de padre y palabra representa una progresión infinita. El resultado da encuentros con menores en el sentido de la [copa](../../FASE_2_RATON_CON_COLLATZ.md#la-copa-y-las-uves).

## Una tabla para los tres sitios

Se usa [la notación de la barrera](BARRERA_SALIDA.md#qué-se-compara-para-un-mismo-origen). En cada padre pendiente módulo 589824 se fija la longitud s de la racha impar desde el tiempo 16. En la salida x=W−1 con W=3ˢq impar. Se leen h≥1 pasos de T, con u impares, E=h−u pares y sitio final z. El corte completo es H=16+s+h y el exponente del centro es P=peso_H(n)+2. Suponer **s≥4E+22**. Para comparar toda la tabla hasta h=21 basta fijar una misma s≥106. Para los primeros 17 pasos basta s≥90.

Escribir z=3l+c con c igual a 1 o 2. El centro parte de −1 módulo 3 y no entra en 0 módulo 3. Se comparan F, que exige un visitante menor afín al centro, y C_c, que exige simultáneamente visitantes menores a l y a 3z+c. Cada uno tiene su propio reloj y su propia pendiente, y los tres objetivos usan la misma progresión del origen.

Poner D=2ʰ(z+1)−3ᵘW y δ=(2−c)2ʰ. El nivel k debe ser positivo y [estar admitido](BARRERA_SALIDA.md#el-criterio-por-vecinos) en el padre. Los visitantes pasan por Yₖ=W/3ᵏ−1. Si el visitante lee v impares en los últimos h pasos, la siguiente tabla da todo lo que hay que comprobar.

| Objetivo | Exponente | Valor final desde Yₖ | v | Término aditivo de su palabra |
|---|---:|---:|---:|---:|
| Centro | P | z | u+k | D |
| Izquierdo | P−1 | l | u+k−1 | (D+δ)/3 |
| Derecho | P+1 | 3z+c | u+k+1 | 3D−δ |

**Por qué se exige el mismo origen.** [El criterio de los lados](CriterioLados.lean) separa h+1 pasos del visitante, uno antes de lo que hacía la prueba del centro. En el corte 16+s−1 la referencia tiene factor 2q. Tras una entrada impar queda 3^(s−k)q−1 en el corte 16+s. Esta elección permite usar u, u+1 y u+2 en una misma prueba, incluso si u=0. Los [dos lados](DosLados.lean) cumplen el intervalo de error necesario porque 2ʰ≤2D y 3D≤3ʰ. En los tres objetivos se tiene una equivalencia. Esto agota las visitas afines de pendiente y reloj fijos en el corte indicado.

**Por qué basta guardar D y u.** Al leer el primer par se tiene (D,u)=(1,0). Tras i entradas, añadir un par transforma el estado en (D+2ⁱ,u) y añadir un impar da (3D,u+1). Cada palabra determina un único resto impar W módulo 2ʰ por W≡−D·3^(−u). Recíprocamente las paridades durante h pasos están fijadas por ese resto. Se puede ver por inducción, ya que levantar una palabra de longitud i en 2ⁱ cambia la entrada siguiente en una potencia impar de tres. Son 2^(h−1) restos.

El término y el peso de cada fila determinan el resto del posible vecino. Por ejemplo, en la izquierda, 3D_izq≡D módulo 2ʰ y v=u+k−1, de modo que −D_izq·3^(−v)≡W·3^(−k). En la derecha vale la misma relación. Si existe la palabra indicada, pertenece precisamente al vecino del centro elegido. La igualdad exacta de los términos aditivos y la de los coeficientes dan el sitio, sin margen de error. Esto permite clasificar los tres objetivos en una sola tabla.

## Las dos salidas del paso 17

No hay una pareja de lados hasta h=16 inclusive. En h=17 el único D del centro que admite las dos palabras laterales es 472851. Las posibilidades antes de aplicar la disponibilidad del padre son las siguientes. Los niveles de una misma celda son alternativas.

| W módulo 131072 | u | k al centro | k a la izquierda | k a la derecha | F | C₂ | C₂ adicional |
|---:|---:|---|---|---|---:|---:|---:|
| 11111 | 7 | Ninguno | 1, 2 | 3, 4 | 0 | 4005 | 4005 |
| 33333 | 6 | 1 | 2, 3 | 4, 5 | 1915 | 5015 | 3100 |

La primera palabra tiene E=10 y requiere s≥62 para aplicar el criterio en ese corte. La segunda tiene E=11 y requiere s≥66. Para el mínimo de 17 frente a todas las palabras anteriores se usa la hipótesis uniforme s≥90.

Se ve la relación sin enumerar los orígenes. Poner U=129591+2¹⁷t. En la primera salida W=3⁴U y en la segunda W=3⁵U. Con el mismo parámetro t, los tres sitios aumentados son A, 3A, 9A, donde A=58383+3¹⁰t. La escala extra de tres de la segunda entrada se compensa con un impar menos. Los términos aditivos laterales son 157617 y 1418553.

En cada padre escribir n=r+589824b. Los tres requisitos de pertenencia al padre, divisibilidad por 2ˢ de T¹⁶(n)+1 y resto W seleccionado fijan una progresión de paso 589824·2^(s+17). En ella t avanza con paso impar 3^(p+s−j) para j=4 o 5. Eso explica que las dos salidas den la misma expresión final y que no se pueda mezclar un visitante de una progresión con otro de la segunda.

## Duración de la ventaja

Supongamos que en H hay C₂ y falta F. Poner z+1=3·2ᵃb con b impar. Para cada 1≤k≤E, escribir v=pesoₕ(Yₖ), V=Tʰ(Yₖ) y d=v−u−k. Es suficiente comprobar, cuando d>0,

    V+1 ≥ 3ᵈ(z+1).

Equivalentemente, D_del_vecino≥3ᵈD. Esta prueba admite incluso niveles que el padre no tenga. [DemoraCopa](DemoraCopa.lean) demuestra entonces que el primer corte directo es **H+a+2**. En ese lema basta s≥4E+21 una vez conocidos los visitantes y la ausencia de F.

1. Si F aparece en H+a, la rigidez fuerza el encuentro con algún vecino y d es el número de pares del vecino durante esos a pasos. La cantidad de pares del centro se conserva. La [cota de los términos aditivos](RigidezDemora.lean) exige V+1≤3ᵈ(z+1), con igualdad sólo para d=0. La condición anterior descarta d>0. Con d=0 los sitios ya coincidían en H.
2. La entrada del centro en H+a es par y vale 2 módulo 3. El nuevo destino al leerla es 1 módulo 3. En un encuentro simultáneo el vecino sólo puede llegar por un último paso par. Por tanto ya habría coincidido un paso antes. La persistencia de F descarta todos los plazos anteriores.
3. La terna da la visita en el siguiente paso mediante [la elección del lado](CorteExacto.lean). Se preservan los pesos y la pendiente del visitante.

Entre los pasos 17 y 21 hay 68 palabras C₂ antes de filtrar por padre. Todas satisfacen la comparación de alturas. En cada progresión donde la terna añade cobertura, a tiene densidad relativa 2^(−j−1) en a=j porque (z+1)/3 avanza en una potencia impar de tres. La espera media es tres y no hay un máximo común. En una fila C₁ sin F, el plazo adicional es uno. Si l es impar el centro es par y coincide al siguiente paso con el izquierdo. Si l es par el centro es impar y coincide con el derecho. En ambos casos se compensa la diferencia de peso.

## Recuentos y alcance

Para cada h el universo consiste en un voto por padre y resto impar de W módulo 2ʰ. Los índices h miden sólo el tramo posterior a la primera racha. Los recuentos de h distintos se solapan al levantar una misma palabra. La última columna es la ganancia frente a F en esa fila.

| h | Universo | F | Alguna terna | Ambas | Sólo terna |
|---:|---:|---:|---:|---:|---:|
| 16 | 222 822 400 | 42 530 734 | 0 | 0 | 0 |
| 17 | 445 644 800 | 86 724 562 | 9020 | 1915 | 7105 |
| 18 | 891 289 600 | 176 673 571 | 36 080 | 7660 | 28 420 |
| 19 | 1 782 579 200 | 359 545 806 | 63 140 | 13 405 | 49 735 |
| 20 | 3 565 158 400 | 731 227 466 | 108 240 | 22 980 | 85 260 |
| 21 | 7 130 316 800 | 1 486 265 934 | 238 204 | 49 790 | 188 414 |

En h=21 se recupera el conteo previo de [ocho vecinos](RIGIDEZ_SALIDA.md#el-ensayo-de-21-pasos-agota-f-en-la-cola). La ventaja de la terna en esa fila es pequeña en densidad, aunque ya decide el enlace a un menor en familias para las que ningún corte directo fijo basta. Sigue abierta la llegada de esos menores a 1.

## Reproducción

Lean 4.32.2 verifica la reducción a niveles, las condiciones de ambos lados y el lema general de demora. Sus dependencias impresas están contenidas en propext, Classical.choice y Quot.sound. La clasificación de las palabras, la tabla de admisión por padre y los recuentos son cálculos enteros externos a Lean. [El primer control](control_copa17.py) guarda para cada D los pesos posibles y cruza las máscaras. [El segundo](verificar_copa17.py) recorre T desde todos los W impares. Para cada k eleva el centro al representante divisible por 3ᵏ y compara directamente los tres sitios y los pesos. Revisa además las progresiones de bloques de la [barrera](BARRERA_SALIDA.md). Para las ausencias por padre se usa [la comprobación independiente en el corte 28](control_anclas.py).

En [las firmas](firmas_copa17_20261215.jsonl), cada terna guarda W, D, u, c y las tres máscaras en orden centro, izquierda, derecha. El bit k−1 representa el nivel k. Cada fila de firmas añade la frecuencia a esas tres máscaras. Los votos están en orden ninguna, F, copa, ambas. [El contraste de los dos restos](clases_copa17_20261215.jsonl) conserva el mismo padre y W módulo 2¹⁷ en los dos plazos 16 y 17.

Tras [compilar la barrera](BARRERA_SALIDA.md#reproducción), desde esta carpeta y con NumPy para la segunda lectura, ejecutar lo siguiente.

```bash
for i in CriterioLados DosLados DemoraCopa
do
    lean -o "$i.olean" "$i.lean" || break
done
tmp=$(mktemp -d)
printf 'import QuinceMenos\n#eval QuinceMenos.pendientes\n' > "$tmp/Lista.lean"
lean "$tmp/Lista.lean" > "$tmp/pendientes.txt"
python3 -B control_copa17.py --salida "$tmp" --tope 21
cmp "$tmp/firmas_copa17_20261215.jsonl" firmas_copa17_20261215.jsonl
cmp "$tmp/clases_copa17_20261215.jsonl" clases_copa17_20261215.jsonl
python3 -B verificar_copa17.py --directorio . --pendientes "$tmp/pendientes.txt" --base ../../afirmaciones.db
```

En h=22 aparece [una palabra que incumple SinVentaja](DIFERENCIA_SALIDA.md#cuatro-palabras-de-salida). Se mantiene la fecha H+a+2. Para cada terna, aun fuera de estos padres, se puede [decidir si hay un plazo común de F](ARBOL_FINITO.md).
