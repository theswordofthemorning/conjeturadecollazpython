# Últimos pasos de dos primeras llegadas próximas

[Desfases](DESFASES_DE_MARCA.md) · [Precisión de los prefijos](PrecisionEntrada.lean) · [Impares en los finales](SepararEntradas.lean) · [Discrepancias en Lean](ParidadesEntrada.lean)

En los enteros positivos usamos T(x)=x/2 en pares y (3x+1)/2 en impares. Denote x_b(t)=T^t U(b), con U(b)=(9^b−1)/8 para b≥1. Sea s_b(t) el número de entradas impares en los pasos 0,…,t−1. Se cuenta cada paso de T una vez. Los recorridos se pueden prolongar después de visitar 1.

Fije un destino y≥1. Sean t y t+d las fechas de primera visita a y desde U(b) y U(c) respectivamente. Se exige 1≤d≤D. Se comparan los dos finales hacia atrás, con la entrada a distancia r≥1 dada por x_b(t−r) y x_c(t+d−r). El extremo y queda fuera.

**Para cada D y cada n hay un k que sólo depende de y,D,n tal que, si t≥k, las paridades difieren en al menos n de las posiciones 1,…,k.** En particular, si el destino recibe primeras llegadas arbitrariamente tardías a distancias acotadas, el número de discrepancias entre sus finales crece sin cota. Esto vale también para y=1. No se exige que la órbita del destino sea inyectiva.

La prueba da además dos controles.

* **Fusión tardía.** Hay un L(y,D) tal que las trayectorias alineadas al final no tienen el mismo sitio a ninguna distancia L≤r≤t. Pueden recorrer juntas como máximo una cantidad acotada de pasos antes de la primera llegada.
* **Pasos impares.** Se puede exigir que uno de los dos recorridos tenga al menos n impares entre sus últimos k pasos, aumentando k si hace falta.

Se han comprobado las tres afirmaciones en Lean 4.32.2 sin usar Pandas ni Cigarras. Los plazos son existenciales. Se usan primeras visitas. Dar vueltas en un ciclo permite repetir un final y falsearía la conclusión.

## Precisión uniforme lejos del final

Para cualquier entero M≥1 hay N=N(y,M) tal que, si t es una primera visita a y y u+N<t, se cumple

    M/(M+1) ≤ 8·2^u x_b(u) / 3^(2b+s_b(u)) ≤ (M+1)/M.                (1)

Para cada altura A, las entradas anteriores a los últimos N pasos son ≥A para N suficientemente grande. Si un z<A alcanza y, elija una de sus fechas de visita. La aparición de z a más de esa distancia del final daría una visita anterior a y. Si nunca alcanza y, tampoco aparece. Se toma el máximo de un número finito de fechas. Esta elección no da un algoritmo para descartar los z que no alcanzan y.

La primera llegada garantiza que sus entradas son distintas. Por el [coste de un tramo simple](CLASES_DE_MARCA.md#el-error-acumulado-antes-de-un-encuentro), el logaritmo de la razón con 8x_b(u)+1 en lugar de 8x_b(u) está acotado por 206·2^(99−m) cuando las entradas son ≥2^(100m). Elija m que haga esta cota menor que ln(1+1/M) y A≥máx(M,2^(100m)). Para el otro extremo use 2^u x_b(u)≥3^s_b(u) U(b) y 3^(2b)=8U(b)+1. Así se obtiene (1) en [precision_entrada](PrecisionEntrada.lean).

## Separar dos productos con el mismo factor

Suponga que X e Y son positivos, ambos unidades módulo tres y 3·máx(X,Y)≤M. Si FX/3^p y FY/3^q cumplen (1) para un mismo F>0, entonces X=Y. En efecto, al dividir y cancelar la menor potencia de tres, se comparan dos enteros a,b con

    M² b ≤ (M+1)² a,      M² a ≤ (M+1)² b,

donde a es X o Y y b es el otro multiplicado por una potencia de tres. Como (2M+1)a<M², la primera desigualdad excluye b≥a+1. Ahora b≤a y la segunda excluye a≥b+1. Al ser unidades, la potencia sobrante vale uno. [iguales_potencias](SepararEntradas.lean).

Si los dos caminos coincidieran a distancia r>N(y,3·2^D), en (1) se tomarían X=1, Y=2^d y F igual a ocho veces el sitio común multiplicado por 2^(t−r). Resultaría 1=2^d. Es la fusión tardía.

## No pueden limitarse a dividir entre dos

Fije j≥D y considere X=x_b(t−j), Y=x_c(t+d−j). Se cumple X,Y≤2^j y. Ambos son unidades módulo tres porque U(b) y U(c) lo son y T conserva esta propiedad. Tome M=3·2^(2j)y y k=j+N(y,M)+1.

Si para t≥k ambos tramos de distancias j+1,…,k fueran enteramente pares, los sitios a distancia k serían 2^(k−j)X y 2^(k−j)Y. En (1) para esos sitios se cancelan las divisiones y queda el factor común F=8·2^(t−j) con X y 2^d Y. La separación obliga X=2^d Y. Así desde X se pasa a Y en d pasos. Como j≥d, la primera trayectoria acredita que desde Y se alcanza y en j−d pasos. En la segunda esto adelantaría la llegada en d pasos, una contradicción.

Por tanto hay un impar en esa banda de al menos uno de los recorridos. Reiniciar el argumento con j igual al k obtenido produce tantas bandas disjuntas como se quiera. Es la prueba de [impares_finales](SepararEntradas.lean).

## Por qué tienen que discrepar las paridades

Dada una posición de corte j, auméntela si hace falta hasta J≥máx(j,L). Elija k≥J tan grande que entre los dos finales de longitud k haya al menos 2·2^J y+2J+1 impares. Se puede hacer por el apartado anterior y rige para todos los t≥k.

Si las dos palabras fueran iguales en las distancias J+1,…,k, partirían de sitios distintos en k por la fusión tardía. Sea s el peso de la palabra común. El valor absoluto de la diferencia al llegar a la distancia J es un múltiplo positivo de 3^s. Se prueba paso a paso. La diferencia es par en cada entrada, el factor acumulado de tres es impar y al dividir la diferencia entre dos se conserva ese factor. Un paso impar añade otro tres. Los sitios finales a distancia J son ≤2^J y, de modo que s≤2^J y. A lo sumo habría 2·2^J y+2J impares, una contradicción.

Así hay una discrepancia nueva entre las distancias j+1 y k. La iteración formal en [paridades_finales](ParidadesEntrada.lean) prueba el resultado para cualquier n, incluida la cota trivial n=0.

## Contraste finito

Se recorrieron 1≤b≤512 con plazo 12000, 1≤d≤64. Para y=1 los 512 centros llegan en 53 fechas distintas. Hay 1401 pares de índices ordenados por su primera fecha que cumplen la restricción sobre d. La tabla da el menor k en esa muestra que funciona para todos los pares con t≥k.

| Discrepancias exigidas | k | b,c que impiden k−1 | t,t+d |
|---:|---:|---:|---:|
| 1 | 66 | 27,35 | 487,525 |
| 4 | 71 | 13,12 | 254,273 |
| 8 | 85 | 27,35 | 487,525 |

En el primer par, 47 y 142 tienen paridades distintas a distancia 66 y se reúnen en 71. Comparten las últimas 65 entradas. [EjemploEntradas.lean](EjemploEntradas.lean) certifica esas fechas y la primera discrepancia. Los mínimos de la tabla son conteos en Python. Para obtener el corte de cada par se usa la posición de la enésima discrepancia o t+1 si no hay tantas. En ese último caso la pareja queda fuera al exigir t≥k.

El [control](control_entradas.py) reconstruye cada primer recorrido por sus pasos inversos, compara los bits finales y coteja con listas de sitios los testigos y todos los pares con índices hasta 35. Incluye y=2 para cubrir la salida de 1 y destinos con cero pares. [Salida](evidencia_entradas.txt) · [Reproducción](DENSIDAD_DE_ENTRADA.md#comprobación).
