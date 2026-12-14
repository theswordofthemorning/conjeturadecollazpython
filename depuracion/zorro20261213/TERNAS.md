# Gatas y Leonas · El reloj exacto del techo 18

[Regla común y entradas](SIETE.md) · [Cota general de altura](ALTURA_VECINAS.md) · [Control](control_altura.py) · [Resultados](evidencia_altura.txt) · [Conteo asintótico](TASA_SIETE.md)

En las dos familias de [distancia siete](SIETE.md), medir F y pedir además que las dos pendientes sean ≤18 durante todo el trayecto determina **exactamente los plazos de la primera fusión**. El resultado abarca todas las clases con esas condiciones en cada caja. La prueba combina el certificado finito de entradas, la aritmética del último tramo y una construcción por palabras.

## Regla de todas las fechas

Desde n impar se exigen k≤2, ausencia de retorno equilibrado antes de la fusión y conservación del impar en toda la clase. Se continúa con T después de 1. Para la caja |c|≤20 con seis pasos 00 como máximo empezar en t=55. Para |c|≤29 con cuatro pasos 00 como máximo empezar en t=47. Para cada t desde ese punto buscar un entero p tal que

    1 < 3ᵖ/2ᵗ < 9/8.

Si existe, hay fusiones exactamente en la terna **H=t+4, t+5, t+6**. Se toma la unión de todas las ternas. Las tres fechas tienen igual número de clases y el mínimo del máximo de las dos pendientes a lo largo de toda la trayectoria es el mismo en las tres fechas,

    B(t) = 16·3ᵖ/2ᵗ.

Para un techo B entre 16 y 18, inclusive, conservar sólo las ternas con B(t)≤B. El reloj H se cuenta desde el origen, no desde la distancia siete.

| Primera fecha de la terna | Clases por fecha en 20 | Clases por fecha en 29 |
|---:|---:|---:|
| 53 | 0 | 1 |
| 61 | 1 | 24 |
| 72 | 31 | 328 |
| 80 | 301 | 2435 |
| 88 | 2227 | 16368 |
| 99 | 23250 | 167895 |

## De dónde sale la terna

El [grafo](evidencia_umbral.txt) fuerza, mirando desde el final, un último paso por (1,11) con el izquierdo de menor peso. Desde allí la palabra del izquierdo hasta la fusión es

    01010 · 1^l · 01.

Los cinco primeros pasos llegan al estado (1,2) en el instante t. El último de esos cinco pasos es 00. Después hay l pasos 11 y el segundo 00 seguido de la fusión. Escribir s=3ᵖ/2ᵗ para la pendiente izquierda en t. En t−4 los sitios son (x,9x+17), pues se está en (2,17). El izquierdo sigue 1010 y llega a (9x+7)/16. Por tanto

    T^(t−4)(n+1) = 16 Tᵗ(n)+10.

También la pendiente derecha en t−4 es exactamente 16s. Por F se tiene s>1 y el techo implica s≤9/8. La igualdad s=9/8 sólo es posible en t=3. En t+l se exige s(3/2)^l≥2 para tolerar el 00 y 3s(3/2)^l≤18 por el lado derecho. De ahí l=2, 3 o 4. Las tres opciones cumplen F y ninguna supera 16s en este tramo final. El [control](control_altura.py) comprueba los extremos locales de las tres continuaciones. Para cada prefijo hasta t hay exactamente una prolongación por valor de l porque se fija una paridad por bit. El mínimo de H con F en las dos cajas es 61 y 53 respectivamente por el conteo independiente desde el origen. Restar seis da los puntos de partida de la regla.

## Construcción para cualquier t admitido

Tras la distancia siete, un cero lleva al estado (1,11). Denotar por i,m la fecha y el peso izquierdo al llegar. Son (28,18) o (17,11). En ese estado existen dos bucles que conservan la orientación sin usar 00. Cada uno se realiza por transporte binario, como se explica en [Empalmes](EMPALMES.md). Referir las pendientes de los dos sitios a la izquierda al comenzar el bucle.

| Palabra | Duración | Peso añadido | Factor | Mínimo izquierdo | Máximo de ambos |
|---|---:|---:|---:|---:|---:|
| 101 | 3 | 2 | 9/8 | 3/4 | 27/8 |
| 11011100 | 8 | 5 | 243/256 | 243/256 | 243/64 |

Para llegar a (1,2) en t con p impares reservar 01010. Quedan L=t−i−5 pasos y M=p−m−2 impares. El determinante de las columnas de los bucles es −1. El número de bucles de cada tipo resulta

    a=8M−5L,    b=2L−3M.

Son enteros no negativos. En la primera caja a=8p−5t+5 y b=2t−3p−6. En la segunda se suma uno a cada expresión. Con α=log₃2 se tiene 5/8<α<19/30 por potencias enteras. Escribir δ=2−3α>1/10. La condición de la regla es 0<p−αt<δ. Así a>0 y en la primera caja b>δ(t−3)−6>−1 para t≥55. En la segunda b>δ(t−3)−5>−1 para t≥47.

Sea W la pendiente izquierda al comienzo de un bucle. Cuando quedan ambos tipos, elegir 101 si W<32/9 y 11011100 en otro caso. Al quedar sólo un tipo seguir hasta consumirlo. El nivel inicial está entre 4/3 y 4, intervalo conservado por la elección. En el último tramo monótono se acaba en W=(32/9)s, también dentro del intervalo. Se conserva F y durante los bucles ambas pendientes quedan por debajo de 16 por la tabla. Los prefijos iniciales ya cumplían ambas cotas. La salida alcanza exactamente 16s, para cualquiera de las tres fechas. Esto prueba a la vez existencia y optimalidad.

## Frecuencia, separación y aproximación a 16

La condición equivale a que la parte fraccionaria de tα sea mayor que 1−δ. Para t>3 el indicador es

    2 + ⌊(t−3)α⌋ − ⌊tα⌋.

Al sumar se cancelan los términos interiores. En T enteros consecutivos se obtienen δT+O(1) comienzos. Además la distancia entre dos comienzos consecutivos sólo puede ser **8 u 11**. Para verlo, el desplazamiento a ocho pasos módulo 1 es u=8α−5>0 y a once es −v con v=7−11α>0. Se cumple u+v=δ. Los primeros siete desplazamientos y los de nueve y diez pasos distan de un entero al menos δ, como se comprueba con 0,6309<α<0,6310 por potencias enteras. En el intervalo de anchura δ, sumar u sirve en la parte de abajo y restar v en la de arriba. Los extremos no ocurren por irracionalidad. En consecuencia las ternas son disjuntas y la densidad entre plazos es **3δ≈0,321632**.

El ínfimo de los techos es 16. En efecto, las partes fraccionarias de tα se aproximan a 1 por debajo para t arbitrariamente grande. Por el principio del palomar hay múltiplos positivos de α arbitrariamente cerca de un entero. Si quedan por arriba, repetir ese múltiplo hasta justo antes de la siguiente vuelta da la aproximación por debajo. La irracionalidad se deduce de que no coinciden potencias positivas de dos y tres.

Esto da también el ínfimo 16 para la **altura real dividida por n** antes de una fusión equilibrada sin retorno previo, sin imponer cajas. La [cota en Lean](ALTURA_VECINAS.md) da el límite inferior. Para acercarse por encima elegir primero una terna con máximo de pendientes suficientemente próximo a 16. A plazo fijo, al levantar n en su clase completa, los cocientes de los dos sitios por n tienden a sus pendientes en todos los prefijos. La construcción preserva F y la ausencia de retorno. El programa exhibe H=1058, t=1054 y p=665, con máximo de pendientes menor que 16,001.

## Más de una palabra cerca del límite

Incluso para un techo fijo B>16 arbitrariamente próximo a 16 se pueden obtener exponencialmente muchas clases a lo largo de una sucesión de plazos. Usar U=101, D=11011100 y escribir a₀=9/8, b₀=243/256, L₀=32/9. Con un número fijo de U y luego de D se entra en [b₀L₀,L₀). Agrupar una U y g letras D, con g mínimo tal que el nuevo W quede por debajo de L₀. Se tiene g=2 o 3 por a₀b₀²>1>a₀b₀³. Se conserva el intervalo y cualquiera de las g+1 posiciones de U sirve. Antes de U el nivel no baja de b₀L₀/a₀ y el máximo durante un grupo es menor que a₀L₀=4.

La fase logarítmica de W/(b₀L₀) en base 1/b₀ rota con incremento log en esa base de a₀. Es irracional por el determinante −1 de los exponentes de dos y tres. Las fases se aproximan a cero por arriba infinitas veces, por el mismo argumento del palomar aplicado a una rotación desde cualquier punto. En esos grupos colocar U primero y omitir la última D. El nivel final se aproxima a L₀ por arriba. Usar la salida con l=2. En el grupo número r quedan al menos 3^(r−1) elecciones anteriores, todas de igual plazo H≤27r+O(1). Las palabras se distinguen porque los bucles comienzan por 10 y 11 respectivamente. [La proporción entre todas las fusiones con F](TASA_SIETE.md) puede tender a cero aun creciendo así el número de clases.

## Comprobación

    python3 -B control_altura.py --hasta 220 --tabla siete_20261214.jsonl

El [resultado](evidencia_altura.txt) verifica las ternas, sus multiplicidades y el mínimo en cada fecha hasta H=220 por programación dinámica y construcción directa. La regla para todos los plazos es una prueba escrita basada en el grafo certificado por cálculo finito. Lean verifica las cotas generales de necesidad en enteros.
