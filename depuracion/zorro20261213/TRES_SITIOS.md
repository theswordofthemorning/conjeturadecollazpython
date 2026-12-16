# Ratón y Leonas · Tres sitios con visitante de tiempo libre

15 de diciembre de 2026 · [Dos destinos](DOS_DESTINOS.md) · [Coste de aumentar el paso](PASO_TERNARIO.md) · [Rachas sin tope](RACHAS_SIN_TOPE.md)

**El recuento en los 6800 padres sube de 71,89471 % a 72,62625 % de reducción a un menor.** El nuevo criterio supera el techo de 72,270648 % del anterior incluso si se le diera a éste tiempo ilimitado. Se gana en todos los padres. La nueva regla con todos los visitantes posibles, unida a la base original del paso 30, llega como máximo al 73,642367 %. Ningún padre se cierra entero.

## Regla que se conserva

En T, n positivo se divide por dos si es par y se lleva a (3n+1)/2 si es impar. Se sigue tras el 1. Una visita a y significa Tʲ(m)=y para algún j≥0 y 0<m<n. En el paso h del origen n>1, tomar X=Tʰ(n). Se admite una de dos posibilidades.

- Hay visita al centro X.
- Para c=X mod 3 distinto de cero hay visitas tanto al izquierdo ⌊X/3⌋ como al derecho 3X+c. Los dos menores y sus relojes pueden ser distintos.

Por [Conservación](Conservacion.lean) el centro acaba encontrando a uno de los dos lados, lo que da reunión con un menor. Además el certificado se conserva en todos los cortes posteriores, porque al avanzar la terna se mantiene una terna admitida o el centro ya comparte valor con un lado. Las visitas a n o 3n+2 están incluidas desde el primer paso. En n impar se aplica la terna (⌊n/2⌋,T(n),T(3n+2)) y en n par ya hay descenso. [TresSitios.lean](TresSitios.lean) comprueba las tres implicaciones.

## Censo en el corte 16

Fijar un padre n=a+Mt, M=9·2¹⁶=589824, t≥0. El centro X=y+3ᵖt tiene p=w+2, donde w es el peso en los 16 pasos. Los tres sitios tienen exponentes p−1, p y p+1 respectivamente. Cada uno se escribe x+3ᵉt. Buscar visitas por inversión en esos objetivos hasta **14 cifras nuevas** de t, por lo que n queda fijado módulo 3¹⁶ y módulo 2¹⁶.

Mientras queden factores de tres, el inverso tras j pasos, v impares, tiene la forma u+2ʲ3^(e−v)t. Si cabe en la pendiente M y el valor inicial es menor que a se marca todo el padre. En igualdad de pendiente sin menor se continúa. En cada cruce estricto usado en el censo se comprueba el orden desde el primer representante. Una inversión impar cuando ya se agotó el factor de tres requiere una cifra nueva del parámetro. Entre sus tres valores sólo uno permite la inversión, pues la pendiente es potencia de dos. Después de r cifras la comparación es con M·3ʳ. La primera inversión que deja la pendiente estrictamente menor ha de ser impar. No se supera j=16+⌊log₂3¹⁶⌋=41.

El [primer algoritmo](visitas_tres.cpp) invierte paso a paso y marca el resto de n en cada solución. El [segundo](visitas_tres.py) separa la lista que agota los primeros e impares, con j=16+l. Si la rama no se resolvió antes queda

    U=u+2^(16+l)t=(2ˡn+c₀)/9,      c₀=9u−2ˡa,     l≥4.

Las prolongaciones de d pasos con r impares tienen la forma (2ᵈU+b)/3ʳ. La primera bajada de pendiente exige 2^(l+d)<3^(r+2). La integridad determina un único resto de n módulo 3^(r+2) por la condición

    2^(l+d)n+2ᵈc₀+9b ≡ 0.

Es suficiente por coprimalidad de 2 con 3 y por la regla de inversión. Se pueden reutilizar todas las fórmulas con un mismo (l,c₀), 2531 pares en total. En ambos cálculos se toma la intersección de los lados sobre el mismo n y se excluyen los índices ya admitidos por el centro o por los dos destinos.

## Cruce con el paso 30

Quedan 34 575 106 clases con la base de [descensos y F₂ a 30](ENLACES_POSTERIORES.md). En cada una las 14 cifras ternarias nuevas adoptan todos sus valores una vez por período, porque el multiplicador de la variable es una potencia de dos tras quitar el 9. En el [detalle por padre](padres_tres_20261215.txt) cada fila contiene el resto, el número de esas clases y tres recuentos ternarios disjuntos. Se multiplica el segundo campo por cada uno de los tres últimos antes de sumar.

| Se añade en este orden | Extensiones nuevas | Padres con ganancia | Puntos sobre el total |
|---|---:|---:|---:|
| n o 3n+2 | 15 605 234 230 158 | 6800 | 2,928491 |
| Centro del paso 16 | 3 879 848 864 901 | 6800 | 0,728096 |
| Ambos lados del paso 16 | 18 340 005 783 | 2691 | 0,003442 |

El denominador completo es 6800·2¹⁴·3¹⁴. Se enlazan 387 008 078 783 928 extensiones de 532 876 315 852 800, incluyendo la base. La fracción es 16125336615997/22203179827200. Se recoge un 11,79369 % de lo que faltaba a 30. El mínimo pendiente de un padre es 6 218 219 080 extensiones en 212383. Este cálculo no incorpora por separado F₄ a 30 ni los calendarios de fecha variable, que se solapan con él.

## Garantía en todos los cortes posteriores

En cada H≥30 se cuentan las clases de paso 3¹⁶·2ᴴ que en todos los prefijos i≤H mantienen 3^wᵢ≥2ⁱ. Entre ellas se mantienen **al menos 17,72 % reducidas** por las reglas aquí combinadas. Entre las que no tenían F₂ a 30 se gana al menos un **11,75 %**. En H=30 el primer porcentaje efectivo es 31,72018 %. La garantía usa sólo enlaces ya demostrados.

El [detalle por peso](pesos_tres_20261215.jsonl) contiene peso, cantidad inicial de clases en pie a 30, número de ellas con F₂ y número adicional de extensiones ternarias cubiertas. Los dos recuentos iniciales se multiplican por 3¹⁴. Cada clase del mismo peso tiene la misma cantidad de continuaciones en pie. [GarantiaSitios.lean](GarantiaSitios.lean) verifica las dos desigualdades multiplicativas por el [cociente de continuaciones](COCIENTE_VIVAS.md), con esa tabla externa como entrada.

## Techo aun sin límite de reloj del visitante

Para cada destino las visitas con reloj j fijo se deciden en densidad por la comparación de pendientes y, si son iguales, del término inicial. Toda palabra que termina por debajo de la pendiente original tiene un primer cruce. El inverso en el cruce ya es un visitante para los índices suficientemente altos de su progresión. Para pasar a la unión de todos los relojes se usa la [imagen pequeña](../revision20261209/VISITAS_SIN_TOPE.md). En cada progresión fija los objetivos son afines inyectivos de tamaño O(n). Para n≤N se puede encerrar visitantes y objetivos en [1,CN]. La proporción de objetivos alcanzados a partir de un reloj L tiende a cero al hacer primero N y después L tender a infinito. Esto también cubre visitantes aislados por encima de la pendiente admisible a fechas que cambian con n.

Tras agotar e impares y obtener U, una continuación de d pasos y r impares fija un resto de t módulo 3ʳ. El potencial para acotar los nuevos cruces es

    P(l,d,r)=81·3ʳ/4^(l+d).

Los dos hijos conservan en suma el potencial. Cuando 2^(l+d)<3^(r+2) se tiene 3^(−r)≤P. Por tanto la suma de las masas de primeras bajadas futuras no supera P. Para cada l se enumeran las fechas hasta d=240, retirando todos los primeros cruces y sumando sus masas sólo si r>14. Se añade el potencial de lo que queda. Las ramas con r≤14 que ya habían cruzado se contabilizaron antes. Se permite que un mismo índice aparezca en varias ramas sólo para este límite superior.

Para acotar las innumerables formas de alcanzar U, detener la inversión inicial si j+f llega a 28, donde f>0 es el número de impares que aún faltan para agotar e. Un bloque de a pares y un impar sólo permite una paridad de a. El factor total de los bloques en la suma ponderada es a lo sumo

    Σ_{b≥0} 4^(−1−2b) = 4/15.

Así la suma de potenciales de las ramas que descienden de ese punto es a lo sumo 81·4^(16−j)(4/15)^f. Equivale a 81·4^(−12)(16/15)^f en la frontera. Antes de agotar f la pendiente no puede cruzar en esta zona, pues j+f no disminuye y ya es 28. Si se llega a un múltiplo de 3 con f>0 no hay inversión impar futura.

Para incorporar una visita adicional al centro o un nuevo par de visitas a lados, al menos uno de esos tres sitios debe recibir una visita que faltaba en la tabla. No hace falta volver a cobrar el izquierdo cuando ya recibe una en todo el padre. Sumando estas cotas y redondeando hacia arriba en billonésimas se obtiene una cobertura de los tres sitios de **a lo sumo 30,904304 %** dentro de cada clase pendiente de paso 9·2³⁰. El máximo de las cotas corresponde a 355483. La ponderación por padre da **73,642367 %** como límite global junto con la base del paso 30. Estas cotas son de densidad natural y se refieren a los tres sitios del paso 16. [Las rachas](RACHAS_SIN_TOPE.md) permiten considerar cortes móviles sobre otra población.

## Reproducción y alcance

[Detalle](evidencia_tres_sitios.txt) · [Control del cruce](control_tres.py) · [Cruce por etapa](cruce_tres_sitios_20261215.jsonl) · [Control del techo](cola_tres.py). El segundo cálculo de las cotas binomiales está en [contraste_rachas.py](contraste_rachas.py).

Para revisar la unión basta usar el detalle conservado y ejecutar desde esta carpeta

    python3 -B control_tres.py --ruta .
    python3 -B cola_tres.py --ruta . --archivo padres_tres_20261215.txt --tope 12 --corte 240

Para regenerar también los datos, con padres18.txt ordenado y los dos resultados de 30 del [paso ternario](PASO_TERNARIO.md), ejecutar

    g++ -O3 -std=c++17 -Wall -Wextra visitas_tres.cpp -o "$directorio/tres"
    "$directorio/tres" 16 < "$directorio/padres18.txt" > "$directorio/tres16.txt"
    python3 -B visitas_tres.py --ruta . --k 16 --salida "$directorio/nucleos16.txt"
    python3 -B control_tres.py --ruta . --lab "$directorio"

Lean 4.32.2 verifica las implicaciones entre criterios y las garantías de continuación. Los dos censos independientes coinciden en las 6800 filas. La suma del potencial y el límite de densidad tienen prueba escrita.
