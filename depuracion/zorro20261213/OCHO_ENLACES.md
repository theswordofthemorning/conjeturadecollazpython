# Ratón, Leonas, Cigarras y Vicuñas · Máximo de siete en 400 pasos

16 de diciembre de 2026 · C51, B42 y A41 · [Exclusión anterior de nueve](NUEVE_ENLACES.md) · [Evidencia](evidencia_ocho.txt)

## Máximo global

Para T(n)=n/2 en pares y (3n+1)/2 en impares positivos, continuar tras 1. En k≥0 sean xₖ=9k+2 e yₖ=81k+20. Fijar h≥20 entero, N=2ʰ y H=⌊6h/5⌋. Una cadena sigue una sola órbita. Desde un lado de k se llega en j≥H+4 pasos de T a un lado de m con N≤m<k<2N y se continúa en este último valor. Se admite cualquier visita que cumpla las condiciones.

**En 400 pasos totales, el máximo sobre todas esas cadenas y alturas es siete.** En h=26 se alcanza con las duraciones 35, 81, 65, 65, 73, 35 y 46 desde x de 109 863 421. [SieteEnlace](SieteEnlace.lean) certifica el [ejemplo completo](NUEVE_ENLACES.md#el-recuento-que-falta-en-lean).

La cota superior vale si cada lado de salida carece de [apoyo por huellas](BORDE_HUELLAS.md), condición que implica j≥H+4. El máximo bajo ese requisito adicional sigue abierto. Tampoco se deduce que de todo lado pendiente parta algún enlace. Por encima del plazo total de 400 la demostración deja de aplicarse.

## Dos duraciones forzadas

Por [el peso interior](PESO_INTERIOR.md), si p cuenta impares en los j pasos y e,f valen 0 para x y 2 para y al salir y llegar, hay un único r con

    p+e=r+f,         3ʳ < 2ʲ < 2·3ʳ.

Para una cadena no vacía de duración J≤400 y peso ajustado R, suma de los r, se cumplen las mismas desigualdades. El coste 7j−11r de cada enlace es al menos tres, con igualdad posible sólo para 35 o 46 pasos. El coste total es a lo sumo treinta. Con ocho o más enlaces deben aparecer al menos dos de esos valores, contando repeticiones, pues 3+7·4=31. Desde h=27 sólo queda 46 y desde h=36 tampoco se permite 46. [OchoEnlace](OchoEnlace.lean) prueba la reducción y la cota de siete para h≥36.

## Dónde puede empezar un sufijo

Para un enlace de k a m se tiene

    48898·2ʲm < 49152·3ʳ(k+1),      3ʳk < 2ʲ(m+1).

En efecto, si a,b son sus valores, se usan (49152−p)·2ʲb≤49152·3ᵖa, p≤254 y 3ᵖ(a+1)≤2ʲ(b+1), ya probados para este dominio. Sustituir 9·3ᵉk≤a+1, a<9·3ᵉ(k+1), 9·3ᶠm≤b y b+1<9·3ᶠ(m+1). Se cancela 9·3ᶠ y se obtiene el par de desigualdades. Para m≥N la primera exige

    k ≥ ⌊48898·2^(h+j)/(49152·3ʳ)⌋.

[RangoOcho](RangoOcho.lean) verifica las dos desigualdades y el redondeo. Se conservan los índices iguales al umbral. También se aplica la cota a todo el recorrido desde cualquier punto de enlace hasta el final.

## Plan de ocho enlaces

Para una lista de duraciones compatibles, cada factor 3ʳ/2ʲ es menor que uno y el producto es mayor que 1/2. Al quitar factores el producto sólo aumenta. Así, para cualquier selección no vacía, el peso total está determinado por su duración total t. Denotarlo por r(t), con r(0)=0 para la lista vacía. Se calculan potencias enteras hasta 400 y se descarta todo t positivo sin peso admisible.

1. El nivel cero contiene el tiempo 0. Se agrega j≥H+4 a t para el nivel siguiente si existen r(j), r(t+j) y se cumple r(t+j)=r(t)+r(j).
2. En la fila (d,t) con d enlaces ya realizados se conserva j si además hay alguna duración u en el nivel 7−d con r(t+j+u)=r(t)+r(j)+r(u). Basta concatenar esas listas para ver la suficiencia en términos de duraciones.
3. Para cada opción (j,u) el sufijo tiene duración j+u y peso r(j)+r(u). Se toma el mínimo de los umbrales de todas las opciones de la fila, elevado a N si hace falta. Al usar una cota común se pueden aceptar índices demasiado pequeños para una opción particular. Se conserva cualquier cadena real.

[PlanOcho](PlanOcho.lean) formaliza los niveles y la proyección de una fila. El lema cubrir conserva la rama de toda cadena real de ocho, incluso bajo un filtro más amplio. El teorema siete reduce el resultado a Comprobacion en h=20…35. Para cadenas más largas basta tomar los últimos ocho enlaces.

[plan_ocho.py](plan_ocho.py) obtiene las filas también mediante particiones de ocho duraciones en orden creciente débil. Se toman todas las sublistas iniciales posibles tras permutar, reservando una aparición del salto siguiente. Los dos métodos coinciden en 3624 filas. [control_ocho.py](control_ocho.py) contrasta la cuenta de listas ordenadas por recurrencia con los coeficientes multinomiales de las particiones. El [cruce](cruce_ocho_20261216.jsonl) da la presencia de 35 y 46 y el uso de 46 en ambos extremos.

## Recuento de prefijos

Se consideran ambos lados de cada índice desde el mínimo de la primera fila hasta 2N excluido. Para cada duración de la fila se calcula la órbita real y se comprueba la llegada a xₘ o yₘ con N≤m<k. Los intervalos de estos dos tipos son disjuntos. Se continúa con todas las llegadas que superan o igualan el umbral de la siguiente fila. Al octavo enlace basta el destino interior.

La unidad de la columna d es un lado inicial con una lista ordenada de d duraciones que pasa esos controles, incluido el umbral siguiente si d<8. Una salida puede contar varias veces. Un prefijo de seis puede quedarse sin séptimo enlace aunque las duraciones tengan una continuación. El filtro pide que quepan ocho, lo que explica por qué el ejemplo de siete no aparece en d=7.

| h | Listas de ocho por pesos | Lados recorridos | d=5 | d=6 | d=7 | d=8 |
|---:|---:|---:|---:|---:|---:|---:|
| 20 | 2 538 867 | 1 680 092 | 5 | 0 | 0 | 0 |
| 21 | 2 538 867 | 3 360 184 | 2 | 0 | 0 | 0 |
| 22 | 2 435 091 | 6 720 366 | 6 | 0 | 0 | 0 |
| 23 | 2 435 091 | 13 440 732 | 11 | 0 | 0 | 0 |
| 24 | 2 435 091 | 26 881 464 | 14 | 0 | 0 | 0 |
| 25 | 1 587 831 | 53 762 928 | 39 | 0 | 0 | 0 |
| 26 | 1 587 599 | 107 525 856 | 65 | 14 | 0 | 0 |
| 27 | 78 049 | 215 051 712 | 4 | 0 | 0 | 0 |
| 28 | 78 049 | 430 103 424 | 13 | 0 | 0 | 0 |
| 29 | 74 345 | 860 206 848 | 40 | 0 | 0 | 0 |
| 30 | 74 345 | 1 720 413 696 | 87 | 5 | 0 | 0 |
| 31 | 51 265 | 3 440 827 390 | 97 | 0 | 0 | 0 |
| 32 | 51 265 | 6 881 654 780 | 219 | 3 | 0 | 0 |
| 33 | 51 265 | 13 763 309 558 | 700 | 29 | 0 | 0 |
| 34 | 6 611 | 27 526 619 114 | 239 | 0 | 0 | 0 |
| 35 | 6 099 | 55 053 238 228 | 577 | 14 | 0 | 0 |

En total se recorrieron 110 104 796 372 lados. Los recuentos en las ocho profundidades fueron 8 193 589 361, 249 167 330, 5 650 345, 109 277, 2118, 65, 0 y 0. Las dos implementaciones coinciden por profundidad en cada una de las [263 partes contiguas](partes_ocho_20261216.txt). Por tanto se cumple la hipótesis finita. Esta parte de la demostración está fuera del núcleo de Lean, incluidos los generadores de filas y el cálculo de las órbitas.

## Dos recorridos enteros

En i pasos, si z=2ⁱa+b con 0≤b<2ⁱ, la paridad de los i pasos depende sólo de b. Por inducción Tⁱ(z)=3ᵖa+Tⁱ(b), con p el peso desde b. Para p≥2, si Tⁱ(b) no es 2 módulo 9, tampoco lo es Tⁱ(z). Ambos tipos de destino son 2 módulo 9.

- [Bloques de once](ocho_bloques.cpp). En la primera etapa se tabula, para cada residuo de entrada al bloque, el mínimo z necesario para que alguna de las duraciones examinadas dé al menos 9N+2 y pase la prueba módulo 9 cuando corresponda. Después se evalúan los destinos. Para b ya alcanzado con resto 2, el índice provisional (b−2)/9 puede ser menor que k o se intenta otra vez la conversión. Si b=yₘ para un m interior, el primer índice sería 9m+2≥k.
- [Paridad en bloques de diez](ocho_paridades.cpp). Para cada fecha j dentro del bloque inicial que se está evaluando, el peso p consumido en ese bloque requiere que el peso anterior más e valga r(j)+f−p. Se guarda la unión de los residuos admisibles módulo 64 para f=0,2. El valor r(j) se calcula con potencias de tres en base 2³². Una colisión de residuos sólo añade comprobaciones directas. El tipo de destino se identifica por el intervalo y después se verifica la igualdad.

Para controlar tamaños se usa T(z)+1≤3(z+1)/2. Por debajo de 2⁵⁷ caben once pasos en 64 bits y por debajo de 2⁵⁸ caben diez. Los valores que alcanzan el corte retoman el tramo desde la misma fecha con 128 bits y comprobación explícita. En ese ancho los saltos de diez se usan sólo por debajo de 2¹²⁰. No hubo desbordamiento. Cada prefijo de duraciones se prolonga en alguna lista admitida por pesos y a profundidad fija dos prefijos diferentes no pueden prolongarse a la misma lista. En cada altura, nueve veces el producto de lados recorridos por listas admisibles es menor que 2⁶⁴. Esto cubre los contadores de las ocho profundidades y la raíz.

El control directo de [Python](control_ocho.py) toma las partes 0 y 65 535 al dividir cada intervalo en 65 536 partes. En 3 360 128 lados compara todos los niveles calculando cada paso con enteros sin límite de ancho y probando las dos fórmulas de destino. Este contraste de bordes complementa el recuento completo.

## Reproducción

Con los objetos previos de [nueve enlaces](NUEVE_ENLACES.md#reproducción) y un directorio externo D en LEAN_PATH, desde esta carpeta se puede revisar el resultado guardado sin repetir la búsqueda.

    lean --version
    for f in OchoEnlace RangoOcho PlanOcho
    do
        lean -j1 -o "$D/$f.olean" "$f.lean" || exit 1
    done
    python3 -B control_ocho.py revisar partes_ocho_20261216.txt cruce_ocho_20261216.jsonl

Para repetir el barrido, usar Bash y un directorio D separado para los resultados nuevos. El último par de columnas de cada parte son los diagnósticos de uso de precisión ancha de cada programa.

    set -eu
    mkdir -p "$D/recuento" "$D/verificacion"
    python3 -B plan_ocho.py 20 35 "$D"
    for f in bloques paridades
    do
        g++ -std=c++17 -O3 -march=native -Wall -Wextra -Wpedantic -Wconversion -fopenmp "ocho_$f.cpp" -o "$D/$f"
    done
    python3 -B control_ocho.py bordes "$D" "$D/bloques" "$D/paridades"
    for h in {20..35}
    do
        partes=1
        if (( h>28 )); then partes=$((1<<(h-28))); fi
        for ((i=0; i<partes; i++))
        do
            nombre=$(printf 'r%02d-%03d' "$h" "$i")
            "$D/bloques" "$h" "$D/plan$h.txt" "$i" "$partes" > "$D/recuento/$nombre"
            "$D/paridades" "$h" "$D/plan$h.txt" "$i" "$partes" > "$D/verificacion/$nombre"
        done
    done
    python3 -B control_ocho.py unir "$D" "$D/recuento" "$D/verificacion" "$D/partes" "$D/cruce"
    cmp "$D/partes" partes_ocho_20261216.txt
    cmp "$D/cruce" cruce_ocho_20261216.jsonl
