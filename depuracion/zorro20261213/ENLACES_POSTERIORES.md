# Ratón y Leonas · Las reuniones después del paso 25

15 de diciembre de 2026 · [Pregunta de cierre](CIERRE_FECHAS.md) · [Hasta 25](FRACCION_EN_PIE.md) · [Garantía para todo horizonte](COCIENTE_VIVAS.md) · [Pesos](pesos_posteriores_20261215.jsonl) · [Cruces](cruce_posteriores_20261215.jsonl)

**En el corte 30, contar las reuniones afines hasta 30 en vez de detenerlas en 25 cambia del 11,17363 % al 22,59078 % la proporción enlazada entre quienes siguen arriba.** La comparación conserva los mismos 44 665 360 restos. Si además incluimos a quienes bajaron, el total con reducción es el 68,96622 % de las 111 411 200 subclases de los 6800 padres.

## Quiénes siguen arriba

Usamos T(n)=n/2 en los pares positivos y (3n+1)/2 en los impares, incluso después de 1. En cada padre r de [la lista](QUINCE_MENOS.md) se abre n=r+589824t en los 2^(H−16) restos de t, con igual peso por clase. Se conserva una clase si en cada i≤H cumple 3^wᵢ≥2ⁱ, donde wᵢ cuenta los impares de las entradas en [0,i). Cada clase tiene paso 9·2ᴴ. La pendiente conserva la altura para todos los orígenes de esa clase.

Se pide [F](CIERRE_FECHAS.md#la-equivalencia-con-la-visita-afín) desde el representante positivo mínimo. Un enlace en h se conserva en toda prolongación al dividir la clase. En cada corte sólo se comparan los miembros de la primera columna numérica. La columna adicional cuenta lo ganado desde 25 y la última cuenta únicamente los estrenos en H.

| H | En pie | Con F hasta 25 | Con F hasta H | Adicionales | Primera F en H |
|---:|---:|---:|---:|---:|---:|
| 25 | 1967140 | 357070 | 357070 | 0 | 118546 |
| 26 | 3581085 | 522228 | 567245 | 45017 | 45017 |
| 27 | 6135805 | 738401 | 828345 | 89944 | 37761 |
| 28 | 12271610 | 1476802 | 2386919 | 910117 | 730229 |
| 29 | 22332680 | 2495371 | 3834251 | 1338880 | 282894 |
| 30 | 44665360 | 4990742 | 10090254 | 5099512 | 2421752 |

La fracción enlazada puede bajar entre dos cortes porque cambia la población. El paso 30 ilustra el efecto del peso. De los 2421752 estrenos, 2184133 tienen peso 19. Entre los 145 restos de pesos 29 y 30 no hay visitas afines todavía. No extrapolamos el comportamiento de los primeros a los últimos.

## Qué se gana en los 6800 padres

En un primer cruce 3ʷ<2ʰ, la clase entera baja si también lo hace el origen mínimo. Para todo n con esa palabra,

    2ʰTʰ(n) ≤ 3ʷn + 2^(h−w)(3ʷ−2ʷ).

En la composición de las dos fórmulas afines, desplazar un impar a la derecha a través de un par aumenta el término fijo en la composición y deja la misma pendiente. Con todos los impares al final se obtiene el segundo sumando de la cota. Al primer cruce la entrada es par y 2^(h−1)≤3ʷ<2ʰ, de modo que hay a lo sumo un peso por fecha. Para evitar descenso se necesita

    n ≤ 2^(h−w)(3ʷ−2ʷ)/(2ʰ−3ʷ).

Hasta 30 el máximo entero es 26017. Es menor que 589824. Sólo hace falta comprobar los primeros representantes. Los 26 que cruzan dentro de su límite efectivamente bajan. [Control de bordes](verificar_cierre.py) y [resultados](evidencia_cierre.txt). Por [bajar](CierreFechas.lean) el descenso da F con el reloj cero del menor.

| H | Todas las clases | Bajaron | Con F sin bajar | Unión | Fracción de subclases |
|---:|---:|---:|---:|---:|---:|
| 25 | 3481600 | 1514460 | 357070 | 1871530 | 53,75488 % |
| 26 | 6963200 | 3382115 | 567245 | 3949360 | 56,71760 % |
| 27 | 13926400 | 7790595 | 828345 | 8618940 | 61,88922 % |
| 28 | 27852800 | 15581190 | 2386919 | 17968109 | 64,51096 % |
| 29 | 55705600 | 33372920 | 3834251 | 37207171 | 66,79251 % |
| 30 | 111411200 | 66745840 | 10090254 | 76836094 | 68,96622 % |

En 30 la unión vale 38418047/55705600. Fuera de los 6800 padres ya se conoce la reducción, lo que da una densidad de 4814550655/4831838208 en los positivos con estas reglas. Quedan 34575106 subclases sin F al paso 30. **Padres completos con este plazo, 0 de 6800.** Por [sinPlazo](CIERRE_FECHAS.md#la-precisión-que-conviene-exigir), en cada padre hay orígenes sin F hasta 30 aunque tengan otro enlace a un menor.

El [37,78060 %](TREINTA_CALENDARIOS.md) corresponde a otra selección de reglas, con plazos que pueden superar 30. La unión exacta entre las dos selecciones no se ha contado. La mayor de sus dos fracciones da una cota inferior para esa unión. La llegada a 1 sigue abierta.

## Evidencia y reproducción

El [primer programa](enlaces_posteriores.cpp) prolonga la palabra desde 16, invierte una entrada por vez y conserva la primera F. El [segundo](verificar_posteriores.cpp) recalcula desde cada n, incluso tras una visita, e invierte por bloques de pares con un impar anterior. Se permiten ambos relojes independientes. Al retirar j pasos del visitante y quedar e impares de presupuesto, sólo cabe 2ʲ3ᵉ≤9·2ᴴ. Una prolongación inversa exige j+e≤H+3, pues esta suma nunca disminuye. Los programas controlan los límites de los enteros. En las clases vivas sin F tampoco aparece un visitante que deba esperar una cola de índices.

Los dos recorridos coinciden en las 486320 filas por padre, corte y peso. El [control de la tabla](control_posteriores.py) compara ambas salidas y los antiguos totales hasta 25. Se guardan el resumen por peso y la [huella del archivo completo](evidencia_posteriores.txt). Con la lista pendientes.txt de [Ratón](RAMA_IMPAR.md#reproducción) en una carpeta temporal y los programas compilados sin desactivar las aserciones, ejecutar desde este directorio

    python3 -B -c 'import json,sys;print(*sorted(json.load(open(sys.argv[1]))),sep="\n")' "$directorio/pendientes.txt" > "$directorio/padres.txt"
    g++ -std=c++17 -O3 -Wall -Wextra enlaces_posteriores.cpp -o "$directorio/primero"
    g++ -std=c++17 -O3 -Wall -Wextra verificar_posteriores.cpp -o "$directorio/segundo"
    "$directorio/primero" 30 < "$directorio/padres.txt" > "$directorio/a.txt"
    "$directorio/segundo" 30 < "$directorio/padres.txt" > "$directorio/b.txt"
    python3 -B control_posteriores.py --ruta . --salida . --archivo "$directorio/a.txt" --segundo "$directorio/b.txt" --padres "$directorio/pendientes.txt"
    python3 -B verificar_cierre.py --ruta . --pendientes "$directorio/pendientes.txt"

Son conteos exactos externos al núcleo de Lean. La prolongación para todo horizonte se prueba en [el cociente de continuaciones](COCIENTE_VIVAS.md).
