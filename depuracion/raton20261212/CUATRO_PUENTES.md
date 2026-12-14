# Cuatro progresiones para las quince fases

[La familia P](FAMILIA_VEINTE.md) · [Mapa en Lean](CuatroPuentes.lean) · [Separación en Lean](VentanaVeinte.lean) · [Control entero](control_veinte.py) · [Datos](evidencia_control_veinte.txt)

## Qué está demostrado

T(n)=n/2 para los pares y (3n+1)/2 para los impares. Usamos el mapa en los positivos y su extensión a los enteros para calcular prefijos. Escribimos a∼b cuando Tⁱ(a)=Tʲ(b) con relojes independientes i,j≥0 medidos en pasos de T. Sea R(x)=9x+2. Un acierto es x∼Rᵈ(x) para algún 1≤d≤7. El primer salto es específicamente d=1.

Las cuatro progresiones de la pregunta son

    Y_b(t)=27·2^54 t−b,    b∈{4894,16180,628,88},    t≥1 entero.

Todas son pares de la familia P, de resto 20 módulo 27. Lean certificó dos resultados.

1. **Pedir el primer salto en esas cuatro progresiones equivale a conectar quince familias de la forma 3^p t−h entre sí para cada t común**, desde los exponentes de la tabla. Esta equivalencia conserva t como parámetro de la conclusión. La hipótesis de los cuatro saltos se usa en varios argumentos derivados de t.
2. **Collatz equivale a exigir acierto en cada x≡20 módulo 27 que quede tras retirar simultáneamente los x con 2^68 divisor de x+h** para alguno de los quince h de la tabla o para h=16,316,472. Hay además un criterio más general por prefijos.

Los encuentros de las cuatro progresiones siguen abiertos. No se afirma que esas cuatro preguntas basten por sí solas para resolver Collatz.

## La igualdad en las quince familias

Sea S(h,p,t)=3^p t−h. La condición equivalente a los cuatro primeros saltos es

    Para todo t≥1 y cada fila h,   S(h,p,t) ∼ S(1,32,t)    para todo p≥k(h).

| h | 1 | 7 | 10 | 5 | 61 | 91 | 136 | 68 | 34 | 17 | 25 | 37 | 55 | 82 | 41 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| k(h) | 32 | 34 | 35 | 35 | 37 | 38 | 39 | 39 | 39 | 39 | 40 | 41 | 42 | 43 | 43 |

**Prueba.** En la progresión b, elegir F≥54 y sustituir t por 2^(F−54)t. La [tabla de salidas](evidencia_control_veinte.txt) calcula las dos posiciones tras F pasos. El cálculo se verifica con [Fuego.imitar y visitante](FuegoOnce.lean) en los prefijos de −b y R(−b). Resultan S(1,p,t) y S(h,q,t).

| b | F | p | h | q |
|---:|---:|---:|---:|---:|
| 4894 | 54 | 43 | 1 | 36 |
| 16180 | 54 | 32 | 1 | 36 |
| 628 | 54 | 46 | 7 | 34 |
| 628 | 55 | 47 | 10 | 35 |
| 628 | 56 | 48 | 5 | 35 |
| 88 | 54 | 50 | 61 | 37 |
| 88 | 55 | 51 | 91 | 38 |
| 88 | 56 | 52 | 136 | 39 |
| 88 | 57 | 53 | 68 | 39 |
| 88 | 58 | 54 | 34 | 39 |
| 88 | 59 | 55 | 17 | 39 |
| 88 | 60 | 56 | 25 | 40 |
| 88 | 61 | 57 | 37 | 41 |
| 88 | 62 | 58 | 55 | 42 |
| 88 | 63 | 59 | 82 | 43 |
| 88 | 64 | 60 | 41 | 43 |

Un prefijo se puede quitar en cada lado porque ∼ es transitiva y todo número se reúne con cada iterado propio. Las primeras dos filas, al reemplazar t por 3^c t con c≥0, dan pasos de siete desde 36 y de cuatro desde 32 en el exponente del sitio de −1. Para i≥32 sirven los cinco enlaces

    i → i+4 → i+8 → i+12 → i+5 → i+1.

Los dos últimos se recorren en sentido inverso. Así todos los exponentes desde 32 están unidos. En cada una de las otras filas, las mismas sustituciones por potencias de tres unen todos los exponentes desde q al sitio de −1. Para volver a los cuatro primeros saltos basta usar las cuatro filas con F=54, pues sus dos extremos cumplen los umbrales. [PuentesP.equivalencia](CuatroPuentes.lean).

## Cómo se aplica a un entero dado

Escribir x+h=2^e t con h,t positivos. Para d≥0 seguir el entero negativo Rᵈ(−h) durante e pasos. Sea −a su posición final y p el número de salidas impares más 2d. Entonces

    T^e(Rᵈ(x)) = S(a,p,t).

Se acepta la salida si a está en la tabla de quince y p≥k(a). Si se aceptan la del origen y la de un d de 1 a 7 con el mismo e,h, el mapa anterior da la reunión. La propiedad `Cubre x` pide la existencia de tal certificado con 1≤h≤2^e. Para probarla a un e elegido hay un único h posible. La inexistencia para todo e no se decide con una búsqueda finita.

La [tabla68](CuatroPuentes.lean) verifica el origen y d=1 a e=68 para los dieciocho valores de h. La tabla194 verifica las ocho salidas a e=194. Por tanto bajo la hipótesis de las cuatro progresiones, el primer salto se recupera desde altura 68 y **los siete saltos se recuperan desde 194** en esas fases. La transferencia vale aun cuando el entero de partida no pertenezca a P. Los umbrales son suficientes, sin pretensión de minimalidad.

## Por qué no hay circularidad

Sea V el conjunto de Rⁱ(Y_b(t)) con t≥1, b en las cuatro progresiones e i<2^48, incluido i=0. Todos están en P. Si hay acierto en cada miembro de V, el [lema de los pares](RetiroSiete.lean) recupera el **primer** salto en los cuatro orígenes. El límite de la ventana cuenta índices de R. Los relojes de T que proporcionan los aciertos pueden crecer.

De ahí el criterio [PuentesP.libre](VentanaVeinte.lean). Basta pedir acierto en los x de P que pertenecen a V o que carecen de certificado `Cubre`. Para los demás se recupera el acierto desde V y luego se aplica [Veinte.criterio](FamiliaVeinte.lean). Si Collatz vale, todos los aciertos son inmediatos como afirmaciones de existencia.

Para retirar en bloque las dieciocho fases se comprueba que ninguna posición de V está en ellas desde altura 54. Sólo hay que tratar h pares. Una coincidencia exigiría

    9^i(4b−1) ≡ 4h−1  módulo 2^56.

El orden de 9 módulo 2^51 es 2^48. Para cada una de las 32 parejas, los [certificados enteros](evidencia_control_veinte.txt) dan el único índice posible en la ventana por la congruencia módulo 2^51. En todos falla el módulo 2^56. La pareja b=88, h=10 llega justo al último índice 2^48−1. [PuentesP.disjunta y dieciocho](VentanaVeinte.lean).

## La prueba de fuego sigue siendo necesaria

El caso x=27·2^A−88, A≥54, pertenece a V y queda en el criterio de dieciocho clases. La [reducción posterior a cuatro franjas](FRANJA_VEINTE.md) permite retirarlo a partir de A=65 y proporciona otro testigo que exige relojes crecientes. Su [llegada a 1](PRUEBA_MERSENNE.md) equivale a la del número de Mersenne de exponente A−4. **Ningún salto lo reúne con x durante la imitación.** La prueba completa vale para todo x=2^A t−88 positivo con t≥1. La parte hasta A−33 se verifica en [Lean](VentanaVeinte.lean), junto a la pertenencia del ejemplo. El tramo final usa la [prueba escrita de exclusión](FUEGO_ONCE.md#términos-independientes-distintos). Al paso 176 los caminos negativos están en los ciclos, con sitio o peso ajustado distintos en cada pareja. La magnitud máxima es 472 168 720. Desde 8192 las potencias de tres de los pesos superan 3^22 por la potencia de dos del reloj. En las once posiciones iniciales se comprueba directamente y se prolonga por períodos. Con constantes distintas, un peso debe ser menor que 21. El control de 3 132 300 parejas restantes no deja ninguna excepción positiva.

### Un margen adicional para −88 y −7

**Para h=88 o 7, L≥0 y A≥6072+198L, ningún encuentro con uno de los siete tiene los dos relojes ≤A+L.** La cota escrita de [−7](FUEGO_ONCE.md#la-fase-7-exige-más-que-a-más-una-constante) sigue disponible donde sea mejor. Aquí se afina el uso de las potencias de dos del reloj corto.

Escribir A=132+33q+r, 0≤r<33. Al aumentar un bloque los pesos de los ocho caminos suman respectivamente

    h=88    33, 21, 22, 21, 21, 22, 22, 22
    h=7     22, 21, 33, 21, 21, 21, 21, 21.

El [control de los bloques](control_veinte.py) comprueba el retorno al sitio tras 33 pasos desde 132. En los 33 restos iniciales, la diferencia de peso del origen con cada visitante es no nula y tiene el signo de su incremento por bloque. En cada camino 3^(peso+4)>2^(132+r) al inicio. Como q≥180+6L y 3^126>3·2^198, los pesos p de cada camino en A satisfacen

    3^p > 2^A · 3^(26+L),    y las diferencias absolutas con el origen son >L.

Ya se excluyeron los dos relojes ≤A. Si el mayor es A+l con 1≤l≤L, multiplicar las dos posiciones por 2^l. Para un reloj i, cada posición tiene forma 2^(A+l−i)·3^s t+c, donde s es el peso ajustado real hasta i. La diferencia de constantes tiene magnitud menor que 3^(l+22), por la [misma recurrencia](FUEGO_ONCE.md#la-fase-7-exige-más-que-a-más-una-constante). Si son iguales, los relojes y pesos deberían coincidir y en l pasos no se cierra la separación de pesos.

En caso contrario, uno de los pesos s es ≤l+21 por divisibilidad ternaria. Como s≤i+14, su coeficiente satisface

    2^(A+l−i)·3^s ≤ 2^(A+l+14)·(3/2)^s
                    ≤ 2^A·3^l·2^14·(3/2)^21 < 2^A·3^(l+17).

El reloj máximo tiene coeficiente mayor que 2^A·3^(26+L). La diferencia entre ambos supera 3^(l+22) incluso para t=1. Esto excluye la igualdad. La demostración del margen y los cálculos de los desfases finales están fuera de Lean.

## Reproducir

```sh
python3 -B control_veinte.py --alturas 49 50 53 54 55 56 60 61 67 68 74 75 76 77 78 96 97 98 194 6072 10032 --copias 0 1 19 4097 --corte 8192
```

`sh comprobar_ocho.sh` recompila los certificados y compara la evidencia en un directorio temporal vacío. Los controles de ejemplos usan T directamente. La prueba de universalidad del mapa y de la reducción del criterio está en Lean. Falta demostrar los aciertos conservados, incluidos los de V.
