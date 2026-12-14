# De −472 a −316

[Retirada inicial](RETIRO_SIETE.md) · [Pruebas en Lean](Salida472.lean) · [Verificador entero](salida_472.py) · [Salida exacta](evidencia_salida_472.txt)

## Dos maneras de trasladar la pregunta

Se mantiene T(n)=n/2 en pares y (3n+1)/2 en impares positivos. R(x)=9x+2. La relación ∼ permite dos relojes de T distintos que comienzan en cero. Un acierto es x∼Rᵈ(x) para algún 1≤d≤7.

Llamemos S a los positivos 11 módulo 15 que siguen en el criterio después de [retirar trece fases y la clase del descenso de 23 pasos](RETIRO_SIETE.md#enunciado). En Lean se escribe `Resto`. Sea S′ el conjunto que queda al quitar de S todos los x con 2^53 divisor de x+472.

**Collatz equivale a exigir acierto sólo en S′.** El teorema [Retiro.salida472](Salida472.lean) permite omitir otra clase entera. La prueba usa un traslado a un número mayor. Para los ejemplos que motivaron esta prueba existe además un traslado a un número menor.

### La clase completa

Si x≡11 módulo 15 y 2^53 divide x+472, poner y=108(x+472)−22528. Entonces y>x, y es par de resto 11 y

    T^53(x)    = T^55(y),
    T^53(R(x)) = T^55(R(y)).

Así x∼R(x) equivale a y∼R(y). Para recuperar este primer salto basta acierto en cada Rⁱ(y), 0≤i<2^48, por el [lema de los pares](RetiroSiete.lean). Todas esas posiciones pertenecen a S′, como se comprueba más abajo. Esto demuestra la suficiencia sin suponer el caso retirado. La necesidad resulta de llegar todos a 1.

### El descenso

Si además 27 divide x+472, poner z=2(x+472)/3−316. Se tiene 0<z<x y z es par de resto 11. Ahora la comparación es

    T^53(x)     = T^54(z),
    T^53(R²(x)) = T^54(R(z)).

Por tanto x∼R²(x) si y sólo si z∼R(z). Se ha cambiado de salto. [Retiro.pequeño y Retiro.descenso472](Salida472.lean) certifican las igualdades y la suficiencia de la pregunta del primer salto en un elemento menor de S′. Para deducir ese primer salto a partir del criterio de siete opciones se usan también posiciones posteriores, en general mayores que x. No se deduce una inducción por tamaño con los siete.

En particular, para B=55+4n, n≥0, se pasa exactamente de

    x = 81·2^B−472    a    z = 27·2^(B+1)−316.

En estas fórmulas el prefijo de imitación crece un paso al bajar el número. La reducción en magnitud no implica una reducción del reloj necesario.

### Por qué las posiciones utilizadas quedan en S′

Se usan los mismos prefijos negativos y la [prueba de unicidad de la posición](PosicionesOnce.lean) de la retirada inicial. Para y, 2^53 divide y+22528. Para z, 2^53 divide z+316. En ambos casos se trata de un número par a de la forma −b módulo 2^53. En la ventana i<2^48 una entrada en una fase par retirada, incluida −472, exigiría

    9^i (4b−1) ≡ 4h−1   módulo 2^55,    h en {10,136,68,34,472}.

Los [diez certificados](evidencia_salida_472.txt) exhiben el único índice posible módulo 2^51 en cada pareja y verifican que falla módulo 2^55. Las fases impares se descartan por paridad. La clase de 23 pasos exige resto 2 módulo 27. El número y tiene resto 17, el número z tiene resto 8 módulo 9 y todos los candidatos posteriores tienen resto 20 módulo 27. Esto verifica la pertenencia requerida. [Retiro.nuevo](Salida472.lean) certifica explícitamente z∈S′ para todos los ejemplos de la progresión.

## La barrera en el nuevo representante

Para todo z positivo con z+316=2^C t, t entero positivo, ninguno de los siete candidatos se reúne con z con ambos relojes ≤C. La prueba escrita adapta la [exclusión de desfases](FUEGO_ONCE.md#términos-independientes-distintos). Se usa el paso 194 en vez de 176 porque el quinto candidato tarda 194 pasos en entrar en un ciclo. A esa altura han entrado los ocho caminos y no hay coincidencia de sitio con peso ajustado igual. La persistencia hacia adelante y la inyectividad en la unión de ciclos descartan todas las alturas de coincidencia equilibrada.

El máximo de las magnitudes negativas es 1 510 222 462, menor que 3^21. Si las constantes difieren, un peso ajustado debe ser menor que 21. Desde el paso 8192 cada pendiente ajustada es mayor que 3^22 después de dividir por la potencia de dos del reloj. Se comprueba durante once pasos y se prolonga por períodos. Si el mayor de los dos índices es al menos 8192, la diferencia de coeficientes de la ecuación entera excede la diferencia de constantes. Quedan 3 173 195 parejas de índices. El [cálculo exacto](salida_472.py) descarta en todas un cociente entero que produzca z positivo. Esta última barrera tiene prueba escrita con cálculo finito, pendiente de formalización en Lean.

En particular, los z∈S′ de la progresión obligan a max(i,j)>B+1 para cada salto, con B arbitrario. Aun después de esta retirada falta obtener encuentros para todos los enteros de S′.

## Reproducción

```sh
python3 -B salida_472.py --alturas 53 54 55 56 59 85 132 512 5082 --copias 0 1 2 3 4 5 6 7 8 4097 --corte 8192
```

Los 90 ejemplos del traslado a y y los 11 que admiten también la reducción a z son controles directos. Los teoremas de traslado, pertenencia y equivalencia se comprueban con `sh comprobar_ocho.sh`. La [continuación en −316](ALTURAS_316.md) da una transformación que se puede repetir reduciendo la altura y dos fórmulas que reducen el tamaño.
