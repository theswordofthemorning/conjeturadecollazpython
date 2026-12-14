# Camaleonas · Cien diferencias por giro propio

[Camaleonas](../CAMALEONAS.md) · [Altura y peso de la ventana](PESO_CAMALEONAS.md) · [Teoremas en Lean](CienGiro.lean) · [Axiomas](axiomas_giros.txt) · [Control independiente](control_cierre.py)

El [ajuste por altura consumida](AJUSTE_CAMALEONAS.md) descarta las seis distancias restantes y eleva la cota a 102.

**Todo giro propio de la palabra de paridades de un ciclo positivo de período mínimo que evita el 1 exige al menos 100 diferencias. Si son exactamente 100, la distancia al extremo más próximo está entre 7 y 12 pasos, ambos incluidos.** Son condiciones necesarias para un ciclo hipotético. Se mantienen las [dos premisas externas](GIROS_CAMALEONAS.md#mapa-índices-y-premisas) de Bařina y Rhin. Las cotas específicas para [media vuelta](MEDIA_CAMALEONAS.md) y [un tercio](TERCIOS_CAMALEONAS.md) siguen siendo 164 y 238.

El atajo es T(x)=x/2 para x par y (3x+1)/2 para x impar. Sea n≥2 el período mínimo y wᵢ la paridad de la entrada i, con índices módulo n. Para 0<h<n se cuentan s posiciones 0≤i<n con wᵢ≠wᵢ₊ₕ. Escribimos d=min(h,n−h). Las afirmaciones son deterministas, para todas las fases y todo h. No se usa una ley de probabilidad sobre las palabras.

La idea es que **el peso de la última ventana está fijado**. Si la ventana actual tiene cinco impares y la última debe tener tres, hacen falta al menos ocho cambios para pasar por cero. Con siete o menos, todo lo que resta tiene peso positivo. Si quedan exactamente ocho hay que admitir todavía un tramo de peso cero.

## Qué aporta el peso de llegada

Suponemos s≤100. Por [el resultado de 94 diferencias](PESO_CAMALEONAS.md) basta d≤26. Comenzamos d pasos antes del mínimo m. Si xᵢ es la entrada i, se cumple x_d=m y xₙ=x₀. Usamos las mismas magnitudes que en esa nota.

- Hᵢ es 1+d más la media de log₂ xⱼ sobre i≤j<i+d.
- El peso actual p es la cantidad de impares en esa ventana. El peso final t es el de la ventana que empieza en n. Coincide con el inicial y satisface t≤⌊631d/1000⌋≤16.
- Se autorizan 2P cambios, con s≤2P. El saldo r es 2P menos los cambios ya gastados. Puede exceder los cambios que realmente quedan.
- Un tramo termina justo después del primer desacuerdo o al cerrar la vuelta. Mide L≤Hᵢ pasos. En el primer caso el peso cambia en ±1 y el saldo disminuye en uno.

### Después del último cero posible

Si p+t>r, la desigualdad se conserva. Cinco hechos permiten estimar desde el final la duración restante.

1. Siempre t≤p+r. Con la desigualdad estricta también p≥r+1−t. El peso es al menos max(t−r,r+1−t).
2. Escribimos j=r+16−t para mantener índices naturales y aⱼ=min(17,max(16−j,j+1−16)). En esta parte 0≤j≤41, r≤41 y 1≤aⱼ≤p. La cota superior para j se sigue de r<p+t y p≤26.
3. Como 2^26≤3^17 y d≤26, durante cada paso del tramo 17(1+Hᵢ₊₁−Hᵢ)≥p. Al sumar y usar L≤Hᵢ se obtiene aⱼ Hᵢ≤17 Hᵢ₊L. Esto lo prueba [PendienteCierre](PendienteCierre.lean).
4. Definimos G₀=1 y Gⱼ₊₁=⌈17 Gⱼ/aⱼ⌉. Por inducción sobre r, desde la altura Hₙ se obtiene Hᵢ≤Gⱼ₊₁ Hₙ. Tras cada desacuerdo j disminuye en uno. Si no hay más, basta Gⱼ≥1.
5. Hay como máximo r+1 tramos. La [inducción de SaldoCierre](SaldoCierre.lean) limita la duración restante por C Hₙ, donde C=42 G₄₂=780178153757352. Descontamos C Hₙ una sola vez del tiempo que falta para terminar.

### Mientras aún se puede llegar a cero

Si p+t≤r ponemos k=r−t. El peso cumple p≤k. Por otro lado, desde el peso inicial t se han consumido 2P−r cambios de una unidad. Así p≤t+2P−r=2P−k, y p tiene la misma paridad que k. El techo conjunto es

    u(k) = min(k, 2P−k, d−((d+k) mod 2)).

En particular, un peso máximo d obliga al siguiente a ser menor. Es posible acotar cada tramo por separado. Sea R(a)=max(1,317a/(200d)). Con el redondeo siempre hacia arriba y en milésimas de la altura inicial, [PrecioCierre](PrecioCierre.lean) usa

    F(0) = 1000,
    F(k) = 1000 + ⌈R(u(k)) F(k−1)⌉     para k≥1.

Cuando k=0, aún puede haber un tramo con p=0. Si acaba en un desacuerdo, el saldo pasa a ser inferior a t y se entra de inmediato en el caso anterior. Esto explica el 1000 inicial. Para k positivo, el primer tramo cuesta a lo sumo Hᵢ y el siguiente empieza a altura ≤R(u(k)) Hᵢ.

El índice inicial 2P−t es a lo sumo 2P y F es creciente. Como Hₙ=H₀≤b+2d+1 si m<2^b, [DuracionCierre](DuracionCierre.lean) da para P≥8

    1000 n ≤ (b+2d+1)(F(2P)+1000 C).

## El descarte

Usamos las [dos comparaciones de período](PESO_CAMALEONAS.md#dos-comparaciones-de-período). En ambos cálculos b=1185 da n<2^65 y permite usar b=80. Con hasta cien diferencias se necesita n≥630118245525664765.

| Presupuesto | Mayor cota entera de n con b=80 | d del máximo | d que sobreviven |
|---:|---:|---:|:---|
| 98 | 522807801853932787 | 9 | ninguno |
| 100 | 1072235421081988730 | 9 | 7, 8, 9, 10, 11, 12 |

Las listas de [tabla_cierre](CienGiro.lean) se evalúan en el núcleo de Lean. Como s es par, al excluir hasta 98 también se excluye 99. Los máximos de la tabla corresponden a la cuenta entera independiente. La cota más alta para s=100 aún admite un intervalo de períodos. El [cálculo posterior](AJUSTE_CAMALEONAS.md) reduce el tiempo disponible durante los tramos de descenso.

## Verificación

Desde esta carpeta se puede reproducir el [control](control_cierre.py) o toda la cadena con [las dependencias de la nota inicial](GIROS_CAMALEONAS.md#reproducir-la-prueba).

    python3 -B control_cierre.py --limite 26
    sh comprobar_giros.sh

El control con fracciones exactas conserva el saldo r sin desplazar y prueba por separado cada peso inicial t. Calcula el máximo por transiciones p→p±1, admite la terminación temprana y comprueba que el precio redondeado lo domina. En la [evidencia](evidencia_cierre.txt) figuran 468 combinaciones de presupuesto, ancho y peso final, 379242 estados y 468 casos de borde p=0 con r=t. Se revisan además 39762 estados de la parte final. El control individual tardó 2,67 s con 13384 KiB de máximo residente.

Con Lean 4.32.2 y Mathlib preparada, la ejecución limpia hasta CienGiro duró 218,94 s y el máximo residente por proceso fue de 5105240 KiB. Se compilaron cuatro módulos de base y 54 de esta carpeta. Coincidieron los siete controles de Python y las 183 consultas de axiomas, 168 de Camaleonas. Para `cien_giro` y `seis_distancias` aparecen sólo `propext`, `Classical.choice` y `Quot.sound`, sin `sorryAx`. Las dos hipótesis externas son argumentos de ambos teoremas.
