# Tritonas · Ventaja de impares y reducción por el término intermedio

14 de diciembre de 2026 · [Peso efectivo](PESO_POTENCIAS.md) · [Intercambios](INTERCAMBIOS.md) · [Recorrido](RECORRIDO.md)

En orden directo hay una condición necesaria para cualquier peso proporcional. Antes del corte, el camino que llega a 1 debe haber consumido **al menos tres impares más** que el otro. En cuatro progresiones de peso 38, al alcanzar esa diferencia aparece la pareja (9y+8,y). La podemos sustituir por una pareja cruzada de peso 34 que ahorra 11 o 12 pasos. El intercambio ordinario nunca se produce en los caminos originales hasta la fecha de la mejora.

## Condición de prefijo

T actúa en los positivos por n/2 en los pares y (3n+1)/2 en los impares, aun después de 1. Se usan [los cortes de una mejora](PESO_POTENCIAS.md#dominio-y-peso) de 2ᴴ con H=2k+1 y k≥1. Sea (u,v) una ordenación de (z,3z+2) que llega a (1,1+3^(k+1)) en j=t+l pasos. Escribir uᵢ=Tⁱu, vᵢ=Tⁱv y pᵢ,qᵢ para los pesos consumidos hasta i, contando las entradas impares en las posiciones 0,…,i−1. Se tiene

    vₜ=2ˡ+w,    w>0,    peso_l(w)=k+1,    l≤2k.

Sea ε=1 para v=3u+2 y ε=−1 para u=3v+2. La proporcionalidad significa pⱼ=qₜ+ε. Poner aᵢ=ε+qᵢ−pᵢ. Entonces **existe i<t con aᵢ≤−2**. En orden directo esto exige pᵢ≥qᵢ+3. En orden cruzado exige pᵢ≥qᵢ+1. La condición no presupone cota sobre el peso. Si D=qₜ+ε≤38, la [proporcionalidad](PESO_POTENCIAS.md#por-qué-p-tiene-que-ser-d) ya está demostrada.

**Prueba.** Supongamos que aᵢ≥−1 hasta t. En t esto es automático, pues aₜ=pⱼ−pₜ≥0. Para abreviar, en un sitio escribir a,x,y por aᵢ,uᵢ,vᵢ. Se conservan las condiciones

    si a≥0,    R=y+2ᵃ−3ᵃ(x+1)≤1,
    si a=−1,   3y≤x+1.

En la salida directa R=1 y en la cruzada 3y=x−2. Si tanto a como el nuevo índice son no negativos, las fórmulas de T dan

| Paridades de x,y | 2R después del paso |
|---|---|
| par, par | R+2ᵃ−3ᵃ |
| impar, impar | 3R+1−2ᵃ |
| par, impar | 3R+1+2ᵃ−3^(a+1) |
| impar, par | R |

El lado derecho es a lo sumo tres en cada caso y el izquierdo es par. De a=0 a −1, x es impar e y par. De y≤x+1 se obtiene 3T(y)≤T(x)+1. En −1, si ambas paridades coinciden, 3y≤x+1 implica 3y≤x y el paso preserva la condición. Para volver a cero, x es par e y impar y se obtiene T(y)≤T(x)+1.

Por otra parte, en el tramo restante desde x=uₜ hay aₜ impares. El [mínimo del término aditivo](POTENCIAS.md#por-qué-hacen-falta-diez-factores-de-dos) es 3^aₜ−2^aₜ. Como se llega a 1, esto da 3^aₜ(x+1)≤2ˡ+2^aₜ. Por tanto R≥w y resulta w=1. Desde 1 se consumen como máximo k impares en l≤2k pasos, contradicción. [BarreraPeso.lean](BarreraPeso.lean) prueba la conservación y ambos órdenes por inducción.

## La pareja de razón nueve

Para cualquier y>0 tal que 3∣y+1, si Tⁿ(9y+8)=1, existe x∈{y,3y+2} tal que

    3∣x+1,    Tⁿx=Tⁿy,    Tⁿ(3x+2)=1.

El término intermedio 3y+2 sigue a uno de los extremos. Cuando y es impar, T lleva la terna (y,3y+2,9y+8) a la misma forma con primer argumento T(y). Al encontrar un y par, quedan al menos dos pasos porque 9y+8>2 y toda llegada a 1 en n pasos empieza a lo sumo en 2ⁿ. Las dos posibilidades son

| y par | Igualdad en dos pasos | x que se elige |
|---|---|---|
| 4b | T²(3y+2)=T²(9y+8)=9b+2 | y |
| 4b+2 | T²(3y+2)=T²y=3b+2 | 3y+2 |

La elección se transporta hacia atrás por los pasos impares comunes. La inducción en n de [IntermedioPeso.lean](IntermedioPeso.lean) comprueba también los pesos. En la primera fila el término intermedio consume un impar más que el extremo derecho, y en la segunda uno menos que el izquierdo.

Esto se aplica si una mejora directa presenta (9y+8,y) después de L>0 pasos. Se usa x como nuevo origen y se llega en orden cruzado L pasos antes. En particular se tienen estas dos identidades para todo b natural.

| L | z | y | Tᴸz | Tᴸ(3z+2) | Pesos |
|---:|---|---|---|---|---|
| 11 | 12944+24576b | 512+972b | 9y+8 | y | 6 y 3 |
| 12 | 42272+49152b | 836+972b | 9y+8 | y | 6 y 3 |

En ambas filas y es múltiplo de cuatro. Recíprocamente, en una mejora cruzada desde ese y de peso g con fecha j≥2 y L+j≤H se puede anteponer el tramo para producir una directa de peso g+4 a fecha L+j. El recorrido hasta 1 gana seis impares iniciales y pierde uno al pasar de 3y+2 a 9y+8. El otro gana tres y pasa a contar un peso efectivo adicional por el cambio de orden. La cola y el defecto se conservan. En caso de empate, z<2ᴴ por la pendiente y el peso positivo hasta 1. Es el teorema `antepone`.

## Cuatro familias sin intercambio ordinario

Para cada fila se permite k=k₀+3³⁸n con n natural. El testigo directo tiene g=38 y su fecha es J. El cruzado tiene g=34 y llega a fecha J−L. Los cuatro casos tienen el mismo defecto d en ambas orientaciones dentro de cada fila.

| k₀ | d | L | J | w |
|---:|---:|---:|---|---:|
| 205144686131636494 | 57 | 12 | H−1 | 626331 |
| 671221345255447014 | 48 | 11 | H | 410011 |
| 1105712497913631220 | 57 | 11 | H−2 | 626331 |
| 1347016904728559848 | 57 | 11 | H | 626331 |

Para los orígenes directos certificados se cumple

    Tⁱz ≠ 3Tⁱ(3z+2)+2    para cada 0≤i≤J.

[El generador](control_intermedio_peso.py) parte de tres patrones cruzados con los que construye cuatro ejemplos. Se busca el índice k₀ de dos maneras. Si el término del prefijo cruzado es c y A es el término aditivo de los L pasos desde 3z+2, el nuevo c directo es 2ᴸc+3³⁴A. Se levanta la clase de k con la ecuación de z. Por separado, de los 81 levantamientos del resto para la clase cruzada se elige aquel que da el resto ternario exigido de y módulo 243. La condición binaria se controla en el representante. Los dos métodos coinciden y la [salida](evidencia_intermedio_peso.txt) da las fechas y longitudes.

[SinIntercambio.lean](SinIntercambio.lean) prolonga el representante binario junto con el testigo cruzado y comprueba la obstrucción en dos tramos. Antes del corte directo, los dos lados de la desigualdad difieren ya módulo 2^(N−i), siendo N la longitud certificada del representante. A partir del corte, al camino desde 3z+2 le quedan como máximo k+1 impares. Si su sitio fuese a lo sumo 2^(J−i), llegaría a lo sumo a 3^(k+1). Por tanto su sitio supera 2^(J−i), mientras el de z es a lo sumo esa potencia porque llega a 1.

Los ejemplos muestran que buscar sólo la aparición exacta del par intercambiado deja escapar algunas reducciones. La [clasificación hasta peso 36](PESO_POTENCIAS.md#las-mejoras-en-orden-directo) sigue siendo exhaustiva. La [enumeración directa hasta 38](ORDEN_DIRECTO.md) sitúa estos cuatro patrones entre los 1172 admisibles. Queda abierto si siempre se puede sustituir una mejora directa por una cruzada.

## Verificación

Tras [compilar los certificados por peso](PESO_POTENCIAS.md#reproducción-y-alcance), con el mismo directorio temporal en `LEAN_PATH`,

```bash
set -eo pipefail
python3 -B control_intermedio_peso.py --salida "$LEAN_PATH/IntermedioDatos.lean" |
    diff -u evidencia_intermedio_peso.txt -
cmp IntermedioDatos.lean "$LEAN_PATH/IntermedioDatos.lean"
for f in BarreraPeso IntermedioPeso SinIntercambio IntermedioDatos
do
    lean -R .. -o "$LEAN_PATH/$f.olean" "$f.lean"
done
```

[IntermedioDatos.lean](IntermedioDatos.lean) verifica los cuatro certificados por el núcleo y da el enunciado para todo n. Con Lean 4.32.2 las consultas de axiomas de los cuatro módulos sólo requieren propext, Classical.choice y Quot.sound en conjunto. El control independiente coteja por pasos la ventaja de tres impares y los restos anteriores al corte.
