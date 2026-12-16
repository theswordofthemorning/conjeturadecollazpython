# Ratón, Leonas, Cigarras y Vicuñas · Los 42 bits del primer encuentro en quince

16 de diciembre de 2026 · C55, B46 y A45 · [Mínimo de quince](QUINCE_DOBLE.md) · [Evidencia](evidencia_levantamiento.txt)

## Enunciado

Se usa T(n)=n/2 en pares positivos y (3n+1)/2 en impares positivos, incluso tras 1. Sean xₖ=9k+2, yₖ=81k+20, h=⌊log₂ k⌋ y H(k)=⌊6h/5⌋ para k≥2²⁰. El [apoyo por huellas](INDUCCION_HUELLAS.md) compara cada lado con ambos lados de todos los índices 0≤l<k. Se usa el mismo plazo para el visitante. La pareja queda cubierta si ambos lados tienen apoyo o si las dos huellas se cruzan y al menos un lado tiene apoyo.

Sea K=12 253 269, el [primer índice sin apoyo en ambos lados con reunión directa en quince](QUINCE_DOBLE.md#la-progresión-restante). Se pregunta para qué d≥0 están cubiertas todas las parejas

    k = K + 2ᵈv,   v entero positivo,   plazo H(k).

**Esto ocurre si y sólo si d≥42.** De hecho, entonces cada lado tiene apoyo por separado. Se excluye v=0 de la pregunta porque H(K)=27. En el propio K la cobertura aparece exactamente al ampliar el plazo hasta 40.

La parte suficiente está [demostrada en Lean](CuarentaQuince.lean). Para la necesidad se usa un único contraejemplo, k=604 731 407 530 069 con h=49 y H=58. Lean comprueba la deducción a partir de la ausencia de apoyo, así como el [criterio de cierre inverso](InversaHuellas.lean). La ausencia de apoyo aquí y en K al plazo 39 se verifica por dos cálculos externos. El resultado sólo caracteriza la garantía uniforme de los desplazamientos de este K.

El [criterio de las dos continuaciones](PESO_UNIFORME.md) recupera este exponente para la regla de visita o corte. En [otra base](CINCUENTA_PESO.md) la regla de las huellas necesita menos bits.

## Dos salidas desde la fecha 40

Sea k=K+2⁴²v con v≥0. La fecha 15 y los pesos en esa fecha se conservan por la [traslación de las paridades](SINCRONIA_DOBLE.md#traslaciones-y-fecha-trece). En K, los dos lados tienen imagen 254 945 465 a fecha 40, con 26 y 24 pasos impares respectivamente. Los incrementos iniciales son 9·2⁴²v y 81·2⁴²v. En la fecha 40 ambos incrementos valen 4·3²⁸v. Se llega al valor común

    z = 254 945 465 + 4·3²⁸v.

Como z≡1 módulo 4, la huella permite la bajada a

    a = (3z+1)/4 = 191 209 099 + 3²⁹v.

Éste es también T²(z). Para v par, a es impar y se permite terminar la huella en T(a). Para v impar, a es par y se baja a a/2. El extremo alcanzado es T⁴³(xₖ)=T⁴³(yₖ) en los dos casos.

| Desplazamiento | Extremo | Índice l |
|---|---|---|
| v=2t | yₗ | 3 540 909 + 3²⁶t |
| v=2t+1 | xₗ | 3 812 809 365 221 + 3²⁷t |

Se tiene l<k por comparación de términos constantes y porque 3²⁶<3²⁷<2⁴³. La visita desde el índice menor usa fecha cero. Esto da apoyo a los dos lados con cualquier plazo común H≥40. Si v≥1, h≥42 y H(k)≥50. Todo desplazamiento positivo divisible por 2ᵈ con d≥42 también es divisible por 2⁴².

Para K se usa la primera fila con t=0. A plazo 39 faltan los dos apoyos por el recuento de abajo. Como todo testigo a plazo menor seguiría siendo válido en 39, queda fijado el umbral 40. [CuarentaQuince](CuarentaQuince.lean) formaliza los dos caminos, la monotonía del apoyo y la deducción del umbral.

## Un solo índice descarta los exponentes menores

Tomar B=K+275·2⁴¹=604 731 407 530 069. Para cada d≤41 sirve v=275·2^(41−d)>0. Las dos órbitas se juntan en 15, pero al plazo 58 ambos lados carecen de apoyo. Por tanto la pareja queda pendiente, a pesar del cruce de sus huellas.

El cálculo de la fecha 135 en `CuarentaQuince.posterior` da

    T¹³⁵(x_B) = T¹³⁵(y_B) = 13 464 292 121 997 455 = y₁₆₆₂₂₅₈₂₈₆₆₆₃₅.

En una inducción simultánea basta esa salida hacia un índice estrictamente menor. Aquí no se exige que sea la primera. La falta de apoyo al plazo fijado no impide una salida posterior.

## Recorrer las huellas al revés

Sea P la unión de las huellas de la pareja en estudio. Se busca un punto de P que esté también en la huella de un visitante anterior. Basta considerar cada valor z de los dos prefijos visitantes, con fechas 0…H, y decidir si desde z se puede llegar a P por las [operaciones de la huella](HUELLAS_PREFIJO.md#cadenas-decrecientes).

Para a+1=2ʳu, u impar, escribir F(a)=3ʳu. Sea M una cota para los valores z en estudio. Se invierte **una sola vez** la operación final de la huella. Desde b∈P se generan las semillas siguientes, reteniendo los resultados positivos ≤M.

- El propio b.
- (2b−1)/3 cuando b≡2 módulo 3.
- (b−1)/2 cuando b es impar y F((b−1)/2)≡3 módulo 4.

No se descarta de antemano un b mayor que M. Una de sus semillas puede ser pequeña. Después se cierran las semillas por las cuatro operaciones siguientes, manteniendo el límite M sobre cada resultado.

| Predecesor de a | Condición |
|---|---|
| 2a | Siempre |
| (4a−1)/3 | a>1, a≡1 módulo 3 |
| (3a+1)/2 | a impar |
| 2a+1 | F(a)≡3 módulo 4 |

La última fila usa F(2a+1)=3F(a). Cada predecesor es mayor que a. Si un visitante z≤M llega a P, las bajadas previas a la última operación dejan todos sus puntos intermedios por debajo de z o iguales a z. Al invertir el camino se obtiene z dentro del cierre. La vuelta se sigue aplicando las operaciones directas. [InversaHuellas](InversaHuellas.lean) prueba las equivalencias locales y que todo cierre que contenga las semillas y los pasos contiene los posibles z. Esto permite certificar la ausencia de apoyo excluyendo del cierre todos los valores de los prefijos visitantes.

**Los múltiplos de tres se conservan durante el cierre.** Una bajada puede producirlos. En cambio, para comprobar si a es un iterado ordinario de un visitante se excluyen, pues los dos extremos evitan los múltiplos de tres y T conserva esta propiedad.

### Comprobar visitantes

Para cada a del cierre que evita los múltiplos de tres, se buscan los visitantes posibles con 0…H pasos de T. En cada nodo se acepta un valor si es congruente con 2 módulo 9 y menor que xₖ o con 20 módulo 81 y menor que yₖ. Las preimágenes de T son 2a y, cuando es entero, (2a−1)/3. Esta última sólo se sigue si evita los múltiplos de tres, lo que equivale a a≡2 u 8 módulo 9.

Para podar, si quedan r pasos hacia atrás basta la cota Lᵣ donde L₀≥yₖ₋₁ y Lᵣ₊₁=⌊(3Lᵣ+1)/2⌋. La cota es creciente y domina toda imagen posible de un extremo anterior en hasta r pasos. Se descarta el nodo si su valor supera Lᵣ.

## Dos comprobaciones finitas

El [control](control_levantamiento.py) construye P dos veces, por expansión iterativa y por recursión. Los dos programas siguientes reciben k, H, el tamaño de P y sus elementos. En ambos la detección de un contacto es suficiente para terminar. Para declarar ausencia deben agotar la búsqueda.

### Bandas hasta el máximo

[bandas_levantamiento.cpp](bandas_levantamiento.cpp) calcula primero el máximo exacto M de los dos prefijos anteriores con todos los l<k. Para cada lado, las imágenes se agrupan en progresiones de paso impar A, con n valores y último término s. Al separar por paridad, las paridades alternan desde s y se obtienen después de T dos progresiones de pasos A y 3A. Se actualiza el máximo con s y se poda cuando ni aplicando r veces la cota ⌊(3s+1)/2⌋ se superaría el máximo conocido en los r pasos restantes. Se inicia con (n,s,A) igual a (k,9k−7,9) y (k,81k−61,81).

Con M fijado, se divide cada intervalo [2ⁿ,2ⁿ⁺¹) desde n=2 en cuatro partes iguales. Los valores 1, 2 y 3 ocupan bandas separadas. Cada predecesor de una bajada multiplica por lo menos por 5/4. Para (4a−1)/3 se usa a≥4. Así toda arista sube de banda. Se ordena cada banda, se eliminan las repeticiones y se envían los predecesores a las bandas siguientes. Aquí L₀=yₖ₋₁.

### Partición por tamaño

[corte_levantamiento.cpp](corte_levantamiento.cpp) usa un umbral C=(81k+19)·2ᵐ. Hasta C construye el cierre inverso en orden creciente con cinco colas, una inicial y cuatro correspondientes a las fórmulas inversas, todas crecientes en su dominio. Para las preimágenes ordinarias puede usar L₀=81k+19 porque el último entero menor que yₖ que cumple la condición de y es yₖ₋₁.

Por encima de C se recorre hacia delante. En fecha j se fija l=r+2ʲt con 0≤r<2ʲ y 0≤l<k. La imagen es z+At con A impar. Se separan t par e impar y se aplica T a cada progresión. Para poder superar C en alguna fecha desde j hasta H, el mayor término debe alcanzar al menos Dⱼ, donde

    D_H = C+1,    Dⱼ = ⌈(2Dⱼ₊₁−1)/3⌉.

Se deduce de T(a)≤(3a+1)/2. Para cada imagen que ya supera C se desarrollan las bajadas y la última operación hacia delante. Si 2a+1 es menor que el mínimo de P, se descarta la rama. Ambos recorridos incluyen todas las fechas de 0 a H y se separan por el valor inicial de cada cadena.

### Resultados

| k | H | Huella de x | Huella de y | Intersección | Unión | Apoyo en algún lado |
|---:|---:|---:|---:|---:|---:|---|
| 12 253 269 | 39 | 86 | 84 | 58 | 112 | No |
| 12 253 269 | 40 | 91 | 89 | 63 | 117 | Sí, ambos por la prueba escrita |
| 604 731 407 530 069 | 58 | 134 | 132 | 106 | 160 | No |

En B, M=86 492 428 338 786 574 583 938 229. El recorrido por bandas trata 127 385 889 valores distintos. En 84 924 653 de ellos se buscan preimágenes de T. El segundo programa, con m=25, obtiene 11 482 634 valores en la parte baja y comprueba directamente 22 741 visitas sobre el umbral. Los dos recuentos usan unidades diferentes. Coinciden en la ausencia de todo contacto. En K se usa m=15.

Se admiten 1≤k≤2⁵¹ y 0≤H≤60. Las operaciones sobre imágenes usan enteros sin signo de 128 bits. Los valores en los prefijos más uno no superan (81k+21)(3/2)⁶⁰<2⁹⁴. El paso de una progresión no supera 81·3⁶⁰<2¹⁰². Los productos con el último parámetro de una progresión no vacía están acotados por su imagen máxima. Se admiten entradas de P entre 1 y 2¹⁰⁰−1. Estos límites son aritméticos. El coste de tiempo y memoria depende del caso.

## Reproducción

En esta carpeta, con D externo en LEAN_PATH y los objetos del [mínimo de quince](QUINCE_DOBLE.md#reproducción), ejecutar

    lean --version
    for f in CuarentaQuince InversaHuellas
    do
        lean -j1 -o "$D/$f.olean" "$f.lean" || exit 1
    done
    for f in bandas_levantamiento corte_levantamiento
    do
        g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -Wconversion "$f.cpp" -o "$D/$f" || exit 1
    done
    python3 -B control_levantamiento.py "$D/bandas_levantamiento" "$D/corte_levantamiento" cruce_levantamiento_20261216.jsonl

Para regenerar las [tres filas](cruce_levantamiento_20261216.jsonl) en otro destino, sustituir el último argumento por `"$D/cruce" --generar` y comparar con `cmp "$D/cruce" cruce_levantamiento_20261216.jsonl`.

Se controla M con aritmética entera de Python, usando la primera imagen de cada clase y la cota multiplicativa sobre la imagen más uno. En 486 consultas pequeñas se contrasta además con la expansión directa de todos los visitantes. Se verifican 23 entradas inválidas, la identidad de los dos caminos en 66 desplazamientos y la visita posterior de B. La [evidencia](evidencia_levantamiento.txt) conserva los axiomas, versiones, contadores y SHA-256. Los programas de enumeración y las dos instancias negativas siguen fuera del núcleo.
