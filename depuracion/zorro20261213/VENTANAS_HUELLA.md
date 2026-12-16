# Ratón, Leonas, Cigarras y Vicuñas · Seis exponentes mínimos por huellas

16 de diciembre de 2026 · C58, B49 y A48 · [Seis bases](CINCUENTA_PESO.md#las-seis-parejas-pendientes) · [Evidencia](evidencia_ventanas.txt)

## Resultado y alcance

Se usa T sobre enteros positivos, n/2 en pares y (3n+1)/2 en impares, continuando después de 1. Escribimos xₖ=9k+2, yₖ=81k+20. Para k≥2²⁰ tomamos h=⌊log₂ k⌋ y H=⌊6h/5⌋. El apoyo compara la [huella](HUELLAS_PREFIJO.md#cadenas-decrecientes) de cada lado de k con la de algún lado de l, 0≤l<k. Ambos relojes recorren de 0 a H inclusive, con el mismo H de k. La longitud de las bajadas de la huella se cuenta aparte.

Para cada base b de la tabla se determina el menor d≥0 tal que **todo k=b+2ᵈt, con t entero positivo, tiene cobertura por huellas al plazo de k**. En la clase 30 805 módulo 32 768 los dos lados se reúnen en 15 y basta que uno tenga apoyo. En general la cobertura pide ambos apoyos, o reunión por huellas y al menos un apoyo. Así se transmite la hipótesis de llegada a 1 para los índices menores, cuando se dispone de ella.

| Base b | d por visita o corte | d por huellas | u | k=b+2^(d−1)u sin apoyo | h | H | Salida posterior |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 253 269 | 42 | 42 | 275 | 604731407530069 | 49 | 58 | 135 |
| 64 125 013 | 48 | 48 | 321 | 45176733826185301 | 55 | 66 | 157 |
| 77 363 285 | 60 | 60 | 2603 | 1500527338245888702549 | 70 | 84 | 98 |
| 98 236 501 | 71 | **63** | 1569 | 7235735362912669857877 | 72 | 86 | 168 |
| 119 863 381 | 60 | **54** | 33 | 297237575526316117 | 58 | 69 | 104 |
| 132 839 509 | 47 | 47 | 95 | 6685030829717589 | 52 | 62 | 130 |

La primera frontera ya se conocía por [dos comprobaciones inversas](LEVANTAMIENTO_QUINCE.md#dos-comprobaciones-finitas). Cada fila aporta una garantía universal y un testigo finito con un bit menos. El mismo testigo descarta **todos** los exponentes menores, pues 2^(d−1)u es múltiplo positivo de cada período menor. Los exponentes mayores heredan la garantía. El plazo se vuelve a calcular para el índice efectivo y por tanto es idéntico al usar el testigo en todas esas exclusiones.

[MinimosVentanas](MinimosVentanas.lean) formaliza las seis garantías superiores, la herencia, la implicación de cada exclusión y una salida posterior concreta en cada fila. En la cuarta fila el valor común en 168 es 21 798 050 691 842 017 368 656 y cumple el corte 2(z+1)≤xₖ. Las otras cinco salidas alcanzan el extremo de un índice menor. La última columna exhibe una fecha suficiente. No se afirma que sea la primera fecha de apoyo.

**Las seis hipótesis de ausencia de apoyo se verifican fuera de Lean.** Los controles exactos que siguen comprueban esas instancias. La falta de una arista al plazo fijado deja abierta la inducción sobre los índices pendientes. Todos los testigos de la tabla se reúnen internamente.

La [ventana del origen](RETORNO_VENTANAS.md) vuelve a comprobar los 891 mínimos de esta tabla sin expandir el árbol inverso. En el testigo de la primera fila se obtiene una [nueva frontera de 129 bits](PLAZOS_RETORNO.md).

## Dos paridades para la quinta base

En las filas primera, segunda, tercera y sexta basta la [regla de visita o corte](PESO_UNIFORME.md) y la reunión de los dos lados. En la cuarta se usa el [residuo 50](CINCUENTA_PESO.md#el-residuo-50). Para b=119 863 381 distinguimos t par e impar en k=b+2⁵⁴t. Denotamos por D la bajada (3a+1)/4, por V la mitad entera permitida en un impar, por P la mitad de un par y por I el último paso T sobre un impar.

- **t=2q.** En fecha 42 ambos lados valen 16 833 933 377+5 059 980 462 358 093 824q. La cadena DDVPDV seguida de I alcanza 1 331 590 433+400 252 360 791 997 656q. Este valor es T²(yₗ) para l=65 757 552+19 765 548 681 086 304q.
- **t=2q+1.** En fecha 52 ambos lados valen 600 378 545 182 767 785+1 200 757 082 375 992 968q. Una D seguida de I da directamente yₗ para l=8 338 590 905 316 219+16 677 181 699 666 569q.

En ambos casos l<k. Los dos pasos V del primer camino parten de valores 5 módulo 8 y 23 módulo 32, respectivamente. Para a+1=2ʳv con v impar dan 3ʳv≡1 módulo 4, como exige la regla. Los valores iniciales de las cadenas se obtienen trasladando las paridades de 42 y 52 pasos. [ParidadesVentanas](ParidadesVentanas.lean) comprueba las identidades y cada permiso de paso. Como t>0, h≥54 y ambos plazos parciales caben en H.

## Ventanas para el mínimo

Sea P la unión de las dos huellas de k. Para cada b de P se invierte sólo la última operación posible del visitante. Las semillas s son b, (2b−1)/3 si b≡2 módulo 3, y (b−1)/2 si b es impar, s>0 y 3ʳv≡3 módulo 4 para s+1=2ʳv con v impar. El problema se reduce a decidir si existe un prefijo anterior que acaba en z y una cadena de bajadas de z a s. Esta separación sigue [InversaHuellas](InversaHuellas.lean).

Sea y=81k−61 el mayor origen anterior y s₀ la menor semilla. Se exigen las desigualdades

    3ᴴ H < 2ᴴ (s₀−1)
    3^(L+1) 3ᴴ (y+1) < 4^(L+1) 2ᴴ (s₀−1).

Si el visitante parte de a y llega a z en j+i≤H, elegimos j de manera que m=Tʲ(a) sea mínimo en todo ese prefijo. Así m≤a≤y, z=Tⁱ(m) y ningún valor del prefijo baja de m. Para n bajadas de z a s se tiene

    4ⁿ (s−1) ≤ 3ⁿ (z−1)
    2ⁱ (z+1) ≤ 3ⁱ (m+1).

La primera desigualdad se obtiene en cada bajada trasladando por 1. La segunda resulta de 2(T(a)+1)≤3(a+1). Por tanto m≥H, m≥⌈2ᴴ(s₀−1)/3ᴴ⌉−1 y n≤L. El primer programa usa el menor L que cumple la segunda cota estricta.

### Control del error

Si p cuenta los impares de los i pasos desde m, se tiene

    3ᵖ m ≤ 2ⁱ z ≤ 3ᵖ (m+i).

Para verlo, en cada prefijo de longitud t≤i el factor sin términos aditivos es λ=3^(pₜ)/2ᵗ. Por inducción el valor actual está entre λm y λ(m+t). Como es al menos m y t≤m, se deduce λ≥1/2. El siguiente paso par conserva el margen y el impar añade 1/2, que cabe en el aumento 3λ/2 del margen. Esta elección del mínimo evita multiplicar el ancho de las ventanas por el máximo crecimiento de la órbita.

En cada bajada de a a b con factor N/D, se verifican D(b−1)≤N(a−1) y N(a+1)≤D(b+1). Los factores individuales son 1/2, 3/4 y 2/3. Las dos desigualdades se componen por multiplicación. En n bajadas resulta N/D=2ᵘ3ᵛ/(2ʷ3ʳ), con u,v,r≤n y w≤2n. Combinando con el sufijo de T y absorbiendo sus potencias en v y w se obtiene la condición necesaria

    2ʷ3ʳ(s−1) ≤ 2ᵘ3ᵛ(m+H)
    2ᵘ3ᵛm ≤ 2ʷ3ʳ(s+1)
    u,r≤L,   v≤H+L,   w≤H+2L.

[VentanasHuella.necesario y excluir](VentanasHuella.lean) formalizan la reducción. Dados e=v−r y f=w−u basta recorrer los enteros de

    [(s−1)·2ᶠ/3ᵉ − H, (s+1)·2ᶠ/3ᵉ].

Se intersecta con las cotas del mínimo. Los rangos −L≤e≤H+L y −L≤f≤H+2L permiten exponentes de signo contrario. Se incluyen los extremos y se hacen los redondeos con enteros. Al permitir más combinaciones de las necesarias aparecen posibles mínimos adicionales que se comprueban después.

## Dos controles de las fronteras

El [recorrido por semillas](ventanas_huella.py) construye la unión de las huellas con conjuntos, invierte la última operación y fusiona las ventanas de cada exponente. Para cada m conservado se itera T desde m, deteniéndose si se baja de m o ya es imposible alcanzar la menor semilla. La cota de retorno es la iteración de ⌊2a/3⌋ desde s₀, porque si T(b)≥a entonces b≥⌊2a/3⌋. Desde cada valor posible se prueban recursivamente las bajadas estrictas hasta una semilla. Se retiene el primer i que funciona y la disponibilidad H−i, que incluye todos los relojes anteriores compatibles con i mayores.

Desde cada m que supera la prueba se recorren las preimágenes ordinarias de T hasta H−i pasos. Se comprueba el origen en cada nodo, incluido el inicial. Se permite 2z y, si z es 2 u 8 módulo 9, también (2z−1)/3. Los orígenes xₗ e yₗ nunca son múltiplos de 3 y T conserva esta propiedad. Por ello se excluyen los múltiplos de 3 de los prefijos ordinarios. **La prueba de las bajadas admite los múltiplos de 3.** Con j pasos disponibles se usa la cota superior obtenida de y aplicando j veces ⌊(3a+1)/2⌋ y se descarta bajar de m.

El [control por un centro común](control_ventanas.py) genera de nuevo P por recursión. Admite como semillas provisionales las mitades enteras de todos los objetivos impares, sin exigir su permiso. Comprueba para cada una de las semillas ampliadas que hay enteros e y t, con −1≤e≤59, tales que

    xₖ−E ≤ (s−1)·2ᵗ/3ᵉ ≤ (s+1)·2ᵗ/3ᵉ ≤ xₖ+E.

Los radios E en orden de tabla son 5, 5, 9, 5, 6 y 5. También se comprueban las dos cotas estrictas con L=132 para las semillas ampliadas. Al multiplicar la desigualdad de la ventana por 2ᵗ/3ᵉ se puede sustituir el recorrido por semillas por uno centrado en xₖ. Para cualquier mínimo posible hay enteros A,B con −1−H−132≤B≤59+132 tales que

    (xₖ−E)·2ᴬ3ᴮ − H ≤ m ≤ (xₖ+E)·2ᴬ3ᴮ.

Para cada B se recorren todas las potencias binarias que permiten 1≤m≤y. Se usan fracciones exactas, se suman las entradas y salidas de los intervalos y se calculan las huellas reales de plazo cero de Tⁱ(m) contra P. La relajación inicial se elimina en esa prueba. La lista ordenada de pares (m,H−i) debe coincidir en su totalidad con el primer cálculo.

El [segundo recorrido de orígenes](origen_ventanas.cpp) agrupa cada bloque de preimágenes pares antes de la siguiente impar y permite bajar de m. Comprueba los extremos incluso cuando ya no quedan pasos. Usa enteros de 128 bits sin signo, con k<2⁷⁷ y H≤100. Con más de 60 pasos restantes lleva menos de 40 duplicaciones de un valor menor que 2⁸⁴. Con hasta 60 pasos se aplica la cota superior de los prefijos, menor que 2¹²⁰ porque 3⁶⁰<2⁹⁶. La guarda de 125 bits precede a las nuevas duplicaciones.

| Base | L por semillas | Ventanas unidas | Enteros | Mínimos retenidos | En P | Con i=0 | Nodos con piso m | Nodos sin piso |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 12253269 | 90 | 8935 | 532412 | 134 | 58 | 116 | 1988275 | 3790194 |
| 64125013 | 103 | 11457 | 776700 | 158 | 73 | 144 | 8439951 | 15753369 |
| 77363285 | 129 | 18040 | 1550682 | 222 | 92 | 194 | 183056828 | 355082576 |
| 98236501 | 130 | 18398 | 1600445 | 127 | 54 | 115 | 131747729 | 246835761 |
| 119863381 | 106 | 12382 | 873597 | 141 | 72 | 128 | 11515185 | 22711217 |
| 132839509 | 96 | 9988 | 632802 | 109 | 59 | 102 | 3046019 | 6163734 |

Los [891 pares de frontera y mínimo](raices_ventanas_20261216.txt) se codifican mediante k, m y el máximo tiempo disponible H−i. Hay 408 mínimos en P. Otros 391 llegan a P por una huella sin consumir reloj ordinario y los 92 restantes necesitan un sufijo positivo. El [cruce](cruce_ventanas_20261216.jsonl) cuenta una vez cada mínimo dentro de su frontera. Los dos recorridos inversos dan **cero orígenes** en 339 793 987 y 650 336 851 nodos respectivamente. Los nodos son visitas de los algoritmos y pueden repetir valores.

En [el cotejo pequeño](bordes_ventanas.py), para 1≤k≤160 y 0≤H≤8 se forma literalmente la unión de las huellas anteriores. De los 1440 casos, 740 incumplen la primera desigualdad estricta. En los otros 700 coinciden los dos recorridos con la unión literal, con 680 apoyos y 20 dobles. Se incluyen 140 casos de plazo cero.

## Reproducción

Con un directorio externo D en LEAN_PATH y los objetos de [CincuentaPeso](CINCUENTA_PESO.md#reproducción) e [InversaHuellas](LEVANTAMIENTO_QUINCE.md#reproducción), ejecutar desde esta carpeta

    lean --version
    for f in VentanasHuella ParidadesVentanas MinimosVentanas
    do
        lean -j1 -o "$D/$f.olean" "$f.lean" || exit 1
    done
    g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -Wconversion origen_ventanas.cpp -o "$D/origen_ventanas"
    python3 -B ventanas_huella.py tabla "$D/raices" "$D/cruce"
    cmp "$D/raices" raices_ventanas_20261216.txt
    cmp "$D/cruce" cruce_ventanas_20261216.jsonl
    python3 -B control_ventanas.py "$D/origen_ventanas" "$D/raices" "$D/cruce"
    python3 -B bordes_ventanas.py "$D/origen_ventanas" 160 8

Para repetir sólo la cuarta exclusión con el recorrido por semillas, usar
`python3 -B ventanas_huella.py caso 7235735362912669857877 86`.
La [evidencia](evidencia_ventanas.txt) incluye versiones, axiomas, tamaños de las búsquedas y sumas SHA-256. La cuestión siguiente es si las rutas de apoyo encontradas pueden deducirse de las paridades de una base sin buscar antes un testigo de frontera.
