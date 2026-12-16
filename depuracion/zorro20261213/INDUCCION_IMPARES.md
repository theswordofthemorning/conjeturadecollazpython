# Ratón, Leonas, Cigarras y Vicuñas · Inducción sólo sobre índices impares

16 de diciembre de 2026 · C73, B64 y A63 · [Índice distinguido](AISLAMIENTO_RED.md#un-índice-distinguido-por-terminal) · [Red](RED_HUELLAS.md) · [Controles](CONTROL_SUMIDEROS.md#reproducción) · [Evidencia](evidencia_sumideros.txt)

## Códigos elegidos

Se usa el mapa T en enteros positivos, con a/2 para los pares y (3a+1)/2 para los impares, sin detenerse en 1. El código 2k representa xₖ=9k+2 y 2k+1 representa yₖ=81k+20. Si l es el índice distinguido de un terminal, elegir el código

    v(l) = 2⌊l/9⌋+1  si l≡2 módulo 9,
           2l         en otro caso.

Su origen es siempre xₗ, pues yⱼ=x₉ⱼ₊₂. Se utiliza el código menor cuando hay dos representaciones. Aparte de x₀=2, los códigos elegidos son exactamente

- xₖ para k≡1,5,7 módulo 8 con k≢2 módulo 9,
- yₖ para k≡3,5,7 módulo 8.

Así todos los índices de las obligaciones son impares, salvo la base inmediata. El código, en cambio, puede ser par o impar.

## Equivalencia e inducción

**Collatz equivale a la llegada a 1 de todos los orígenes elegidos.** En efecto, desde cualquier entero positivo hay una ruta de bajadas a algún terminal s por descenso estricto. El origen elegido de s lo alcanza a su vez por bajadas a fecha cero. Las bajadas conservan la reunión de órbitas y por tanto la llegada a 1. La otra dirección se obtiene por restricción.

Fijar para cada código v un límite de índices L(v) y un plazo H(v). Un descenso permitido es un camino en la red de huellas desde el origen de v hasta el de un **código elegido w<v**. Se admiten intermediarios de cualquier lado de índices inferiores a L(v), con plazos 0…H(v). Basta probar la llegada de los orígenes elegidos positivos sin descenso permitido. La inducción fuerte en v usa la hipótesis en w. Si hay empate de índices, el lado x precede al y. [InduccionImpares](InduccionImpares.lean) formaliza ambas equivalencias. No se requiere que los intermediarios sean elegidos ni que ya se haya resuelto su llegada.

## Por qué el coste adicional viene del lado derecho

Para l<L hay un código elegido v≤2l en la componente de xₗ desde la fecha cero. Aplicar R a xₗ y elegir un terminal s de 6l+1. Si s=6j+1, se tiene j≤l. Si s=3j, la primera bajada desde 6l+1 es V o D. V lleva a 3l. D lleva a b=(9l+2)/2, coprimo con 3. En una cadena desde un valor coprimo b hasta un múltiplo de 3 se cumple 3s≤2b. En efecto, el primer paso que introduce ese múltiplo reduce al menos un tercio, pues D no puede introducirlo. Por tanto 9j≤9l+2 y también j≤l. El [índice distinguido](IndiceTerminal.lean) da en ambos casos v(j)≤2l.

[AnteriorImpar.anterior y derecho](AnteriorImpar.lean) prueban que si una obligación elegida v carece de destino elegido menor, tampoco puede conectar con un lado xₗ de código 2l<v. Así, si el criterio antiguo encontraba algún lado de índice estrictamente menor, todos esos destinos eran lados y omitidos en la selección.

## Comparación por lado

En cada fila se consideran los dos lados de 2ʰ≤k<L=2ʰ⁺¹. Antes se contaban todos los lados sin conexión a índices menores. Ahora se cuenta el menor código elegido de cada componente que contiene alguno, sólo cuando ese mínimo se encuentra en la franja. El mínimo se calcula usando la red completa de 0≤l<L. Las dos poblaciones se cruzan por el mismo código.

| h | H | Antes | Comunes | Sólo antes | Sólo ahora | Ahora | De ellos x | De ellos aislados |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 | 12 | 477 | 340 | 137 | 28 | 368 | 6 | 289 |
| 12 | 17 | 282 | 208 | 74 | 17 | 225 | 5 | 175 |
| 16 | 16 | 5105 | 3693 | 1412 | 299 | 3992 | 88 | 3132 |
| 16 | 21 | 3397 | 2487 | 910 | 192 | 2679 | 55 | 2097 |
| 20 | 24 | 41749 | 30583 | 11166 | 2753 | 33336 | 725 | 25841 |
| 20 | 29 | 29286 | 21686 | 7600 | 1892 | 23578 | 509 | 18331 |
| 21 | 25 | 78007 | 57364 | 20643 | 5158 | 62522 | 1379 | 48543 |
| 21 | 30 | 54664 | 40367 | 14297 | 3646 | 44013 | 966 | 34124 |

Los [dos programas](CONTROL_SUMIDEROS.md#algoritmos) coinciden en los códigos elegidos pendientes, el menor vértice de cada componente y su tamaño. Estas cifras son de lados, incluso cuando antes faltaban ambos lados de un índice. Retirar un código de la lista de obligaciones no acredita por sí solo su llegada a 1.

Entre los pendientes nuevos a plazo propio en h=20 y 21, los yₖ con k≡3 módulo 8 aportan 17 116 y 32 417, respectivamente. El [primer regreso](BIYECCION_RETORNO.md#la-clase-derecha-tres-módulo-ocho) separa esta clase y restringe los [apoyos omitidos](APOYO_OMITIDO.md).
