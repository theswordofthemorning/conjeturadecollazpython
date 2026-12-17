# Ratón, Leonas, Cigarras y Vicuñas · Circuitos arbitrariamente largos

17 de diciembre de 2026 · C171, B162 y A161 · [Ley de longitudes](LEY_LONGITUD.md) · [Incorporaciones](evidencia_incorporar_cadena.txt)

En la red P,D,R,V usar T(x)=x/2 para pares y (3x+1)/2 para impares positivos, prolongado tras 1. Las longitudes cuentan nodos. **Los circuitos son del emparejamiento entre fuentes y mínimos perdidos.** Un circuito de longitud arbitrariamente grande es compatible con que todas las órbitas de T lleguen a 1.

Poner β=H₂(log₃ 2), α=(1+β)/2, δ=1−α, E(X)=X^α/√ln X y λ₀=0,807609095740. Se prueba por escrito, para todo R suficientemente grande,

    hay más de R^0,951 circuitos activos distintos bajo R
    con al menos 0,01969 ln R nodos cada uno.

La prueba usa la [ley de los mínimos](MINIMOS_ESCALA.md), incluida la positividad de c que allí se apoya en [Weaver, §3, ecuación (4)](https://rstation.ai/problems/collatz/papers/207/v1). También da colas inferiores para ambas leyes límite.

## Marcas máximas por encima de un techo previo

Sean 2≤X≤M≤R y r≥1. Elegir r circuitos de precio máximo en (M,R]. La suma de las cantidades de nodos hasta X en ellos es, para r≤X,

    O(X√(r/M) (1+ln(M/r))^(1/4) + E(X)).

En efecto, repetir el [corte por nodo](CORTE_CIRCUITO.md) con N=2ʰ≤X y la cota de [llegadas](PESO_LLEGADA.md) con K=M/N. Las primeras marcas de los circuitos retirados tienen entrada mayor que M. Para N≥r queda ln K+log⁺(N/(2Kr))≤ln(M/r). Para N<r sumar O(N²/M) por octava usando la otra parte de la cota de llegadas. En total esto cuesta O(r²/M)≤O(X√(r/M)). Los casos sin marca temprana se siguen incluyendo en O(E(X)).

Un mínimo m>1 bajo M carece de circuito activo. Si está en uno al llegar a R, todas las flechas de su cadena bajo M están en el mismo circuito, ya que el sucesor es único. Se incorpora al precio máximo cₙ de ese circuito, y bajo cₙ−1 cada nodo de la cadena tiene primera marca n. [IncorporarCadena](IncorporarCadena.lean) certifica la aparición del primer precio y su transporte a cada nodo de la ruta activa.

## Muchas cadenas pasan a muchos circuitos

Tomar K=M/X→∞ con K≤X^δ, C₀=cκ>0. Entonces KB(X)=o(X) para B(X)=X^β/(ln X)^(3/2), y E(X)=o(X²/M). Por [mínimos](MINIMOS_ESCALA.md) y [separaciones de récords](VENTANA_FLECHA.md),

    (C₀+o(1)) X²/M

mínimos 1<m≤X bajo M tienen al menos λ₀ ln K flechas en su cadena. Para una constante entera L suficientemente grande y R≥LM, la [cota sin circuito activo](LIMITE_CADENAS.md) deja a lo sumo C₀X²/(2M) de todos los terminales hasta X fuera de circuito bajo R. Basta elegir L una vez para absorber la constante de X²/R y usar E(X)=o(X²/M).

Por tanto Ω(X²/M) mínimos diferentes quedan en circuitos de longitud mayor que λ₀ ln K. Sean r los circuitos distintos que los reciben. Necesariamente r≤X. La estimación anterior cuenta esos mínimos aunque varios entren en el mismo circuito. Al absorber E(X) y dividir por X se obtiene, con z=r/M,

    √z (1+ln(1/z))^(1/4) ≫ 1/K,
    r ≫ M / (K² √ln K).

Para invertir, el miembro izquierdo es creciente en 0<z≤1. Su valor en z=d/(K²√ln K), multiplicado por K, tiende a 2^(1/4)√d para d>0 fijo. Elegir d suficientemente pequeño.

Ahora, para R arbitrario grande, poner X=⌊(R/L)^(1/(1+δ))⌋ y M=⌊X^(1+δ)⌋. Quedan

    r ≫ R^((1−δ)/(1+δ)) / √ln R,
    λ₀ ln K = (λ₀ δ/(1+δ) + o(1)) ln R.

Las [cotas de entropía](DENSIDAD_CIRCUITOS.md) 0,94990<β<0,95 dan (1−δ)/(1+δ)>19499/20501>0,951 y λ₀ δ/(1+δ)>λ₀/41>0,01969. Se obtiene el resultado anunciado. No se ha calculado el umbral efectivo de R.

## Colas de las dos distribuciones

Usar aⱼ y bⱼ de la [ley de longitudes](LEY_LONGITUD.md), normalizadas por techo. Para j entero que tiende a infinito,

    Σ_{l>j} aₗ ≥ (C₀−o(1)) exp(−2j/λ₀),
    Σ_{l>j} bₗ ≫ exp(−2j/λ₀) / √j.

Tomar X=⌈exp(j²)⌉, M=⌈X exp(j/λ₀)⌉ y R=LM. Entonces λ₀ ln K≥j y en ambos conteos hay más de j nodos. Dividir las cadenas por M y los circuitos por R. El error de la ley de longitudes es O(M^(−γ)) u O(R^(−γ)), despreciable frente a las cotas por γ>0. El exponente 2/λ₀ es menor que 2,47645. En particular ambas leyes tienen soporte no acotado y sus momentos exponenciales de parámetro ≥2/λ₀ son infinitos, por suma de colas.

En sentido superior, para cualquiera de las dos columnas la cola desde j es O(√ln j / j²) para j≥2. En efecto, elegir los objetos de tamaño ≥j y dividir [su cota de masa](CORTE_CIRCUITO.md) por el techo. Al pasar al límite, si z>0 es la frecuencia por techo de esos objetos se tiene jz≤C√z (1+ln(1/z))^(1/4). Para z≤j^(−2) ya basta, y para z mayor usar ln(1/z)<2 ln j. Así las dos distribuciones límite tienen momentos finitos de todo orden menor que dos. La convergencia de momentos finitos de orden superior a uno requiere además controlar la cola de las muestras antes del límite.

## Medición

El [control](control_incorporar_cadena.py) compara las cadenas bajo M con los circuitos bajo 4M y verifica la primera marca del mínimo al retirar cada máximo. Para X=262144, M=1048576 y R=4194304, entre 1865 mínimos se incorporan 1419 en 1401 circuitos diferentes. Se observan hasta tres mínimos elegidos que entran juntos. El control también revisa los márgenes racionales para los exponentes. Las potencias asintóticas son conclusiones de la prueba escrita.

La [cota directa de c](MOMENTO_TERNARIO.md) proporciona también la positividad requerida por esta prueba.
