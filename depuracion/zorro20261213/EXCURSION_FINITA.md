# Ratón, Leonas, Cigarras y Vicuñas · Excursiones superlineales con caída garantizada

17 de diciembre de 2026 · C116, B107 y A106 · [Techo de valores](TECHO_TERMINAL.md) · [Evidencia](evidencia_excursion_finita.txt)

## Resultado

**Para todo entero X≥192·2^258048 existen más de X^(16/25) enteros distintos m, con 1<m≤X, que cumplen simultáneamente las tres propiedades siguientes.**

1. Alguna fecha j satisface Tʲ(m)<m.
2. Para cada fecha j de ese tipo hay una fecha i<j con Tⁱ(m)>X^(28/25).
3. Todo camino desde m a un positivo menor, aun permitiendo en ambos sentidos las bajadas P, D, R y V, debe pasar por un entero mayor que X^(28/25).

Se usa T sobre positivos, x/2 para el par y (3x+1)/2 para el impar, prolongado tras 1. En la tercera propiedad se permite cualquier longitud. La segunda vale en particular antes de la **primera** caída. Ninguna propiedad asegura que se alcance 1. El umbral es suficiente y los exponentes no se presentan como óptimos.

[TodoTecho.todo](TodoTecho.lean) certifica el enunciado completo en enteros, con desigualdades estrictas tras elevar a 25. Muchos b P significa que existe una función inyectiva en los índices 0,…,b−1 con imágenes que cumplen P. No se usa una ley aleatoria.

## Elegir la visita común

Para r impar ≥3 y L≥0, variar u entre 0 y 2^L−1. Tomar

    v = 12(2^L+u)+1,     s = 2^r v−1,
    N = 24·2^(r+L),      M = 8·3^r·2^L.

Todos los s son terminales distintos, s<N≤M. En efecto s≡7 módulo 12 y F(s)=3^r v≡3 módulo 4. La activación de su fuente n=(F(s)−27)/36 tiene cₙ+1=2·3^(r−1)v, por lo cual cₙ>M. La [inyección de componentes](MinimosTecho.lean) da mínimos distintos m≤s. Para ellos rige la exclusión de todo descenso bajo M.

Por la [visita común](VisitaTerminal.lean), la órbita de cada m alcanza el entero

    z = 27n+20 = (3^(r+1)v−1)/4
      = 9·3^r·(2^L+u) + (3^(r+1)−1)/4 < 18·3^r·2^L.

[OrigenExcursion](OrigenExcursion.lean) prueba las fórmulas. El paso de esta progresión en u es impar.

## Garantizar que se baje

Fijar w entre 0 y L. Al menos C(L,w) parámetros u realizan exactamente w entradas impares de T en las L fechas 0,…,L−1 desde z. Para verlo, en una progresión de paso impar q, separar u par e impar. Tras un paso, la mitad que entra en par deja una progresión de paso q y la otra una de paso 3q. Ambas vuelven a tener paso impar. La recurrencia de Pascal da la cuenta. [PalabrasExcursion](PalabrasExcursion.lean) construye la inyección.

Para cada uno de esos parámetros, por inducción en L,

    2^L T^L(z) < 3^w (z+2^L),
    T^L(z) < B = 19·3^(r+w).

Hay a lo sumo B mínimos menores que B. Descartarlos garantiza que la fecha de visita a z más L da un valor estrictamente menor que m. Si C(L,w)≥2B quedan al menos B mínimos con caída. [RetornoExcursion](RetornoExcursion.lean) y [ExcursionFinita](ExcursionFinita.lean) verifican la estimación, el descarte y la conclusión.

## Por qué un cuarto de impares

Para L=4w, los pesos C(L,i)·3^(L−i) suman 4^L. Su máximo está en i=w, pues la razón del siguiente al actual es (L−i)/(3(i+1)). Se obtiene

    C(L,w) ≥ 4^L / ((L+1)3^(L−w)).

[BinomioExcursion](BinomioExcursion.lean) y [MasaExcursion](MasaExcursion.lean) prueban las identidades desde la recurrencia, sin factoriales ni aproximaciones.

Tomar L=100k, w=25k y r=26k+3. Así

    Nₖ = 192·(2^126)^k,
    Mₖ = 216·(3^26·2^100)^k,
    Bₖ = 513·(3^51)^k.

Desde k=100 se cumple 4^(100k)≥1026(100k+1)3^(126k). Se verifica en k=100 y se conserva porque 4^100/3^126≥6/5, mientras que el factor lineal crece a lo sumo en esa razón. Se tiene C(L,w)≥2Bₖ. Además Nₖ^28<Mₖ^25 y Nₖ^16<Bₖ^25. Esto ya da la afirmación en X=Nₖ desde k=100. [EscalasExcursion](EscalasExcursion.lean) verifica los tres márgenes.

Para cubrir todo X≥N₂₀₄₈, elegir k con Nₖ≤X<Nₖ₊₁. Se conservan Nₖ₊₁^28<Mₖ^25 y Nₖ₊₁^16<Bₖ^25. En efecto, las razones Mₖ^25/Nₖ^28 y Bₖ^25/Nₖ^16 aumentan en cada paso por factores de al menos 4 y 16, respectivamente. En k=2048 ya se absorbe el salto de una escala. [TodoTecho](TodoTecho.lean) prueba esta interpolación y la monotonía al ampliar el techo.

## Comprobación independiente

    python3 -B control_excursion_finita.py --escalas 100 120 2048 2049 --muestras 3,12 5,8 7,8

El [control](control_excursion_finita.py) usa el binomio entero de Python y comprueba los márgenes para cuatro índices. En tres ejemplos pequeños reconstruye todas las componentes de las bajadas, recorre las 2^L paridades desde la visita común y mide la primera caída ordinaria de cada mínimo.

| r | L | M | Mínimos con caída | Peso L/4 | De ellos, T^L(z)<m |
|---:|---:|---:|---:|---:|---:|
| 3 | 12 | 884736 | 4096 | 220 | 220 |
| 5 | 8 | 497664 | 256 | 28 | 28 |
| 7 | 8 | 4478976 | 256 | 28 | 27 |

En la última fila, el mínimo 293487 comparte componente con s=626815. Visita z=8032304 en la fecha 19 y llega a 282386 en la fecha 27. Antes de esa primera caída alcanza 10709738. La [salida](evidencia_excursion_finita.txt) conserva los parámetros y las cuentas. Los ejemplos están fuera de las escalas de la prueba asintótica.

La [cota adicional de tiempo](TIEMPO_TECHO.md) garantiza una caída antes de X^(12/25) pasos con los mismos exponentes de cantidad y altura.
