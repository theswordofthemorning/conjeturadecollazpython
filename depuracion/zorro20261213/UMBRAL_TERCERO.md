# Ratón, Leonas, Cigarras y Vicuñas · Cuatro pasos pares antes de s+3

16 de diciembre de 2026 · [Dos pasos tras la racha](SALIDA_RACHA.md) · [Las 92 progresiones](familias_tercero.csv) · [Primera fecha global](PRIMERA_TERCERO.md) · [Evidencia](evidencia_tercero.txt)

**Una entrada en el paso s+3 de y por otro predecesor exige j≥max(s+20,2s+7).** En particular el visitante lleva al menos 17 pasos más que y. El borde se alcanza en tres familias. Hasta j=24 hay una clasificación completa por 92 progresiones de parejas de índices.

## Qué se cuenta

Para enteros positivos, T(n) es n/2 si n es par y (3n+1)/2 si es impar. Se sigue iterando al pasar por 1. Para k>0 poner x=9k+2, y=81k+20, y+1=2ˢv con v impar y F=3ˢv. Escribir zᵢ=Tⁱ(y). Se considera todo visitante A=9l+2 con 0≤l≤k o A=81l+20 con 0≤l<k. Así se incluye A=x.

Se exige Tʲ(A)=zₛ₊₃ y, si j>0, T^(j−1)(A)≠zₛ₊₂. Esta condición [Nueva](CuatroPares.lean) permite una coincidencia anterior a otro desfase o con otro visitante. Al exigir además que s+3 sea la primera fecha de y alcanzada por cualquier visitante se obtiene [otra clasificación](PRIMERA_TERCERO.md).

## Los cuatro pares

Una entrada exige zₛ₊₃≡2 módulo 3. Si j=0 esto se sigue de A≡2 módulo 3. Con j positivo al menos uno de los dos predecesores tiene que ser impar. Por el [paso anterior](SALIDA_RACHA.md#dos-relojes), zₛ₊₂≡2 módulo 3. Por tanto tiene que ser impar para que zₛ₊₃ tenga el resto exigido. Quedan dos opciones.

| f=F módulo 8 | q | G=qF |
|---:|---:|---:|
| 5 | 1 | F |
| 7 | 3 | 3F |

En ambos casos G≡5 módulo 8, G≡0 módulo 3 y

    4zₛ₊₂+1=G,     8zₛ₊₃=3G+1.

Como 8A≡7 módulo 9 y 3G+1≡1 módulo 9, j=0 es imposible. La otra preimagen es par, igual a 2zₛ₊₃, con resto 1 módulo 3. Sólo tiene preimagen par y tampoco puede ser A. Remontamos a 4zₛ₊₃=(3G+1)/2, de resto 5 módulo 9. Su posible preimagen impar sería G, múltiplo de 3. Ninguna órbita desde A visita múltiplos de 3. Se remonta así a 3G+1, de resto 1 módulo 3, que fuerza un cuarto paso par.

Por tanto j=n+4 y Tⁿ(A)=6qF+2. La vuelta también vale. Este valor es 16zₛ₊₃ y el último predecesor es par, distinto de zₛ₊₂. Véanse [CuatroPares](CuatroPares.lean) y [la vuelta](FamiliasTercero.lean).

## Una cota que crece con la racha

El término constante 2 permite controlar la inversión de una racha de longitud arbitraria. Para U,M naturales se tiene

    Tˢ(U)=3ˢM+2  ⇒  U=LM+C,   C≥1,   3ˢC≤2L.

Para s=0 tomar L=1, C=2. En el paso inductivo aplicar la hipótesis a T(U) con parámetro 3M. Si T(U)=L·3M+C, al recuperar U se obtiene (6L,2C) en el caso par y (2L,(2C−1)/3) en el impar. En el segundo caso el nuevo término constante es entero positivo porque 2C−1 es positivo y divisible por 3. Las desigualdades se conservan. Se deduce 3ˢM<2U.

Sea ahora Tⁿ(A)=3ˢ·6qv+2. Si n<s, aplicar el lema con n en vez de s y parámetro 3^(s−n)·6qv daría 3ˢ·6qv<2A, imposible por A+1<81k<2ˢv. Escribir n=d+s y aplicar el lema a U=Tᵈ(A). Resulta

    3ˢ·3v < Tᵈ(A)+1,     2ᵈ(Tᵈ(A)+1) ≤ 3ᵈ(A+1) < 3ᵈ·2ˢv.

Por tanto (3/2)^(d−s)>3 y d≥s+3. De ahí j≥2s+7. [ConstanteDos](ConstanteDos.lean) formaliza el argumento con enteros.

## Desfase mínimo

Para buscar j≤s+20, la cota anterior reduce el problema a s≤13 y n≤s+16. Basta comprobar las dos opciones de q para cada una de esas catorce longitudes. La ecuación de raíz del [árbol inverso](CONSULTA_SALIDA.md#árbol-inverso) es

    6q·3ˢ·81k + 6q·3ˢ·21 + 2·2ˢ = 2ˢ·Tⁿ(A).

El [núcleo de Lean](UmbralTercero.lean) sólo deja tres hojas, en n=s+16. La comprobación de n≤20 para esas mismas longitudes elimina las demás ramas también cuando j≤24. En este último caso j≥2s+7 ya da s≤8.

Para el caso j=s+20 las familias son las siguientes. Tomar t natural, k=r+Mt, l=b+Pt, A=81l+20.

| s | f | j | r | M | b | P |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 5 | 20 | 153440 | 1417176 | 113531 | 1048576 |
| 0 | 7 | 20 | 1287250 | 1417176 | 952443 | 1048576 |
| 2 | 5 | 22 | 2527279 | 5668704 | 1869947 | 4194304 |

La necesidad del umbral usa el árbol anterior. Para el catálogo y la suficiencia se cambia a un parámetro que haga impar el coeficiente del visitante en la raíz. Ello permite aplicar la [prueba de paridad inversa](ConsultaSalida.lean).

## Las 92 filas

Para j≤24 se tiene n≤20. Los valores de s y f fijan la progresión de k y la meta de Tⁿ(A). El parámetro t de la tabla siguiente es propio de cada rama.

| s | f | k | Tⁿ(A) | Familias para j=20,21,22,23,24 |
|---:|---:|---|---|---|
| 0 | 5 | 8t | 3888t+128 | 1, 1, 12, 13, 14 |
| 0 | 7 | 8t+2 | 11664t+3296 | 1, 1, 11, 12, 13 |
| 2 | 5 | 32t+15 | 34992t+16688 | 0, 0, 1, 1, 11 |

En cada hoja se exige at+b=gA+c. Para k=ut+r los coeficientes satisfacen a≥9gu y b>c+g(9r+2). Luego A>9k+2. Así A=81l+20. Al dividir por el máximo común divisor de a y 81g, la ecuación da t=t₀+M₀w y l=l₀+Pw con w≥0. Se certifican coprimalidad, 0≤t₀<M₀, la igualdad de la base, l₀<ut₀+r y P≤uM₀. Esto asegura l<k en toda la progresión.

[FilaTercero](FilaTercero.lean) prueba la equivalencia de cada fila con su hoja. [TablaTercero](TablaTercero.lean) comprueba que la lista coincide exactamente con el árbol en cada rama. [FamiliasTercero.exacta](FamiliasTercero.lean) une los certificados con los cuatro pasos pares. El [CSV](familias_tercero.csv) expresa directamente k y l por sus bases e incrementos para w≥0.

[Primera fecha, inducción y reproducción](PRIMERA_TERCERO.md).
