# Ratón, Leonas, Cigarras y Vicuñas · Multiplicador y término aditivo en la misma fecha

17 de diciembre de 2026 · C205, B196 y A195 · [Récords](RECORD_FUENTE.md) · [Evidencia](evidencia_cruce_aditivo.txt)

Para T(x)=x/2 en pares y (3x+1)/2 en impares, prolongado tras 1, escribir rᵢ para el número de entradas impares en las fechas 0≤j<i. Poner

    gᵢ = 3^rᵢ / 2ⁱ,    Vᵢ = Σ_{j<i, Tʲ(x) impar} 2ʲ / 3^(rⱼ+1).

Por iteración Tⁱ(x)=gᵢ(x+Vᵢ). La corrección Vᵢ es no decreciente y 0≤Vᵢ<2ⁱ. Todos los términos son racionales.

**En cualquier progresión de 2ʰ enteros no negativos de paso impar positivo, la fracción con gᵢ≥s y Vᵢ≥t en alguna misma fecha 0≤i≤h es a lo sumo 4/(s(1+t))**, para s>0 y t≥0. El origen se elige uniformemente. Esto incluye h=0 y t=0. No hay factor h.

## Dos leyes sobre los bits

La palabra de paridades de longitud h es uniforme, pues el paso impar recorre las clases módulo 2ʰ y la lectura de paridades es biyectiva en ellas. Introducir además la ley auxiliar de bits independientes con probabilidad 3/4 de impar. Cada prefijo de longitud i pesa bajo esa ley gᵢ veces lo que pesa bajo la uniforme.

En la ley auxiliar se cumple Pr(Vₕ≥t)≤4/(1+t). Para t≤3 basta la unidad y para h=0 es inmediato. Al separar por el primer bit, Vₕ vale 2V′ con probabilidad 1/4 y (1+2V′)/3 con probabilidad 3/4, con V′ de longitud h−1. Para t>3 la inducción da

    Pr(Vₕ≥t) ≤ 2/(t+2) + 6/(3t+1) ≤ 4/(t+1).

Al reducir al denominador común positivo el margen tiene numerador 2t−6. Tomar ahora los prefijos de primer cruce conjunto. Son disjuntos como sucesos y cada uno tiene peso auxiliar al menos s veces su peso uniforme. Todas sus continuaciones satisfacen Vₕ≥t por monotonía. La suma da la tesis.

## Versión entera

Para s=u/v y t=a/b con u,v,b positivos y a natural, [ColaAditiva](ColaAditiva.lean) cuenta el peso con numerador 3^r y denominador común 4ʰ. [CruceAditivo](CruceAditivo.lean) compara ese peso con el árbol uniforme de los cruces. La resta de b a 3a se trunca en cero en la rama impar. [UmbralAditivo](UmbralAditivo.lean) interpreta el test sin divisiones mediante

    u·2ⁱ ≤ v·3^rᵢ,     3^rᵢ·(bx+a) ≤ b·2ⁱ·Tⁱ(x).

[CantidadAditiva.cruce](CantidadAditiva.lean) prueba (a+b)u veces el conteo ≤4bv·2ʰ. La versión con umbrales reales se obtiene aproximando ambos desde abajo. El [control](control_cruce_aditivo.py) coteja nueve pares racionales hasta h=12 por enumeración de las palabras, recursiones y tres progresiones, y hasta h=19 por las recursiones. Las dos leyes sirven sólo para contar bloques completos.
