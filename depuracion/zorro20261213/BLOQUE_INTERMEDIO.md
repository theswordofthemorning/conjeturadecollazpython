# Ratón, Leonas, Cigarras y Vicuñas · Una flecha forzada entre dos récords

17 de diciembre de 2026 · C210, B201 y A200 · [Ritmo de récords](RITMO_RECORD.md) · [Evidencia](evidencia_bloque_intermedio.txt)

En T(x)=x/2 para pares y (3x+1)/2 para impares positivos, también tras 1, una visita en fecha j≥2 a zₙ=27n+20 corresponde al precio cₙ=24n+17. En el emparejamiento, sₙ apunta al mínimo que desaparece al activar cₙ si hay tal mínimo. Considerar la cadena activa desde un mínimo m>1 bajo M con alguna visita exterior de precio >M. Tomar los récords estrictos con suelo m.

## Un obstáculo para dos flechas consecutivas

Sean cₙ<cₖ≤M dos récords sucesivos. Por la [correspondencia de los récords](RECORD_GANANCIA.md), las dos flechas de fuentes sₙ y sₖ están en la cadena y en ese orden. Para que sean consecutivas se necesita que sₖ pierda su condición de mínimo al activar cₙ.

Si sₖ=18l+13 con l<n esto es imposible. Bajo cₙ−1, la rama D desde cₗ llega a sₖ y la rama R llega a 16l+11<sₖ. Por tanto sₖ ya se conecta a un menor. **Hay al menos una flecha entre las dos flechas récord.** Cada intermedia tiene precio inferior a cₙ, pues no hay otro récord entre ellas ni se repite ningún precio. [IntercalarPrecio](IntercalarPrecio.lean) formaliza el obstáculo.

## Un bloque de nueve pasos

Para todo entero a≥0 poner

    n=512a+6,    l=432a+5,    k=729a+9.

Desde zₙ la palabra de nueve entradas es 011011101. Las únicas visitas a 20 módulo 27 en las nueve fechas siguientes ocurren a cinco pasos en zₗ y a nueve en zₖ. En particular, si n es récord y k está activo, k es el siguiente récord. [BloqueIntermedio](BloqueIntermedio.lean) comprueba todas las fechas y la transferencia a cualquier origen.

Se cumple sₖ=7776a+103=18l+13, pues sₖ+1=2³(972a+13) con 972a+13 impar y coprimo con tres, y al cambiar 2³ por 3³ se obtiene 36k+27. Como l<n se aplica el obstáculo. El [control](control_bloque_intermedio.py) comprueba el bloque para 0≤a≤20000. A índice 150000 encuentra 15 casos con ambas flechas récord en cadenas abiertas. En todos están separadas.

## Contar las separaciones sin solapamiento

Usar la muestra y el régimen de [Ritmo de récords](RITMO_RECORD.md). Escribir Lₘ(S) para el número de flechas de la cadena bajo M que tienen precio ≤S. Si una colección finita de palabras de futuro, sin que una sea prefijo de otra, fuerza una separación hasta el siguiente récord en cada caso, poner

    P = Σ 3^w/4^d,

donde d es la longitud de cada palabra y w su cantidad de unos. Las palabras se leen desde la entrada zₙ inclusive. Suponer que cada una garantiza el siguiente récord antes de terminar o al terminar, para todo zₙ compatible.

El indicador estacionario de récord Iⱼ sólo usa bits anteriores a j. Es independiente del bloque de futuro en la ley auxiliar. Multiplicar por el indicador del bloque en la prueba del ritmo da frecuencia A∞P por fecha. En efecto se puede multiplicar por él tanto el indicador de pasado infinito como el de la ventana de anchura fija. Ambos productos siguen siendo funciones del desplazamiento de bits independientes. Se conservan las comparaciones con los récords físicos y el argumento por ventanas.

Al transferir al mínimo uniforme contar sólo comienzos cuyo bloque termina antes de la parada en K/4. Para w₀=ln(S/X) y η>0 fijo, basta tomar j≤(1−η)w₀/μ. Con probabilidad tendiente a uno, el bloque de longitud acotada termina antes de la parada y su segundo récord está bajo S por la misma ley fuerte uniforme que en la prueba del ritmo. Se cuentan por lo menos ((1−η)λP+oₚ(1))w₀ separaciones. Los intervalos entre récords sucesivos no comparten flechas interiores. Haciendo η arbitrariamente pequeño, para cada ε>0 se obtiene con probabilidad tendiente a uno

    Lₘ(S) ≥ (λ(1+P)−ε) ln(S/X)

simultáneamente en b≤ln(S/X)≤ln K para cualquier b→∞ con b≤ln K. Este es un límite inferior en probabilidad. Para el bloque de nueve pasos P=3⁶/4⁹ y λ(1+P)>0,728349616914. La [suma de familias con testigos](TESTIGO_INTERMEDIO.md) mejora ese coeficiente. La [ley de mínimos](MINIMOS_ESCALA.md) usada en la transferencia depende de la cota positiva externa allí identificada.
