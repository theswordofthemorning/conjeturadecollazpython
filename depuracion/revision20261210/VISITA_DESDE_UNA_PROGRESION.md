# Vicuñas. Una visita desde 3 mod 24 con origen menor que 90x

Para cada x>0 coprimo con tres, alguno de los sitios x,T(x),…,T⁵(x) recibe una visita desde un m≡3 mod 24 con **0<m<90x**. Se admite que m sea mayor que x. En consecuencia, Collatz equivale a que cada m≡3 mod 24 desde 90 alcance algún x≤m/90. Las únicas bases de la inducción bajo 90 son 3, 27, 51 y 75 y llegan a 1 por recorrido directo. Se mejora la [cota anterior para dos impares](ENLACE_A_CINCO_PASOS.md) admitiendo hasta cinco impares adicionales en la trayectoria visitante.

## Elección de la visita

Una búsqueda que [refina sólo las clases sin certificado](COBERTURA_TERNARIA_ADAPTATIVA.md) baja después el factor suficiente de 90 a 65, conservando los cinco pasos del candidato.

La llegada directa al sitio y usa dos impares y e≥1 divisiones, con 2ᵉy≡8 mod 27 y e≤18. Su origen es (2^(e+2)y−5)/9 y tiene pendiente 2^(e+2)/9. Si z=(2ᵈy−1)/3 es entero coprimo con tres, z llega a y mediante un impar y d−1 divisiones. Es impar positivo. Una fuente para z también visita y y la pendiente se multiplica por 2ᵈ/3. En cada paso inverso permitimos 1≤d≤16. Como todas las correcciones inversas son negativas, si la palabra elegida tiene pendiente p, su origen es estrictamente menor que py.

Con s de esos bloques extra, el mejor p depende sólo del resto de y módulo 3^(s+3). El mínimo se toma entre el coste previo y las posibles extensiones a z con un bloque. Quedan así tabulados los 4374 restos coprimos módulo 6561 a s=5. Se reconstruyó una palabra para cada resto y se verificó en dos representantes que su origen tiene resto 3 módulo 24 y llega al sitio indicado. La fórmula de la inversa verifica legalidad y congruencia en la progresión entera.

Si se permite avanzar j≤5 pasos desde x, para una palabra de r impares la pendiente relativa es p·3ʳ/2ʲ. Sobre los restos ternarios se toma el mínimo entre visitar ahora y continuar un paso con la peor de las dos paridades, como en el [cálculo a cinco pasos](ENLACE_A_CINCO_PASOS.md). Un recuento independiente recorre cada combinación de resto ternario y palabra binaria, 139968 clases en total. En cada resto coinciden exactamente ambas cotas. La peor pendiente relativa es 65536/729.

## Representantes positivos y descenso

Con r impares hasta el sitio j se tiene Tʲ(x)≤(3ʳ/2ʲ)(x+(2ʲ−1)/3). En efecto, al normalizar por la pendiente, un impar en posición i aporta 2ⁱ dividido por una potencia de tres de exponente al menos uno. Para x≥10000 el origen elegido es menor que (65536/729)(1+31/30000)x<90x. Para 1≤x<10000 coprimo con tres se cotejó directamente el menor de los seis valores p(Tʲ(x))·Tʲ(x)/x y su máximo es 65536/729.

Si algún miembro de la progresión nunca llega a 1, tómese el menor. En él, una caída hasta x≤m/90 ocurriría después de su salida impar inicial. Todos los sitios desde esa salida son coprimos con tres. La visita proporciona otro miembro estrictamente menor que 90x≤m cuya órbita se reúne con la suya. Esto contradice la minimalidad. La convergencia de toda la progresión basta porque cada entero alcanza una unidad y cada unidad se reúne con un miembro de la progresión. El recíproco toma x=1. El factor 90 es una cota demostrada en este repertorio y la caída de todos los miembros grandes queda abierta. [Cotejo](cotejar_visita_desde_una_progresion.py) y [salida exacta](evidencia_visita_desde_una_progresion.txt).

## Un límite para cualquier repertorio con relojes acotados

Para cualesquiera H,D fijos existen unidades positivas x arbitrariamente grandes tales que **ningún** origen a≡3 mod 24 con a≤2x alcanza los sitios 0,…,H de x en un reloj ≤D. Aquí se admiten todas las palabras de paridad del visitante. Se puede tomar todo x suficientemente grande con x≡−1 mod 2^(H+3) y 2x≡1 mod 3^(D+1).

En efecto, los primeros H pasos de x son impares. Para el cálculo de ternariedad sustituya x por el racional x₀=1/2 siguiendo esa misma palabra. El sitio j vale entonces yⱼ=(3/2)^(j+1)−1. Si una palabra inversa de longitud h≤D es legal desde el sitio físico y termina en a≡0 mod 3, también es ternariamente legal desde yⱼ y termina en a₀≡0 mod 3. Cada paso inverso pierde a lo sumo un trit de la congruencia y todos los números de esta segunda cuenta son racionales con denominador potencia de dos. Sea s el número de impares del visitante. La pendiente relativa de a como función de x es R=(3/2)ʲ·2ʰ/3ˢ.

Si h≤j y hay alguna salida par en el visitante, R=(3/2)^(j−h)·3^(h−s)≥3. Si todas son impares, a₀=yⱼ₋ₕ≡−1 mod 3, imposible. Si h≥j+1, tras j+1 inversiones desde yⱼ se llega a un entero no negativo. Esto se ve porque cada inversión multiplica el numerador por dos al propagar la parte diádica, y porque la rama (2y−1)/3 es la menor de las dos y conduce a cero tras j+1 inversiones consecutivas. Los restantes pasos legales desde un entero positivo dan enteros positivos. El único modo de acabar en cero es efectuar primero aquellas j+1 inversiones impares y después sólo duplicaciones desde cero. Con alguna duplicación posterior el origen físico sería par. Sin duplicaciones sería −1 mod 8, pues el sitio físico j es −1 mod 8 y la inversión impar conserva ese resto. Ambos contradicen a≡3 mod 24.

Así a₀ es un entero positivo divisible por tres y vale al menos 3. Las correcciones aditivas inversas dan a₀≤(2ʰ/3ˢ)yⱼ<(3/2)R, luego R>2. Para H,D fijos sólo hay finitas palabras posibles, todas con pendiente estrictamente mayor que dos cuando son compatibles. Al tomar representantes positivos suficientemente grandes, sus aditivos fijos quedan absorbidos y todos los orígenes compatibles superan 2x. El obstáculo afecta a los relojes acotados. Deja abierta la posibilidad de visitas menores con tiempos que crezcan con x.

## El coste exacto de esa confluencia a relojes fijos

En la misma clase de x, para cada H≥0 y D≥6 fijos y todo representante suficientemente grande, el **menor origen** que llega dentro de los dos plazos vale exactamente **(64x−5)/9**. Por tanto ningún factor estrictamente inferior a 64/9 sirve para todos los x con plazos fijos, aunque se permitan todas las palabras del visitante.

Si h≤j, una palabra con un único paso par tendría que empezar por OOE, pues el origen está en 3 mod 8. Al deshacer los impares finales en yⱼ se sigue en un resto −1 mod 3. La inversión par lo cambia a 1, desde donde la inversión impar anterior es ilegal. Las palabras de largo menor que tres empezarían sólo con impares. Así, en este caso hay al menos dos pares y R≥9.

Para h≥j+1, ponga t=h−j−1 y llame b al valor entero del corte de profundidad j+1. Desde a₀ hasta b los primeros t pasos son pasos físicos sobre enteros positivos, pues son inversas legales desde un entero. Escriba sₜ para sus impares y v para los pares de las últimas j+1 salidas. Se tiene

    R = 2^(t+1) · 3^(v−sₜ−1).

Desde **b−3ᵛ** esa última palabra es una trayectoria física de enteros negativos que llega a −1. Para verlo invierta la misma palabra desde −1 en lugar de yⱼ. Después de k inversiones la diferencia entre las dos raíces invertidas es (3/2)^(j+1−k)·3^(pares invertidos). Para k≤j+1 es diádica y al llegar al corte vale 3ᵛ. La inversión de −1 sólo podría introducir potencias de tres en el denominador. Como las dos cantidades comparadas son diádicas, el camino firmado permanece entero y por tanto es legal. Sus sitios son negativos. En particular b<3ᵛ. Las paridades de b y b−3ᵛ son opuestas al comienzo del tramo final.

Si R≤64/9, la cota a₀<(3/2)R deja únicamente 3, 6 y 9. La condición de origen impone OOE, contando también la continuación toda impar tras el encuentro si llega antes de tres pasos.

- Para a₀=9 sólo son posibles t=0,1, pues 9 empieza con OE. Los cortes respectivos son 9 y 14, ambos fuerzan v≥3 y R≥12.
- Para a₀=6 sólo cabe t=0. La cota exige v=2 y entonces b−3ᵛ=−3. El trayecto hasta −1 empieza por OEE, incompatible con el origen requerido.
- Para a₀=3 hay que tener t≥3. Si t<3, el primer paso desde b−3ᵛ tendría la paridad opuesta a la que exige el prefijo OOE de 3. En t=3 se tiene b=4, sₜ=2 y sólo v=2 podría servir. Pero −5 está en el ciclo −5,−7,−10. Para t=4+2k se tiene b=2 y sₜ=2+k. Con v=1, el sitio firmado ya es −1 y nunca gasta el único par exigido. Con v≥2 sale R≥(32/3)(4/3)ᵏ. Para t=5+2k se tiene b=1, sₜ=2+k y v≥1, luego R≥(64/9)(4/3)ᵏ.

Sólo queda la igualdad en t=5, v=1. La parte entera recorre 3,5,8,4,2,1. La firmada va de −2 a −1 y puede continuar por su punto fijo impar. Así, antes de cualquier continuación común, la palabra de llegada es OOEEEE y su fórmula inversa es (64x−5)/9. Esta fuente existe para todo x de la clase si D≥6. Las demás pendientes son mayores y, como hay un número finito de palabras para H,D fijos, terminan dando fuentes mayores. El resultado localiza el obstáculo a un descenso pequeño con plazos fijos incluso después de ampliar el repertorio de visitas.
