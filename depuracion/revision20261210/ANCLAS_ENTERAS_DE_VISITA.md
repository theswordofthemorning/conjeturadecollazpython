# Vicuñas. Cuándo un solo entero certifica densidad positiva

En el atajo T sobre enteros positivos, tome un penúltimo sitio par y≥2. Entre todas las llegadas físicas a y, de cualquier reloj h y peso impar r, elija la de máxima ganancia G=3ʳ/2ʰ y, en caso de empate, el menor origen. Incluya el paso cero. Sea w su palabra. En las raíces ternarias que coinciden con y en sus primeros s trits, **la proporción cuyo ganador ilimitado es exactamente w tiende a uno** al crecer s. El resultado vale en cada entero positivo y, incluido un entero que pertenezca a un ciclo. No presupone convergencia.

Por tanto, para un conjunto dado de palabras W y una clase de origen u mod 3ᴶ, la [densidad de descenso sin visita](LEY_DE_RAMPAS_SIN_VISITA.md) es positiva **si y sólo si** existe un entero par positivo y cuyo ganador físico tenga G<2, palabra en W y origen congruente con u. Basta un ancla para esa elección de W,J,u. Para demostrar positividad simultáneamente para todas las longitudes de rampa aún se requiere un argumento que proporcione tales anclas para longitudes sin cota.

## La frontera de un entero positivo

Toda llegada desde n verifica Gn≤y. Para G≥1 hay un número finito de orígenes posibles. En cada uno, una vuelta positiva a y tiene ganancia Q<1 porque su corrección aditiva es positiva. Así hay sólo un número finito de palabras con G≥1. Esto da la existencia del máximo en el entero y. Weaver 177 usa este hecho para levantar palabras desde un ancla con un presupuesto impar arbitrario pero finito. Aquí se controla el peso relativo de los levantamientos que sobrevivirán a **todos** los presupuestos. [Weaver, §§7–8 y prueba del teorema 4](https://rstation.ai/problems/collatz/papers/177/v1)

Tome s por encima del peso r de la ganadora. Los caminos con ≤s impares tienen la misma legalidad en toda la bola z≡y mod 3ˢ, y ganancia y aditivo independientes de z. Entre las ganancias empatadas manda el mayor aditivo. Una palabra nueva con más impares no puede empatar con G, por factorización única. Corte cualquier rival que supere G inmediatamente después del s-ésimo impar al leer en sentido inverso desde la raíz. Su prefijo en el ancla y acaba en un entero positivo impar n, con ganancia g≤G y reloj l. Al sustituir y por y+3ˢd se llega en ese mismo corte a n+2ˡd, uniforme en Haar si d es uniforme. Los distintos cortes pueden depender entre sí.

En una raíz Haar libre, la probabilidad de superar un nivel A≥1 por primera vez es ≤A⁻². Para una palabra de longitud h y peso k la masa de legalidad es 3⁻ᵏ. Multiplicada por el cuadrado de su ganancia da la probabilidad de esa palabra bajo letras impares de peso 3/4 y pares de peso 1/4. Las palabras de primer cruce son disjuntas como prefijos en esa ley de letras. Sumando sobre los cortes se obtiene

    π(cambia w | z≡y mod 3ˢ) ≤ Σ_cortes (g/G)².

Para cada n hay a lo sumo un corte con ese peso s. Una segunda llegada del mismo n al mismo y tendría una vuelta adicional con algún impar. La contribución de n es ≤(y/G)²/n². Para n fijo que llega una sola vez, la contribución desaparece al sobrepasar su peso. Si vuelve infinitas veces, las ganancias de los sucesivos retornos decrecen geométricamente por Q<1. La serie de las cotas sobre n es sumable. La convergencia dominada da el límite cero. En particular, que aparezcan competidores a precisiones arbitrariamente grandes es compatible con que su masa relativa tienda a cero.

## Del ancla a la familia física

Si G<2, la bola pequeña conserva w en probabilidad tendiente a uno. Para s≥r+J se conserva también el residuo del origen módulo 3ᴶ cuando gana w. La integral marcada pesa esos ganadores por G/2>0. A la inversa, si la densidad marcada es positiva, la ley por palabras garantiza una cantidad de orden X de candidatos verdaderos con esa marca. Cada uno es la mínima antepasada de su penúltimo y≤2X y esos y son distintos. Sólo O(X^(δ−ε)) pueden tener discrepancia entre mínima y menor maximizadora, por la [comparación de primer puesto](MINIMA_FISICA_Y_GANANCIA.md). En los demás, el entero y es un ancla como la buscada, pues a(y)>y/2 implica G≤y/a(y)<2.

En particular, si el propio m llega a su penúltimo y como menor maximizadora con G<2, tome candidatos m′≡m mod 2^(h+1) y m′≡m mod 3ʲ. El denominador de esa clase entre todos los enteros es 2^(−h−1)3⁻ʲ. El sitio es y′=y+G(m′−m). Su bola ternaria tiene r+j trits fijos. En la [fórmula marcada](LEY_DE_RAMPAS_SIN_VISITA.md), el factor G/2 por la masa 3^(−r−j) es exactamente la densidad de la clase. Así, al crecer j, la fracción de sus miembros que desciende en h+1 sin visita anterior tiende a uno. El orden de límites es primero densidad natural en cada clase, luego j→∞. Reemplazar la bola por la corona que difiere en el trit siguiente da el mismo límite por su proporción 2/3.

## Certificados concretos

| Origen m | Penúltimo y | Reloj h | Impares r | Menor maximizadora al mirar todas las llegadas |
|---:|---:|---:|---:|---:|
| 3 | 4 | 3 | 2 | 3 |
| 27 | 46 | 58 | 37 | 27 |
| 495 | 956 | 26 | 17 | 495 |
| 687 | 1306 | 7 | 5 | 687 |
| 28671 | 40360 | 74 | 47 | 28671 |

El cálculo inspeccionó todas las fuentes que podían ganar, hasta y, cortando al primer descenso de cada fuente o repetición. Las fuentes ganadoras nunca caen bajo sí mismas antes de llegar, pues el sufijo desde el sitio inferior tendría ganancia mayor. En las dos primeras cotas numéricas de cola, la órbita del ancla vuelve al ciclo 1,2 y el ancla de la tabla no pertenece al ciclo. Para n impar hasta N se comprobó cada primera llegada a y a cualquier reloj. Tomando s mayor que los pesos encontrados y que el de w, sólo queda la cota (y/G)²/N.

Para m=3, con N=4096 y s=88, la proporción de fallos es ≤1/324 entre los candidatos congruentes con 3 módulo 2⁴ y módulo 3⁸⁶. Para m=495, con N=1 048 576 y s=110, la cota es <0,236 en la clase con 27 bits y 93 trits fijos. Para todos los m de la tabla está demostrada la concentración al refinar su clase ternaria. El programa determina las anclas y las dos cotas con enteros y fracciones. La transferencia a reloj ilimitado tiene prueba escrita. [Programa](cotejar_anclas_de_visita.py) y [salida](evidencia_anclas_de_visita.txt).
