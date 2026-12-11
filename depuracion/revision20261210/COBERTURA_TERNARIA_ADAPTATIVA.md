# Vicuñas. Una confluencia desde 3 mod 24 con pendiente a lo sumo 64

Para **cada entero positivo x coprimo con tres** existe un origen a≡3 mod 24 que llega a uno de los sitios x,T(x),…,T⁵(x) y verifica simultáneamente

    0 < a < 65x,       a ≤ 64x+35.

El visitante usa a lo sumo 37 pasos. En consecuencia, Collatz equivale a que cada m≡3 mod 24 desde 65 alcance un valor x≤m/65. La base consta de 3, 27 y 51. Los tres llegan a 1 por iteración directa. La demostración por el menor miembro de la progresión que no convergiera es la de la [cota 90](VISITA_DESDE_UNA_PROGRESION.md). También bastaría exigir 64x+35<m en algún sitio de cada miembro suficientemente grande, tras verificar la base finita que se fije. El tamaño necesario para una visita universal a relojes fijos está acotado inferiormente por el [coste en una clase de destinos](COSTE_DE_CONFLUENCIA.md).

## Certificado que cubre todos los restos

Se permite una palabra directa de dos impares y e divisiones, 1≤e≤18. Puede tener después hasta 18 bloques adicionales, cada uno con un impar y después de cero a quince divisiones. Al invertir uno de estos bloques en y se obtiene (2ᵈy−1)/3 para 1≤d≤16. Se conservan sólo los resultados enteros coprimos con tres. Exhaustar todas las palabras posibles de Collatz sería innecesario para la cota superior. Basta exhibir una legal en cada clase.

Con s bloques disponibles, el criterio usa a≡y mod 3^(s+3). Para una pendiente acumulada 2ᵖ3ᑫ desde x, primero prueba el enlace directo. Si éste no entra bajo 65, invierte cada bloque legal y consume un nivel. Se puede descartar una rama si 2ᵖ3ᑫ·(8/9)·(2/3)ˢ≥65. El menor coste directo es 8/9 y ningún bloque reduce por un factor inferior a 2/3. Si el sitio actual carece de palabra certificada, se exigen certificados en **ambas** paridades del paso siguiente del candidato. Tras un paso par, la pendiente se multiplica por 1/2 y, tras uno impar, por 3/2. En cinco pasos se detiene esta búsqueda. Las decisiones se toman comparando enteros.

Se empieza por las 18 unidades módulo 27. Cada resto sin certificado completo se levanta a sus tres hijos y se permite un bloque adicional. Los números de restos todavía abiertos al terminar los grados 0 a 18 son

    11, 15, 19, 14, 13, 8, 6, 6, 6, 6, 5, 2, 2, 2, 2, 2, 2, 1, 0.

Las 262 hojas cerradas forman una partición exacta de las unidades. Junto con los cinco bits de x dan 8384 clases. Para comprobar cada certificado se construyó el origen en los dos primeros representantes positivos y se recorrió directamente su trayectoria hasta el encuentro. La legalidad en toda la progresión se deduce de las congruencias. Para una palabra fija la fórmula del origen es afín en x, por lo que dos representantes bastan para calcular su pendiente exacta. Todas las hojas tienen pendiente ≤64 y en su primer representante cumplen a−64x≤35 y a<65x. Ambas desigualdades se conservan al avanzar por la progresión.

El valor 64x+35 tiene una explicación corta en la clase x≡7 mod 12. Allí x da dos pasos impares hasta (9x+5)/4. El origen a=64x+35 pertenece a 3 mod 24 y alcanza ese mismo sitio mediante dos impares y seis divisiones. En [dos progresiones racionales](OPTIMO_DE_LA_PROGRESION.md), este origen es el menor posible para cualesquiera dos relojes uniformes fijados con H≥2 y D≥8, tomando x suficientemente grande en la clase correspondiente.

El [verificador](cotejar_cobertura_ternaria_adaptativa.py) reconstruye las hojas, suma sus masas relativas hasta exactamente uno y coteja sus llegadas físicas. La [salida](evidencia_cobertura_ternaria_adaptativa.txt) registra también ambos relojes máximos y el peor borde aditivo.
