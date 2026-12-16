# Ratón y Leonas · Qué impide que se cierre la copa completa

15 de diciembre de 2026 · [Dos hijas](DOS_HIJAS.md) · [Una sola banda](MULTIPLICIDAD_BANDA.md) · [Evidencia](evidencia_hijas.txt)

**Para demostrar Collatz bastaría encontrar una constante finita K que acote por K·N^0,84 el número de pares separados hasta N en una sola progresión.** La constante puede ser arbitrariamente grande. La separación se refiere a toda la órbita. Se puede usar una prueba suficiente de reunión y contar todos los casos que deje abiertos. Conseguir una cota así sigue pendiente.

## El recuento y las dos direcciones

T(n)=n/2 en pares, (3n+1)/2 en impares. Se continúa después de 1. Escribir u∼v cuando Tⁱ(u)=Tʲ(v) para algunos i,j≥0, y g(a) para la identidad de 2a−1 bajo ∼. Sean

    A(N) = #{q≤N, q=12k+11, k≥0, g(q)≠g(2q)},
    G(N) = #{1≤b≤N, g(b)≠g(⌈b/2⌉)}.

Por [la reducción exacta](CONSULTAS_NUEVE.md), A(N) cuenta los x=9k+8 con 12k+11≤N para los que x y 9x+2 nunca se reúnen. Cambiar el corte a x≤N conserva los enunciados de orden de crecimiento. En particular A(N) **acumula desde el principio**, a diferencia de B(Y) que sólo mide una banda.

El resultado interno es independiente del valor 0,84. Fijar cualquier exponente 0<s<1. Son equivalentes

1. A(N)=O(Nˢ).
2. Existe una clase de reunión C que contiene todos los enteros positivos hasta N salvo O(Nˢ).

Valen también las dos implicaciones con o(Nˢ) en lugar de O(Nˢ). La clase C es única si existe. La equivalencia no presupone que contenga al 1. De 2 a 1, cada q contado tiene al menos uno de 2q−1 y 4q−1 fuera de C. Los candidatos de q distintos no se repiten, por paridad de los índices q y 2q. Basta contar excepciones hasta 4N.

## Por qué aparece una sola identidad

La [cuenta de las dos hijas](DOS_HIJAS.md) da G(N)≤27A(6144N). De momento basta suponer que la suma de A(2ᵏ)/2ᵏ para k≥0 es finita. Esto incluye la hipótesis 1 y equivale a la convergencia de la suma de 1/q sobre los fallos, agrupando por potencias de dos.

Para x real positivo mirar la sucesión de identidades

    Fⱼ(x) = g(⌈2ʲx⌉),     j=0,1,2,…

En (0,N], N entero, la longitud donde Fⱼ difiere de Fⱼ₋₁ es exactamente G(2ʲN)/2ʲ. La suma en j≥1 converge, pues se puede mayorar 6144N por una potencia fija de 2. La longitud del conjunto afectado por algún cambio después del nivel J está acotada por la cola de esa suma, que tiende a cero. Casi todo x tiene por tanto una identidad final F(x). Esto vale en todo el semieje tomando la unión numerable de intervalos. Se puede definir F arbitrariamente en el conjunto nulo restante.

La relación F(2x)=F(x) se obtiene desplazando un nivel. Para conseguir la segunda escala no hace falta una hipótesis de independencia. En el último tercio de cada celda

    ( (a−1)/2ʲ, a/2ʲ ],

los techos de 2ʲ·2x y 2ʲ·3x valen 2a y 3a, excluido el extremo izquierdo del tercio. Por la identidad g(2a)=g(3a), Fⱼ(2x)=Fⱼ(3x) en todos esos tercios.

En un intervalo acotado, la unión de los últimos tercios ocupa asintóticamente un tercio de cualquier conjunto medible fijo. Para un intervalo sólo pueden molestar las dos celdas de borde. Se suma para uniones finitas de intervalos y se aproxima en medida para un conjunto medible. Aplicar esto al conjunto fijo donde F(2x)≠F(3x). Su intersección con los últimos tercios tiene longitud tendente a cero, porque allí al menos una de las identidades a nivel j aún difiere de su límite. Luego dicho conjunto tiene longitud cero. Resulta F(3x)=F(x) casi en todas partes.

Para cada clase C, el indicador de F(2ᵗ)=C es periódico casi en todas partes con periodos 1 y log₂3. Sus combinaciones enteras son densas por irracionalidad y el principio del palomar. La integral del indicador en cualquier intervalo varía continuamente al trasladarlo, luego es idéntica para todos los intervalos de una misma longitud. Por aditividad y continuidad es proporcional a la longitud. El indicador es constante casi en todas partes, por ejemplo integrando desde 0 y derivando. Hay sólo una cantidad numerable de identidades, así que una de ellas ocupa casi todo el semieje. Volver a x preserva los conjuntos nulos en intervalos compactos.

## Cuántos orígenes pueden quedar fuera

Sea R(N) el número de índices a≤N con g(a) distinta de la identidad final C. En (0,N] cada punto de F₀ ajeno a C debe sufrir algún cambio, salvo un conjunto nulo. Así

    R(N) ≤ Σ_{j≥1} G(2ʲN)/2ʲ ≤ 27 Σ_{j≥1} A(6144·2ʲN)/2ʲ.

Para A(N)≤K·Nˢ, válido desde un umbral, se obtiene para N suficientemente grande

    R(N) ≤ 27 K·6144ˢ Nˢ / (2^(1−s)−1).

La misma conclusión en o se obtiene tomando K arbitrariamente pequeño. Los enteros n=2ᵗ(2a−1) pertenecen a la misma clase que 2a−1. El total V(N) ajeno a C está acotado por la suma de R(⌊N/2ᵗ⌋) para t≥0. Se pierde como máximo el factor geométrico 1/(1−2^(−s)) en la cota asintótica. Los términos con argumento positivo bajo el umbral aportan una constante. Esto demuestra la equivalencia.

También hay una versión finita. Si un índice está fuera de una clase fijada, cada hija queda fuera o cambia de identidad al bajar a su madre. Por tanto

    2R(N) ≤ R(2N)+G(2N),
    R(N) ≤ 2^(−d) R(2ᵈN)+Σ_{j=1}^d G(2ʲN)/2ʲ.

[Escalas.lean](Escalas.lean) verifica ambas desigualdades en enteros y la comparación del último tercio para puntos racionales. La identificación de C por paso al límite es una prueba escrita.

## La obstrucción en el exponente 0,84

Usamos aquí el resultado publicado de [Krasikov y Lagarias, teorema 6.1](https://www.impan.pl/shop/en/publication/transaction/download/product/81918#page=18). Para cada u positivo no divisible por 3, la cantidad πᵤ(N) de positivos hasta N cuya órbita visita u es al menos N^0,84 desde un umbral que puede depender de u. El mapa T es el mismo.

**Toda clase de reunión tiene más de K·N^0,84 miembros hasta N para cada K fijo, desde un umbral dependiente de la clase y de K.** Para verlo, tomar en la clase un impar y coprimo con 3. Siempre existe, quitando doses, avanzando un paso impar y quitando otra vez los doses.

Hay infinitos impares u coprimos con 3 cuyo siguiente impar es y. Basta tomar una de las [dos antepasadas](SemillasBanda.lean) y repetir u ↦ 64u+21, que aumenta en seis el exponente de 2 en 3u+1=2ᵏy. A lo sumo uno de ellos puede ser visitado por y. En efecto, de producirse una visita, y es periódico y ese u es el impar inmediatamente anterior a y en su ciclo, único incluso en el ciclo de 1.

Excluir esa única posibilidad. Los conjuntos de entrada a los u restantes son disjuntos. Si una trayectoria visitara dos de ellos, después del primero encontraría sólo pares hasta volver a y y desde y tendría que visitar el segundo, contradicción. [ConosEscalas.lean](ConosEscalas.lean) verifica la unicidad, la existencia de entradas arbitrariamente altas y la disjunción sin presuponer la forma del futuro de y.

Fijar ahora un número entero M>K de esos u. Aplicar el resultado externo a los M puntos y tomar el máximo de sus M umbrales. La suma de los recuentos es al menos M·N^0,84 y todos pertenecen a la misma identidad. El orden de los cuantificadores importa. No se ha hecho uniforme el umbral de Krasikov y Lagarias.

Si A(N)=O(N^0,84), la equivalencia interna da V(N)=O(N^0,84) fuera de una identidad C. Cualquier otra identidad contradice la cota anterior. Por tanto sólo hay una, la de 1. Recíprocamente, bajo Collatz A es idénticamente cero.

**La alternativa es exacta.** O todos llegan a 1 o bien

    limsup A(N)/N^0,84 = +∞.

No se concluye que el cociente tienda a infinito a lo largo de todos los N. En [bandas individuales](MULTIPLICIDAD_BANDA.md) el exponente demostrado es menor, con otra condición sobre las escalas.

## Qué queda abierto y qué se puede medir

Una prueba uniforme que, para cada corte N, produzca reuniones para todos los pares salvo a lo sumo K·N^0,84 permitiría cerrar la copa. Los tiempos de las reuniones pueden ser diferentes y crecer con N. Incluso una fracción de pendientes que tienda a cero como 1/ln N quedaría por encima de ese objetivo. La condición se refiere a parejas de la progresión. Los porcentajes de reducción a algún menor dentro de los 6800 padres no miden ese recuento.

Sin el resultado externo ya se tiene un criterio con exponente 2/7. Para cada identidad, el [emparejamiento de ramas](ArbolBanda.lean) da 2ᵈ índices a<4X cuando 128^(d+1)y²≤X². Tomando el mayor d admisible se obtienen al menos c(y)X^(2/7) índices para todo X grande. Por tanto A(N)=o(N^(2/7)) bastaría por la equivalencia interna. Aquí se exige o, pues c(y) depende de y.

El argumento de escalas, la transferencia del teorema externo y las conclusiones asintóticas son pruebas escritas. Para el control local compilar [DosHijas](DOS_HIJAS.md), SemillasBanda, Escalas y ConosEscalas y revisar los [axiomas](evidencia_hijas.txt). No se ha establecido la cota superior para A.

[Las ventanas](VENTANA_ESCALAS.md) acotan la reaparición de grupos con muchos fallos. [La familia estable](TRES_DESDE_ONCE.md) permite escoger la distancia en cada sitio de la rama.

La [inducción y tabla de visitantes](TABLAS_CONOS.md) permiten [subir el exponente a 0,91](UMBRAL_CONOS.md) incluso con pérdidas subpolinómicas en la cuenta acumulada.
