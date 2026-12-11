# Vicuñas y Cigarras. Tres vecinos antes del primer descenso

Si una subida inicial es larga y tras ella hay exactamente una división antes de volver a subir, casi siempre los tres vecinos inmediatamente inferiores visitan al candidato antes de que éste baje de su altura inicial. La proporción en que también lo logra el cuarto tiende a cero. El visitante puede tardar cuantos pasos necesite en alcanzar el punto visitado.

| Candidato | Primer paso por debajo del inicio | Visitas de los tres primeros | Visita del cuarto |
|---|---:|---|---|
| 104 191 | 59 | Los tres llegan a 676 694 en el paso 29 del candidato | Su órbita entra en un ciclo sin visitar ningún punto del tramo |
| 14 381 055 | 29 | Los tres llegan a 147 594 764 en el paso 22 | Alcanza 20 755 514 en el paso 28 |

## Qué se cuenta

Usamos T(x)=x/2 para x par y T(x)=(3x+1)/2 para x impar. Sⱼ(x) cuenta las salidas impares en los primeros j pasos del atajo. Fijamos t≥3, m=2ᵗu−1, u positivo impar y 3ᵗu≡3 (mod 4). Hay dos sectores equiprobables, dados por 3^(t−2)u≡3 o 7 (mod 8), con signos δ=+1 o −1 respectivamente. D es el primer j≥1 con Tʲ(m)<m, o infinito si ese j nunca llega.

Un vecino m−d visita si Tⁱ(m−d)=Tʲ(m) para algún i≥0 y algún 0≤j<D. El radio R es el mayor r≤m−1 para el cual visitan todos los vecinos de distancias 1 a r. R=3 permite que un vecino más lejano también visite. Para cada t fijo, Pₜ,δ es la densidad natural al recorrer u en su progresión hasta una cota que tiende a infinito. Sólo después hacemos crecer t.

**Teorema.** En cada sector, y por tanto en la familia conjunta, Pₜ,δ(R=3)→1. Para t≥100 la densidad de visita del cuarto es a lo sumo 3 exp(−9t/800). Para t≥512 esta última cota es inferior al 1 %. El porcentaje explícito se refiere únicamente al cuarto. El teorema permite tachar candidatos por encuentro bajo minimalidad y deja abierta la posible existencia de un candidato excepcional.

## Por qué basta comparar al mismo paso

Una visita equilibrada tiene i=j y Sᵢ(m−d)=Sⱼ(m). Para un d fijo entre 1 y 4, las visitas que incumplen estas condiciones y llegan a un sitio anterior al descenso forman un conjunto de densidad cero en cada progresión fija.

1. Fijemos plazos i≤L, j≤J. En un prefijo de longitud k se tiene 2ᵏTᵏ(x)=3^S x+B, con 0≤B≤3ᵏ−2ᵏ. La cota se obtiene por inducción, maximizando el término independiente con todas las salidas impares. Si las pendientes son distintas, tras multiplicar la igualdad de visita por 2^max(i,j) el coeficiente entero de m tiene módulo al menos uno. Los otros términos dan m≤(d+2)3^max(i,j). Si las pendientes coinciden, la factorización única obliga a i=j y a igual número de impares.
2. A J fijo y m≤Y, todos los sitios hasta J y las semillas están en I=[1,U] con U=Oⱼ(Y+1), donde la constante puede tomarse uniforme para j≤J. El [lema de imagen pequeña](VISITAS_SIN_TOPE.md#cuántos-puntos-pueden-recibir-visitas-tardías) limita a (L+1)|Tᴸ(I)| los sitios de I alcanzables desde I a tiempo ≥L, y da |Tᴸ(I)|≤CU(0,981)ᴸ+(3/2)ᴸ+1 si 2ᴸ≤U. Un sitio tiene como máximo 2ʲ preimágenes a j pasos. Al dividir por el número de candidatos de la progresión y hacer crecer Y, el error por visitantes tardíos es O_{J,t}((L+1)(0,981)ᴸ). Tiende a cero con L.
3. También se puede suprimir J. A horizonte fijo, comparar Tʲ(m) con m equivale en densidad a comparar su pendiente con 1. Para j>0 no cabe igualdad de pendientes con la identidad. Tras t+3 pasos, cada semilla m−d, 0≤d≤4, tiene por separado futuras paridades uniformes. Al incrementar u en ocho se añade 2^(t+3) al inicio y, por el [traslado afín](VicunasCorte.lean), una potencia impar de tres a la imagen. Cada palabra de h paridades ocupa un único resto módulo 2ʰ. Por tanto Sⱼ(m)/j converge en probabilidad a 1/2 al crecer j con t fijo. Como (ln 3)/2<ln 2, la probabilidad de seguir sobre el inicio en el paso J tiende a cero. Esto acota también la de D>J.

Las carreras equilibradas y el descenso a plazo fijo se deciden, salvo un conjunto finito, por clases binarias. Pasar primero al límite en Y, después en L y por último en J demuestra la existencia de las densidades usadas aquí, incluso para las intersecciones de los cuatro sucesos. En adelante se permiten relojes equilibrados para calcular estas densidades. Las paridades de alumnos distintos pueden estar fuertemente correlacionadas.

## Los tres primeros tienen tiempo para reunirse

En t+2 los tres comparten valor y número de impares. En t+3 el alumno común y el candidato están en (X,9X+δ), con dos impares de ventaja del candidato. La probabilidad de que sigan sin encuentro equilibrado h pasos después es pδ(h), independiente de t. [Reducción a los dos sectores](ALUMNO_MENOS_TRES.md).

Para ver que pδ(h)→0 basta fijar la rampa t=3. Cada sector es una clase de m módulo 64. El fallo para el par adyacente (m−1,m) en esa clase está acotado por 64 veces el fallo del par adyacente sin condicionar en 6+h pasos. Este último tiende a cero por la absorción de Martas y la identidad entre palabras y clases de Tejonas. La ley sectorial transporta la conclusión a todos los t. [Martas](../gao20260920/Martas.md) y [Tejonas, puntos 3–4](../gao20260920/Tejonas.md).

En el paso t el candidato vale 3ᵗu−1≥(3/2)ᵗm. Durante la rampa ha permanecido sobre m y cada paso posterior conserva al menos la mitad del valor anterior. Por tanto, para t≥6 permanece a la altura inicial o por encima hasta t+3+h₀ inclusive, con h₀=⌊t log₂(3/2)⌋−3. El fallo de los tres antes de D está acotado por pδ(h₀), que tiende a cero.

## Por qué se retrasa el cuarto

Escribamos t=3b+r, 0≤r≤2. El cuarto vecino arranca en 2ᵗu−5. La identidad T³(8v−5)=9v−5 para v≥1 consume dos impares. Iterarla b veces consume exactamente 2b impares. Los r pasos restantes y los tres siguientes añaden a lo sumo r+3. El candidato lleva t+wδ impares en t+3, con w₊=1 y w₋=2. Su ventaja g es al menos b−2, y para t≥100 cumple g≥3t/10.

Tomemos H=4t pasos adicionales. Si el cuarto ha tenido un encuentro equilibrado hasta t+3+H inclusive, ambos contadores coinciden en esa última fecha, pues después del encuentro se suman los mismos incrementos. Si B₄ y B₀ son sus respectivos números de impares durante H, entonces B₄−B₀=g. O bien B₄≥2t+3t/20, o bien B₀≤2t−3t/20. Cada contador, considerado por separado, es binomial (4t,1/2). La cota unilateral de Hoeffding da exp(−9t/800) para cada una de estas colas.

Queda la posibilidad de que el candidato tarde más de t+3+H en descender. Sea a=ln(3/2), b₀=ln 2−(ln 3)/2 y cδ=wδ ln 3−3 ln 2. El logaritmo de la pendiente en t+3+h, con B₀(h) impares adicionales, es

    ta + cδ − b₀h + (B₀(h)−h/2) ln 3.

Si todavía no descendió en h=4t, la expresión es positiva en densidad. Como 4b₀−a=ln(32/27) y cδ≤ln(9/8), esto exige B₀(4t)−2t≥3t/20. Las comparaciones (32/27)²⁰>3³ y 8·32¹⁰⁰>9·27¹⁰⁰·3¹⁵ lo garantizan desde t=100. Es una tercera cola del mismo tamaño. La unión de las tres posibilidades da el límite anunciado para el cuarto, sin suponer independencia entre órbitas. Junto con la cota de fallo de los tres demuestra el teorema.

## Refinamiento condicional para una publicación

El descenso tiene además un reloj típico λt después del paso t+3, con λ=a/b₀≈2,81884. Para ε fijo entre 0 y λ, la probabilidad de que D−(t+3) quede fuera de [(λ−ε)t,(λ+ε)t] es Oε(t exp(−cε t)) para algún cε>0. En el extremo derecho la pendiente sólo puede seguir positiva por una desviación binomial de orden t. Antes del extremo izquierdo, para cruzar en cualquier h hay que compensar ta+cδ−b₀h≥b₀εt+O(1); la misma cota unilateral, sumada sobre O(t) fechas, controla ese extremo. El tramo anterior a t+3 está cubierto por la cota de la cima para t grande.

Si F es la fracción en que los tres faltan al primer descenso, queda entre pδ(⌈(λ+ε)t⌉) menos el error anterior y pδ(⌊(λ−ε)t⌋−1) más ese error. La diferencia entre 1−Pₜ,δ(R=3) y F queda entre cero y la cota exponencial del cuarto. **Sólo si se acepta la ley de cola del teorema 7.2 de Leen**, multiplicar por √t y luego hacer ε→0 da

    lim √t · [1−Pₜ,δ(R=3)] = 2 h_cap(2,δ) / √(πλ).

La función h_cap es la capacidad definida en aquel preprint. Para la mezcla se promedian las dos constantes. La demostración del límite sin reescalar y de la cota del cuarto utiliza la absorción del par adyacente y las estimaciones anteriores. [Ley externa y notación de capacidad](VECINDADES_Y_TRIANGULOS.md).

## Verificación y alcance

[Lean](VicunasRadioDescenso.lean) verifica el bloque de tres pasos y su iteración, el umbral para la ventaja, la disyunción entre los dos contadores y las desigualdades enteras que sostienen el tercer término. La reducción de los primeros tres dispone de su propia [formalización](VicunasAlumnoTres.lean). El paso a densidades naturales, las cotas probabilísticas y el ensamblaje del teorema tienen prueba escrita. El [cotejo entero](cotejar_radio_descenso.py) verifica los ejemplos hasta visita o ciclo, enumera ambos sectores a plazo fijo y contrasta las distribuciones marginales y dos representantes por clase. [Resultados y axiomas](evidencia_radio_descenso.txt).
