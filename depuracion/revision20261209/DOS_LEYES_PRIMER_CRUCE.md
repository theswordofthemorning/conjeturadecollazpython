# Vicuñas. Una misma palabra de primer cruce vista desde la semilla y desde su imagen

Sea K≥1. En los [primeros cruces de pendiente P>K](ANTEPASADOS_POR_FACTOR.md), U(K) es la probabilidad de que una sucesión binaria uniforme llegue a superar K en su producto directo. M(K) suma con multiplicidad las medidas ternarias de los testigos inversos de primer cruce. La probabilidad binaria también es el límite creciente de las densidades de las clases de semillas a plazos fijos. La medida de la **unión** ternaria puede ser menor que M(K).

Para todo K se tiene U(K)²≤M(K)≤(25/24)U(K)². Además existen constantes con

    K U(K) → c₁,   0,831837 ≤ c₁ ≤ 0,831838,
    K² M(K) → c₂,  0,701401 ≤ c₂ ≤ 0,701402.

La segunda fórmula cuenta todas las explicaciones compatibles por imagen. En particular da para la unión una cota superior asintótica de (c₂+o(1))/K².

**Prueba de la comparación.** Con la ley auxiliar de impares de probabilidad 3/4, el producto P en el primer cruce cumple K<P≤3K/2. Estas palabras representan todos los caminos auxiliares salvo un conjunto de probabilidad cero. La palabra de j bits y s impares tiene peso P²/3ˢ. Al dividirlo una vez por P se recupera 2⁻ʲ, la masa de una semilla binaria, y al dividirlo dos veces se recupera 3⁻ˢ. Por tanto U=E(1/P), M=E(1/P²). Revertir el orden de la lectura para interpretar la familia inversa no cambia las sumas sobre palabras abstractas de primer cruce. Para Z=K/P se tiene 2/3≤Z≤1, así que E Z²≤(5/3)E Z−2/3. Maximizar el cociente por (E Z)² da 25/24. El otro lado es la desigualdad de la varianza.

**Límite al crecer el factor.** En la caminata de log P bajo la ley auxiliar, sea L la altura del primer cruce estricto de cero. Los incrementos entre récords sucesivos son copias independientes de L. Su media es positiva y finita, con 0<L≤ln(3/2). Las alturas ln(3/2) y ln(9/8) ocurren con probabilidad positiva por las palabras 1 y 011. Su razón es irracional por factorización en 2 y 3, así que la distribución de los incrementos de récord no es aritmética. El exceso al superar ln K es la vida residual del proceso de renovación con esos incrementos. Su ley límite tiene densidad Pr(L>x)/E L. [Teorema de la vida residual para intervalos no aritméticos](https://randomservices.org/random/renewal/LimitTheorems.html).

Al integrar exp(−px), para p=1,2 la constante es cₚ=[1−E exp(−pL)]/[p E L]. Se acotó la distribución del primer récord hasta 320 bits con las probabilidades exactas de los caminos. Los conteos se reconstruyeron por separado restando a cada coeficiente binomial las continuaciones de todos los primeros cruces anteriores. La masa restante se obtiene restando de uno y cotejando con la masa no absorbida; aporta a lo sumo la mitad de sí misma a E L. Para L=ln P se usa la serie de 2·artanh((P−1)/(P+1)), con el resto acotado geométricamente porque el argumento no excede 1/5. Todos los redondeos se hacen hacia fuera.

[Verificación racional](constantes_primer_cruce.py) · [Intervalos calculados](evidencia_constantes_cruce.txt). Para el valor de la unión sin multiplicidad sigue haciendo falta controlar los solapamientos ternarios.
