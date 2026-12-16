# Ratón, Leonas, Cigarras y Vicuñas · Vecinos de los valores de un prefijo

16 de diciembre de 2026 · C48 · [Inducción anterior](INDUCCION_AISLADAS.md) · [Aplicación a los pendientes](INDUCCION_HUELLAS.md)

## Qué se quiere certificar

Usamos T(n)=n/2 en los pares y (3n+1)/2 en los impares positivos, incluso al pasar por 1. Se cuentan pasos de T desde cero. Escribimos a∼b si Tⁱ(a)=Tʲ(b) para algunos i,j≥0, independientes. Esta relación es transitiva porque se puede avanzar desde la coincidencia más temprana sobre la órbita intermedia. Dos valores relacionados tienen el mismo destino respecto a la llegada a 1.

Para k≥0 sean xₖ=9k+2 e yₖ=81k+20. Buscamos enlazar los dos lados con extremos de índices estrictamente menores. Para cada lado partimos de los H+1 valores de su prefijo. **H limita los puntos de partida**. Damos una cota aparte para los dos relojes de la reunión efectiva.

## Dos vecinos

Para a+1=2ʳu con u impar, poner F=3ʳu. La racha inicial da Tʳ(a)+1=F. Por [la identidad de dos pasos](RachaVisitante.lean), si dos valores aumentados en uno son 3M y M, con M≡3 módulo 4, sus imágenes tras dos pasos coinciden.

- Para a impar y F≡1 módulo 4, r≥1. Al tomar b=⌊a/2⌋ se obtiene Tʳ⁻¹(b)+1=F/3≡3 módulo 4. Los relojes de a y b son r+2 y r+1.
- Para F≡3 módulo 4, incluso si a es par, b=2a+1 cumple Tʳ⁺¹(b)+1=3F. Los relojes son r+2 y r+3.

La primera opción puede bajar el valor sin seguir su órbita hacia delante. La segunda se reserva para la última operación.

Para comparar dos huellas basta conservar todos los [terminales de las bajadas](TERMINALES_HUELLA.md), con equivalencia exacta para cada par de plazos.

## Cadenas decrecientes

Desde cualquier z del prefijo se permiten cero o más pasos de la tabla, eligiendo todas las ramas posibles. La columna de relojes da una igualdad entre iterados de a y de b.

| Condición sobre a | b | Relojes |
|---|---|---|
| par | a/2 | 1, 0 |
| a>1 y a≡1 módulo 4 | (3a+1)/4 | 2, 0 |
| a≡2 módulo 3 | (2a−1)/3 | 0, 1 |
| a>1 impar y F≡1 módulo 4 | ⌊a/2⌋ | r+2, r+1 |

Cada paso conserva ∼ y cumple 0<b<a y 4(b−1)≤3(a−1). Desde el final a se incluye a, también T(a) si a es impar y 2a+1 si F≡3 módulo 4. Se termina ahí. La unión de los resultados para las fechas 0…H es la **huella**. La intersección de dos huellas implica reunión, pues cada origen se reúne con el valor común.

Para n pasos decrecientes desde z hasta a,

    4ⁿ(a−1) ≤ 3ⁿ(z−1).
    Si n≥1, 4ⁿ⁻¹ ≤ 3ⁿ⁻¹(z−1).

La segunda cota se aplica al penúltimo valor, que es al menos 2. Si z+1<2ᴸ, se obtiene n≤3L al usar 4³≥2·3³. Esto controla la profundidad. El número de ramas puede ser mayor.

## Relojes efectivos

Supongamos que todos los valores de los dos prefijos, aumentados en uno, son menores que 2ᴸ. Para n pasos decrecientes y una última operación, hay relojes i desde z y j desde el resultado con

    i ≤ L+2+2n,    j ≤ L+2+n,    i−j ≤ 2n+1,    j−i ≤ n+1.

En la última operación r<L y el desfase absoluto es a lo sumo uno. Cada paso previo tiene relojes ≤L+2 y desfase entre −1 y 2. Al componer las citas (i,j) y (u,v) se usan i+max(u−j,0) y v+max(j−u,0). Esto prueba las cuatro desigualdades por inducción. Si dos cadenas de n y m pasos terminan en el mismo valor, se alinean los relojes de ese valor por el mismo procedimiento. En el primer origen basta H+L+3+2n+m y en el segundo H+L+3+2m+n. Resulta la cota común **H+10L+3**. Se garantiza existencia, sin optimizar los tiempos.

## Corte por un único valor

Para cualquier z no divisible por 3, desde z se obtiene algún b≡2 módulo 9 con b≤2z+1. Se procede por inducción fuerte.

1. Si z es par, bajar a z/2. Si es impar y vale 1 módulo 3, usar T(z) como última operación.
2. En el caso impar restante, si z≡2 módulo 9 basta z. Para z≡5, tanto ⌊z/2⌋ como 2z+1 son 2 módulo 9. El criterio de F autoriza uno de ellos.
3. Si z≡8 módulo 9, bajar a (2z−1)/3, positivo y no divisible por 3, y aplicar la hipótesis.

Los iterados de xₖ e yₖ siempre evitan los múltiplos de 3. Si **2(z+1)≤xₖ**, se obtiene b<xₖ, de modo que b=xₘ con m<k. En particular queda incluido el corte anterior 12(z+1)≤xₖ. Este argumento usa la llegada de ambos lados de los índices menores en la inducción simultánea.

## Doce módulo dieciséis

Escribir k=16t+12. Entonces T²(xₖ)=108t+83=x₍₁₂ₜ₊₉₎ y T⁴(yₖ)=81t+62. Este último tiene preimagen impar w=54t+41. Como 2w+1<xₖ y 3 no divide a w, la construcción anterior da un extremo izquierdo menor. **Desde H=4 ambos lados tienen apoyo por huellas para toda la clase.**

Para comparar con los relojes ordinarios, escribir 9t+7=2ʳu con u impar y M=3ʳ⁺¹u. Sean A=27t+20=x₍₃ₜ₊₂₎ y B=108t+83. Por la racha se obtiene

    Tʳ(A)+1 = M,    T⁴⁺ʳ(yₖ)+1 = 3M,    Tʳ⁺²(B)+1 = 9M.

Si M≡3 módulo 4, yₖ se reúne con A a tiempos r+6 y r+2. En otro caso 3M≡3 módulo 4 y se reúne con B a tiempos r+6 y r+4.

Sea h=max(20,⌊log₂ k⌋) y H≥⌊6h/5⌋. Como 2ʳu<2ʰ⁺¹, r≤h. Si H<r+6 se deduce h<30, r≥h−1 y u<4. Al comprobar 2ʳu≡7 módulo 9 en esos rangos sólo quedan (r,u)=(22,1),(28,1). Las dos excepciones son exactas.

| k | h | ⌊6h/5⌋ | Primer plazo común de contacto de y con un índice menor | Tiempos verificados de llegada a 1 de x e y |
|---:|---:|---:|---:|---|
| 7 456 540 | 22 | 26 | 28 | 283 y 302 |
| 477 218 588 | 28 | 33 | 34 | 289 y 289 |

Para certificar la ausencia hasta 27 y 33 se invierten los pasos desde cada Tⁱ(yₖ). Con j pasos disponibles se descarta z si 3 divide a z o si 2ʲ(z+1)≥3ʲ·81k. Todo visitante permitido tiene A+1<81k y cumple la desigualdad estricta opuesta en cualquier fecha ≤j. Se consulta si z es xₘ con m≤k o yₘ con m<k y se sigue por 2z y, cuando z≡2 módulo 3, por (2z−1)/3. Se excluyen también el corte anterior y la reunión directa. El núcleo de Lean comprueba ambos árboles y los dos testigos de llegada a 1 por pareja.

[Vecinos y cotas](VecinasPrefijo.lean) · [Intersección y corte](HuellaPrefijo.lean) · [Relojes](RelojVecinas.lean) · [Cuatro pasos](PlazoVecinas.lean) · [Ausencias](LimiteVecinas.lean) · [Clase completa](DoceVecinas.lean) · [Reproducción](INDUCCION_HUELLAS.md#reproducción)
