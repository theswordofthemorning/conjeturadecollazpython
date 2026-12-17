# Ratón, Leonas, Cigarras y Vicuñas · Techo para la constante por clases no dominadas

17 de diciembre de 2026 · C226, B217 y A216 · [Renovación](../revision20261210/COLA_EXACTA_GANANCIA.md) · [Evidencia](evidencia_maximo_ternario.txt)

Para raíces de Haar π del árbol inverso de T(x)=x/2 en pares y (3x+1)/2 en impares, poner G_h igual al máximo de 3ʳ/2ʲ en palabras legales con j≤h y r pasos impares. Admitir la identidad. La [cota de las continuaciones](CONTINUACION_TERNARIA.md) y el cálculo de esta nota dan

    0,3524032414 < c < 0,5403433441,     c=lim K²π(G>K),    G=sup G_h.

## Una reducción exacta que persiste

Una palabra determina una clase y módulo 3ʳ de raíces. Guardar (r,j,y). Una clase anterior (s,i,x) domina a ésta si

    s≤r,    i≤j,    y≡x mod 3ˢ,    3ʳ·2ⁱ≤3ˢ·2ʲ.

Todo lo que se podría obtener mediante la segunda palabra ya se cubre con la primera en igual o menor tiempo y con igual o mayor ganancia. Para crecer desde la identidad, **anteponer** una elección inversa e∈{0,1} por el lado de la raíz. La nueva clase es

    (r+e, j+1, z),    2z≡3ᵉy+e mod 3^(r+e).

Para e=0 se exige que 2z esté en la clase previa. Para e=1, que (2z−1)/3 lo esté. El nuevo residuo es único porque dos es invertible. Dos clases relacionadas por dominación mantienen la relación al anteponerles el mismo paso, como prueba [DominioTernario.conservar](DominioTernario.lean).

En cada longitud sólo se extienden las clases nuevas guardadas en la longitud precedente. Descartar las dominadas por la identidad, guardar únicamente la primera aparición de cada residuo a profundidad r y comprobar la dominación por clases más gruesas guardadas. Las clases de la misma longitud y profundidad menor tienen ganancia estrictamente menor. Por inducción, cada palabra de longitud ≤j tiene una representante que la domina entre las guardadas hasta j. No hace falta extender de nuevo una representante más corta porque su extensión ya se procesó. En todo par de clases guardadas estrictamente anidadas, la más fina tiene ganancia mayor. Si llegó después, tuvo que superar la prueba de dominación. Si llegó antes, tiene más unos en igual o menor longitud.

## Energía de todos los plazos

Para un plazo h tomar las clases guardadas con j≤h. El valor del máximo en cada raíz es el de la clase más fina que la contiene. Comenzar con la energía uno. Por cada clase guardada distinta de la identidad, buscar la clase estrictamente más gruesa más cercana que la contiene y que ya está disponible en h. Si sus datos son (s,i), agregar

    3^(−r) [9ʳ/4ʲ − 9ˢ/4ⁱ].

En cada raíz las diferencias se cancelan salvo el máximo menos la identidad. Integrar da exactamente Eπ[G_h²]. El [algoritmo](control_maximo_ternario.py) identifica, desde el último plazo hacia atrás, los intervalos de h en los que se usa la misma antecesora. Al desaparecer ésta se continúa con una más gruesa. Se suman las contribuciones por diferencias de extremos, con denominador común 12ᴴ para todos los plazos h≤H.

## Cota superior

La [identidad de la renovación](../revision20261210/COLA_EXACTA_GANANCIA.md#aproximar-la-constante-desde-arriba) da Δ_h=Eπ[G_h²]−Eπ[G_(h−1)²] decreciente hacia 2μc, con 2μ=ln(27/16)/2. Basta cualquier incremento finito para acotar c desde arriba. Se usa la cota estricta

    2μ > Σ_{i=0}^{11} (11/43)^(2i+1)/(2i+1),

por la serie del logaritmo. Se verifican primero los incrementos hasta h=12 con una tabla independiente sobre todos los residuos que aplica directamente la recurrencia de las dos ramas. Se recupera el valor anterior Δ₁₀=11489579/63700992. A H=30 se guardaron 14964012 clases incluyendo la identidad, con

    Δ₃₀ = 189431015052504933763382443 / 1339996239280201224570273792.

Dividir por la cota inferior de 2μ da c<0,5403433441. [DominioTernario.margen](DominioTernario.lean) verifica la comparación entera. El cálculo de Δ₃₀ es un conteo exacto en Python. Lean no certifica la enumeración de clases ni la renovación. El paso de un incremento finito a una cota universal usa la monotonía demostrada en la nota de Vicuñas.
