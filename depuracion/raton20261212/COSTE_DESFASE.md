# Cuándo una reunión exige bajar o esperar

[Siete candidatos](SIETE_RELOJES.md) · [Lean](CosteDesfase.lean) · [Cálculo independiente](siete_relojes.py) · [Tabla](evidencia_siete_relojes.txt)

T divide por dos los pares y envía los impares a (3x+1)/2. Sean x>0, d≥1, R(x)=9x+2, y=Rᵈ(x). Supongamos Tⁱ(x)=Tʲ(y). Sean a y b las respectivas cuentas de salidas impares, H=max(i,j) y r=|i−j|. El mínimo m se toma sobre **las entradas a los pasos de los dos recorridos**, excluido el sitio final. Si un reloj es cero, sólo cuenta el otro. Una reunión es equilibrada si i=j y a=b+2d.

**Toda reunión que no sea equilibrada satisface**

    4m+2 ≤ (2ʳ+1) H.                                           (1)

Esta versión separa desfases pequeños incluso si el salto d es grande. Hay una mejora aritmética, también uniforme en d. Poniendo K(0)=3/2, para r≥1 usar

    K(r) = máximo sobre q≥0 de max(2ʳ,3ᵠ)/|2ʳ−3ᵠ|.

Entonces se puede sustituir el lado derecho de (1) por K(r)H. La [tabla](evidencia_siete_relojes.txt) registra los valores que superan a todos los anteriores hasta r=485. Por ejemplo, si los relojes difieren a lo sumo en 18 pasos, K(r)≤256/13. Hasta 64 pasos de diferencia basta 531441/7153. Una reunión por esa vía, mientras ambas ramas siguen altas, exige un reloj grande.

## La igualdad que compara los relojes

Poner W(x)=4x+1. Hay dos identidades exactas.

    W(Rᵈ(x)) = 9ᵈ W(x),
    2 W(T(x)) = 3^(x mod 2) (W(x)+1).

La segunda se verifica por paridad. Sea M=4m+2. Para una rama de longitud i desde x, con a impares, multiplicar la segunda identidad da

    3ᵃ W(x) / (2ⁱ W(Tⁱ(x))) = ∏_{k<i} (1−1/(W(Tᵏ(x))+1)).

El cociente está entre 1−i/M y 1. La cota inferior sale por inducción del producto, incluso si el extremo inferior es negativo. Poner

    A = 2ʲ 3ᵃ,    B = 2ⁱ 3^(b+2d),    C = 2^(i+j) W(Tⁱ(x)).

Los dos productos son A W(x)/C y B W(x)/C. Si A<B, el primero es a lo sumo A/B y por tanto M(B−A)≤iB. Si A>B, se obtiene M(A−B)≤jA. La igualdad A=B equivale exactamente al equilibrio por factorización en dos y tres.

Si A≠B se concluye M≤H max(A,B)/|A−B|. Cancelar factores comunes deja dos potencias opuestas 2ʳ y 3ᵠ, o un entero ≥2 frente a 1 si ambos factores quedan del mismo lado. Para r=0, el cociente es a lo sumo 3/2. Para r≥1, el caso de un entero frente a 1 tiene cociente ≤2, y queda cubierto porque la potencia de tres inmediatamente superior a 2ʳ o la inferior da K(r)≥2. En efecto si la inferior es menor que la mitad, la superior es menor que 3·2ʳ/2. Por monotonía en cada lado sólo hace falta comparar esas dos potencias. Como los enteros desiguales distan al menos una unidad, K(r)≤2ʳ+1.

Lean verifica en enteros la desigualdad del producto, las dos cotas direccionales en `CosteDesfase.precio` y la exclusión de un encuentro desequilibrado cuando M>(2ʳ+1)H en `CosteDesfase.rigidez`. La mejora K(r) se deduce por escrito y se coteja con todas las potencias hasta la primera superior a 2ʳ en el rango indicado.

## Qué se puede trasladar a una familia entera

Fijados d,i,j, considerar x en una clase módulo 2ᴴ. Sumar 2ᴴt a x conserva las dos palabras. Las dos llegadas cambian respectivamente en

    2^(H−i) 3ᵃ t,     2^(H−j) 3^(b+2d) t.

Si una reunión está equilibrada, se repite para toda la clase positiva. Si no lo está, hay a lo sumo un valor de x en esa clase que la realiza a esos relojes. Para conservar también x≡2 mod 3 basta usar incrementos 3·2ᴴt. Al variar los relojes pueden existir muchas reuniones distintas.

El ejemplo de 89 ilustra el límite. Su séptimo candidato pasa por 89 tras 149 pasos con 80 salidas impares. Al trasladar el origen por 2¹⁴⁹t, la llegada del séptimo cambia en 3⁹⁴t. Para los mismos relojes 0 y 149 la igualdad sólo vale en t=0. Esto permite descartar una extensión automática de ese ejemplo a todos los x de la clase.

## Consecuencia para una componente hipotética

Cada componente de positivos contiene algún x≡2 módulo 3, pues basta llegar al primer impar y realizar su paso. Si x es el mínimo de esa componente en esa clase, todo sitio z alcanzado desde x o desde un candidato que se reúne con x es coprimo con 3. La propiedad se mantiene al dividir una unidad por dos y al hacer un paso impar. Si z≡1, su doble es otro miembro de la componente en la clase de x. Si z≡2, ya está en ella. Por tanto z≥x/2. En cualquier reunión desequilibrada de esas dos ramas,

    H ≥ (2x+2)/K(r).

Esto restringe los relojes al buscar una reunión en una componente hipotética. No afirma que haya tal componente ni que todo candidato se reúna con x.

## Verificación finita

En los 3333 valores x≡2 mod 3 entre 2 y 9998 se compararon los siete candidatos con hasta 1024 pasos por reloj. En las 23331 parejas se encontró una reunión. Se escogió el menor i desde x y el primer j del candidato en ese sitio. Hubo 878 primeras reuniones sincrónicas y las 878 fueron equilibradas. Se cotejaron ambas desigualdades direccionales en cada pareja y (1) y su mejora en todas las desequilibradas. La medición de primeras reuniones no clasifica las posibles reuniones posteriores. Véanse los [comandos](SIETE_RELOJES.md#reproducción).
