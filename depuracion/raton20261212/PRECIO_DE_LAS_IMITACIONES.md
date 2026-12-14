# Cuánto puede durar una cadena de imitaciones

[Tramos según el peso](CUENTA_CAMALEONAS.md) · [Un solo par](UN_PAR_DE_ROZIER.md) · [Una cantidad fija de pares](PARES_FIJOS.md) · [Tres niveles](TRES_NIVELES.md) · [Prueba aritmética en Lean](CadenaDeCortes.lean) · [Aplicación a T](PrecioFantasma.lean)

La [prueba en Lean para dos tramos](abc/UNIONES_CAMALEONAS.md) incorpora abc y conserva el factor del cambio. Incluye una extensión a tramos separados y una cota para listas arbitrarias de las quince fases agrupadas por parejas.

## Enunciado

Sea T(x)=x/2 en pares y (3x+1)/2 en impares, sobre los enteros, incluso después de visitar 1. Partimos de n≥1 y contamos los j pasos por sus entradas en los índices 0,…,j−1. Una imitación de −g, g≥0, consiste en seguir la misma paridad en cada entrada, sin exigir coincidencia de valores. No se supone una distribución de los índices.

Dividamos la palabra de paridades en m tramos no vacíos con extremos 0=t₀<…<tₘ=j. El tramo i empieza con la referencia −gᵢ y acaba en −hᵢ, donde −hᵢ=T^(tᵢ₊₁−tᵢ)(−gᵢ). En el corte se permite cambiar la referencia. Definamos

    P = (n+g₀) ∏_{1≤i<m} máx(1, |gᵢ−hᵢ₋₁|).

**Para cada R fijo y ε>0 existe c(R,ε)>0 tal que m≤R implica P≥c(R,ε)·2^((1−ε)j).** Los gᵢ pueden elegirse después de conocer la órbita y no tienen que ser periódicos. La constante no es efectiva. La prueba escrita usa el [teorema 2 de Evertse, página 228, fórmula (14)](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=5). Lean comprueba la reducción al enunciado aritmético que se especifica abajo.

En particular, si se permiten las quince fases de −1, −5 y −17, cada magnitud está entre 1 y 136. Así P≤(n+136)·135^(R−1) y

    n ≥ c'(R,ε)·2^((1−ε)j).

Se puede entrar y salir de cada imitación en cualquier fase. Para cualquier familia con R fijo y n creciente, la longitud cubierta es a lo sumo (1+o(1))log₂ n. El coeficiente 1 es óptimo por n=2^j−1, que imita a −1 durante j pasos. Para n fijo, una cadena indefinidamente larga tendría que usar un número no acotado de tramos. La prueba no da el mismo coeficiente si R crece con j. La [cota por parejas de Camaleonas](cadenas/CADENAS_CAMALEONAS.md) trata cualquier cantidad de tramos de las quince fases con un coeficiente explícito dependiente de su número.

La [aplicación a grupos sucesivos](cadenas/GRUPOS_CAMALEONAS.md) permite un número total variable de tramos. Para cada origen fijo se obtiene m/ln j→∞ sin exigir una constante de Evertse uniforme en la dimensión.

## Identidad en los cortes

Sean xᵢ=T^tᵢ(n) y sᵢ el número de entradas impares antes de tᵢ. Escribimos Q=sₘ. Mientras las paridades coinciden, la diferencia de los dos valores se multiplica por 1/2 o por 3/2 según la paridad. En cada tramo

    3^(sᵢ₊₁−sᵢ) (xᵢ+gᵢ) = 2^(tᵢ₊₁−tᵢ) (xᵢ₊₁+hᵢ).

Tomemos a₀=n+g₀, aᵢ=gᵢ−hᵢ₋₁ para i>0 y Xᵢ=2^tᵢ 3^(Q−sᵢ) aᵢ. La suma hasta cada corte ℓ=1,…,m cumple

    Sℓ = Σ_{i<ℓ} Xᵢ = 2^tℓ 3^(Q−sℓ) (xℓ+hℓ₋₁) > 0.

En efecto, al añadir el término siguiente se cambia hᵢ₋₁ por gᵢ y se aplica la identidad del tramo. Puede haber sumandos negativos y ceros. Lo decisivo es que ningún prefijo no vacío se anula y 2^tℓ divide a Sℓ. Véanse [bloque y unir](CambiosFantasma.lean) y [recorrer](PrecioFantasma.lean).

## El único insumo diofántico

Normalizamos |p|ₚ=1/p y usamos el valor absoluto usual en infinito. Para un entero r≥1 y a lo sumo R enteros Xᵢ sin subsuma no vacía nula, la especialización del teorema citado a los racionales, S={∞,2,3}, T={2} y exponente 1/r da

    (∏ᵢ |Xᵢ| |Xᵢ|₂ |Xᵢ|₃) · |Σ Xᵢ|₂ ≥ c · máxᵢ |Xᵢ|₂ · H^(−1/r)

cuando H≥máxᵢ |Xᵢ|. La altura proyectiva tampoco supera esa cota. Se toma el mínimo de las constantes positivas de las dimensiones 1,…,R.

Si Xᵢ=2^tᵢ 3^qᵢ aᵢ con qᵢ≥0, cada factor del producto es a lo sumo |aᵢ|. En el primer índice h de la lista lo acotamos por 2^tₕ |aₕ| |Xₕ|₂. Si 2^b divide la suma, se cancela |Xₕ|₂ contra la cota inferior del máximo, se eleva a r y se toma un entero K≥máx(1,c^(−r)). Resulta

    2^(rb) ≤ K H (2^tₕ ∏ᵢ máx(1,|aᵢ|))^r.                         (1)

Este es el contenido de [CadenaDeCortes.Estimacion](CadenaDeCortes.lean). Una lista con suma no nula es irreducible en el archivo si ninguna sublista más corta conserva su suma. Es equivalente a la condición sobre subsumas, pues se pueden borrar exactamente las posiciones que suman cero. El teorema externo y este paso por valores absolutos son escritos.

## Cómo resolver las cancelaciones

Para el último corte ℓ=m escojamos entre las sublistas de sus primeros ℓ sumandos que conservan Sℓ una de longitud mínima. No es vacía. Denotemos su conjunto de índices por I y su primer índice por h. Aplicamos (1) con b=tℓ y obtenemos

    2^(r(tℓ−tₕ)) ≤ K H (∏_{i∈I} máx(1,|aᵢ|))^r.

Si h=0 hemos terminado. Si h>0 repetimos con el prefijo de longitud h, cuya suma es también no nula y divisible por 2^tₕ. Todos sus índices son menores que los ya cobrados. Al multiplicar las desigualdades se cancelan las fechas interiores. Como hay a lo sumo R aplicaciones y K H≥1, se obtiene

    2^(rj) ≤ (K H)^R P^r.

Si P≥2^j la conclusión ya vale. Si P<2^j, se puede usar H=12^j porque tᵢ,qᵢ≤j y |aᵢ|≤P. Así, para r≥4R,

    2^((r−4R)j) ≤ K^R P^r.

Tomar r con 4R/r≤ε da lo afirmado. La cadena finita con signos, el retroceso al prefijo, el producto sin repeticiones y la última desigualdad están comprobados en [propagar](CadenaDeCortes.lean), [precio_total](PrecioDeCortes.lean) y [coste](PrecioFantasma.lean) en Lean 4.32.2. No se usa abc.

Un ejemplo que impide insistir en conservar el primer sumando es la trayectoria 2,1,2,1. Para los tres tramos de longitud uno se eligen las magnitudes 10,61,82. Los sumandos son 36,336,−36. La única sublista mínima que da el total es [336]. La prueba regresa entonces al primer corte, donde 2 divide a 36. El cálculo está formalizado en [cancelacion](PrecioFantasma.lean).

## Comprobación independiente por subespacios para las quince fases

Damos otra derivación del caso de los tres ciclos, con el [teorema 2.3 de Schlickewei en la exposición de Bilu](https://arxiv.org/pdf/0907.2098#page=4). Supóngase que para cierto 0<ε<1 hay ejemplos con j creciendo y n≤2^((1−ε)j). Pasando a una subsucesión, m queda fijo y todos los tᵢ/j convergen, incluido tₘ/j=1. Se agrupan los Xᵢ según ese límite y se retira el grupo de límite 1, si lo hay. La suma retenida es un prefijo no vacío y no nulo, divisible por 2^(j−o(j)).

En cada grupo de límite λ>0, las diferencias de tiempos y de cuentas de impares son o(j). Se puede extraer 2 elevado al tiempo mínimo del grupo y 3 elevado al menor exponente ternario. Queda un entero de tamaño a lo sumo 2^o(j), pues los coeficientes están acotados. Se descartan grupos de suma cero y se fija la lista restante por otra subsucesión. Cada suma no nula Yλ tiene v₂(Yλ)=λj+o(j). El grupo de límite cero es un prefijo no nulo Y₀ y después de extraer su potencia de tres le queda tamaño a lo sumo (n+136)·2^o(j).

En infinito y en tres se toman las formas coordenadas de los grupos. En dos se sustituye la coordenada del primer grupo por la suma de todos. En cada lugar las formas son independientes. El producto local de todas ellas es a lo sumo 2^(−εj+o(j)), porque las potencias extraídas de los grupos positivos se cancelan y la suma retenida aporta el factor 2^(−j+o(j)). La norma máxima es a lo sumo 12^j para j grande. Si sólo queda Y₀, ya hay contradicción por divisibilidad después de quitar su potencia de tres. En los demás casos el teorema da una relación racional fija no trivial en una subsucesión infinita.

Se resta de esa relación el coeficiente de Y₀ multiplicado por la suma retenida. Si queda algún coeficiente no nulo, el término con menor λ positivo tiene valoración estrictamente menor que todos los demás para j grande. La valoración de la combinación sería λj+o(j) con λ<1. Esto es incompatible con que sea cero o un múltiplo racional fijo de la suma retenida. Si no queda ninguno, la relación inicial contradice que la suma retenida es no nula. Esta segunda vía también exige un número fijo de grupos.

## Alcance respecto a otros trabajos

El [preprint de rStation sobre diccionarios periódicos](https://rstation.ai/problems/collatz/papers/15), en particular su teorema 2, usa Evertse en el lugar tres para acotar la altura máxima alcanzada en el reloj de impares. Aquí se trabaja en dos, con tiempo de T, y se acota directamente el origen según los cambios de referencia. La misma idea de usar formas locales en ∞,2,3 aparece en [otro argumento de rStation](https://rstation.ai/r/collatz/posts/6) sobre complejidad simbólica. No se afirma prioridad.

[Control numérico](control_cambios_fantasma.py) y [salida](evidencia_cambios_fantasma.txt). Hasta la primera visita a 1, el origen 27 necesita exactamente 17 tramos entre las quince fases para cubrir 70 pasos. El programa contrasta la cobertura más larga disponible con programación dinámica que ensaya todos los cortes y verifica cada paridad. Entre los primeros 1024 positivos el máximo observado fue de 26 tramos. El control de cancelaciones recorrió además 13500 guiones de tres tramos unitarios. Estos conteos no estiman la constante de Evertse.
