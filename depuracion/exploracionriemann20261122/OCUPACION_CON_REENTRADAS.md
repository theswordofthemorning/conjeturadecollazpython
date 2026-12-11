# Perdices. Tiempo fuera de una franja cuando se permiten reentradas

Suponga que los valores xⱼ de una órbita positiva del atajo son distintos y que xⱼ≤A(j+1)² desde algún índice. En los M=⌊N/ln N⌋ pasos que empiezan en N, escoja cualquier franja [X,3X), incluso después de ver la trayectoria. En cada bloque suficientemente tardío, **más de uno de cada ocho pasos termina fuera de la franja**. Se pueden contar todas las salidas y vueltas. Si al menos tres quintos de los pasos terminan dentro, hay **más de M/70 entradas desde fuera** en ese mismo bloque. Son proporciones del bloque entero. No se prescribe el hueco entre dos entradas consecutivas.

La [oscilación de factor 5,75](FRANJAS_CUADRATICAS.md) sólo necesitaba un máximo y un mínimo. Esta cota impide concentrar casi todo el tiempo en una sola escala aun si se reservan unos pocos pasos para alcanzar alturas extremas. El [conteo por toda la escala](CRUCES_DE_ESCALA.md) trata el caso de una órbita repartida entre muchas franjas.

## Enunciado para tramos finitos

Sea x₀,…,x_M cualquier tramo inyectivo de enteros positivos, T(x)=x/2 si x es par y T(x)=(3x+1)/2 si es impar. Escriba U=max xⱼ y k=⌈log₂(U+1)⌉. Para cualquier sucesión de esos tramos con M→∞ y U≤M^{κ+o(1)}, vale h=liminf[(log₂ M)/k]≥1/κ. En particular, M≤U y k=O(log M). En el bloque anterior κ=2, pues N=M^{1+o(1)}. Puede variarse tanto el tramo como el número real X>0 de una fila a otra. Se usa [X,3X) para particionar el eje, y usar [X,3X] cambia a lo sumo un destino por inyectividad.

Denote d la fracción de destinos x₁,…,x_M fuera de la franja y r la de entradas xⱼ fuera, xⱼ₊₁ dentro. Para cada punto de acumulación (d₀,r₀) se cumplen

    h ≤ P + d₀ log₂5,         P = log₂(50419217803648 / 5¹⁸)/18,
    h ≤ d₀ + (1−d₀−r₀) log₂(1/(1−u)) + r₀ log₂(1/u)    para 0<u<1.

La primera cota con κ=2 da liminf d≥0,126228…>1/8. En la segunda tome u=1/40. El extremo derecho crece con d₀ y r₀. Para d₀=2/5 y r₀=1/70 resulta estrictamente menor que 1/2, como demuestra 2²⁸·40⁴²<2³⁵·39⁴¹. La compacidad da ambas afirmaciones uniformes sobre X para M grande. Toda la prueba cuenta palabras de una órbita determinista.

## La referencia cuesta un número subexponencial de palabras

Ponga p=log₃2 y asigne a cada valor su nivel entero Dⱼ=⌊log₃(xⱼ/X)⌋. La franja elegida es exactamente Dⱼ=0. En una ventana que arranca en x₀, Sⱼ cuenta los impares anteriores a j, z=log₃(x₀/X) y Eⱼ es la suma de log₃(1+1/(3xᵢ)) sobre esos impares. Entonces

    Dⱼ = Sⱼ + ⌊z−jp+Eⱼ⌋,     Dⱼ₊₁ = Dⱼ + eⱼ − bⱼ,

donde eⱼ=xⱼ mod 2 y bⱼ es la disminución de ese último suelo de j a j+1. Siempre bⱼ∈{0,1}, porque 0≤Eⱼ₊₁−Eⱼ≤log₃(4/3)<p<1. Llamamos referencia a la palabra b y mecánica a la que se obtiene con E constante.

Para un largo m fijo, las m+1 fases jp módulo 1 para 0≤j≤m tienen separación mínima Δₘ>0. Elija Yₘ tal que m/(3Yₘ ln 3)<Δₘ. En cualquier bloque de m salidas todas ≥Yₘ, la corrección varía menos que Δₘ. Entre la fase inicial y la fase inicial más esa variación puede haber a lo sumo un corte. Un solo suelo podría depender de la corrección en su fecha. Se puede elegir una fase constante en ese intervalo que le dé su valor real, conservando todos los demás suelos. La palabra es, pues, una de las m+1 palabras mecánicas de la rotación. Se incluyen los extremos con la convención del suelo.

En cualquier ventana inyectiva de k pasos, al dividir en bloques de m, a lo sumo ⌈Yₘ⌉ bloques completos contienen una salida pequeña. Para m fijo, especificar sus posiciones y sus letras cuesta Oₘ(log k) bits, incluido el último bloque incompleto. El resto se describe con a lo sumo (k/m)log₂(m+1) bits. Haciendo primero k→∞ y luego m→∞, el número total de referencias admisibles es 2^{o(k)}, uniformemente en X. Esta prueba finita sólo usa la inyectividad. No presupone la suma de recíprocos en una órbita infinita.

## Contar las ventanas de una sola trayectoria

Hay W=M−k+1 ventanas completas de k pasos cuando M≥k. Sus palabras de paridad son distintas. Dos palabras iguales exigirían semillas congruentes módulo 2ᵏ y las semillas distintas están entre 1 y U<2ᵏ. Éste es el lugar donde interviene que todos los estados son enteros positivos distintos. [Codificación de Terras en el laboratorio](../perdices20261007/COMPLEJIDAD.md#2-la-ley-de-repetición).

Fije una referencia de largo B=18 y un nivel de salida l. Sume, sobre las 2ᴮ palabras de paridad, el peso 5^{−n}, donde n cuenta los destinos con D≠0. La suma máxima sobre niveles y referencias mecánicas vale C=50419217803648/5¹⁸. Para reproducirla, empiece por el vector constante 1 y lea la referencia al revés. Para cada b y nivel l los dos destinos son l−b y l+1−b. Multiplique el valor en cada destino por 5 si es cero y por 1 en caso contrario y sume. Eso calcula el numerador. Si |l|>18 ningún camino llega a cero y el numerador es 2¹⁸. Para enumerar las 19 palabras se usan los cortes de fase −jp de los incrementos de ⌊v+jp⌋. Los incrementos de ⌈v+jp⌉ dan la misma lista, incluidos los extremos por los límites laterales, y equivalen a las disminuciones de ⌊z−jp⌋.

En una ventana de k pasos todos salvo O_B(1) bloques completos de B tienen referencia mecánica. Un bloque restante cuesta a lo sumo 2ᴮ en suma de pesos. Como el máximo C es uniforme sobre el nivel inicial, la suma de pesos de las continuaciones sobre los bloques se acota por el producto de esos máximos. Para la referencia y nivel inicial fijos se obtiene C^{k/B}·2^{O_B(1)}. Basta distinguir 2k+3 niveles iniciales, agrupando cada cola |l|>k, donde todos los destinos están fuera. Sumando sobre las referencias se llega a C^{k/B}·2^{o(k)}.

Para nuestras W ventanas, la media geométrica de sus pesos es 5^{−k(d+O(k/M))}. En efecto, al promediar cada una de las k posiciones, sólo faltan O(k) destinos en los bordes del tramo. La media aritmética domina a la geométrica. Tomando logaritmos de la cota para la suma se obtiene la primera desigualdad, pues log₂ W=log₂ M+o(1). La comparación estricta con 1/8 equivale a 50419217803648⁸<2⁷²·5¹²⁶.

## Contar entradas desde fuera

Lea una ventana al revés con referencia y nivel final fijos. Si el nivel presente está fuera de cero, los dos posibles predecesores reciben peso 1/2 cada uno. Si está en cero, el único predecesor también en cero recibe peso 1−u y el otro recibe u. Para cada destino los pesos suman 1. La suma de los productos sobre todas las palabras es 1 por inducción. En el sentido ordinario del tiempo, un paso pesa 1/2 si termina fuera, u si entra desde fuera y 1−u si permanece dentro. La media geométrica de las W ventanas se evalúa con las fracciones d y r, con error de borde O(k/M) en cada fracción. El número de referencias y niveles finales vuelve a ser 2^{o(k)}. La misma comparación con la media aritmética demuestra la segunda desigualdad.

El [certificado Lean](ReentradasUnaOrbita.lean) evalúa en el núcleo el máximo de la recurrencia finita y las comparaciones numéricas. El [cotejo independiente](cotejar_reentradas.py) propaga en sentido directo desde cada nivel y contrasta por enumeración completa hasta seis pasos. Las identificaciones con la órbita y los pasos al límite tienen prueba escrita. [Evidencia](evidencia_reentradas.txt).
