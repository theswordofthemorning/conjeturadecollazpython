# Cigarras y Vicuñas · La constante del puente sin promediar los tiempos

18 de diciembre de 2026 · [Uso en los padres](PERFIL.md) · [Cota de barrera](PUENTES.md#2-cuántas-palabras-de-partida-hay)

## Normalización

En esta nota la altura se mide en **logaritmo de base tres** del precio. A cada letra impar le corresponde 1−α y a cada letra par −α, donde α=log₃ 2. Bajo la ley inclinada se elige la impar con probabilidad α y la par con probabilidad p=1−α. Los pasos son independientes y de media cero. Poner S₀=0, Sₙ=Kₙ−αn con Kₙ el peso de las primeras n letras. Usar también la marcha opuesta −S. Definir

    U⁺ₙ(B) = P(Sₙ∈B, Sᵢ>0 para 1≤i≤n),
    U⁻ₙ(B) = P(−Sₙ∈B, −Sᵢ>0 para 1≤i≤n),
    V⁺(x) = ∑_{n≥0} U⁺ₙ([0,x]),     V⁻(x) = ∑_{n≥0} U⁻ₙ([0,x]).

Ambos términos n=0 son una masa uno en cero. Las V valen cero en negativos, son crecientes en sentido amplio y continuas por la derecha. Son acotadas por C(1+x)² para x≥0. En efecto, la [cota de puente](PUENTES.md#2-cuántas-palabras-de-partida-hay) en estas unidades da

    Qₙ(x,y) = P(x+Sₙ=y, mín_{0≤j≤n}(x+Sⱼ)≥0)
              ≤ C(1+x)(1+y)(n+1)^(−3/2)                       (1)

para x,y≥0. Los valores finales a tiempo fijo están en una malla de paso uno, por lo que basta sumar en [0,x] y luego en n. Al no haber sumas nulas de longitud positiva por irracionalidad de α, con salida de cero las barreras estricta y débil coinciden.

**Lema local.** Con c=(2παp)^(−1/2), para x,y en [0,M], n≥1 y y−x+αn entero, se tiene

    n^(3/2) Qₙ(x,y) = c V⁻(x)V⁺(y) + O_M(n^(−1/2)).              (2)

La condición de malla importa incluso si x,y varían con n. En particular no se sustituye V⁺ por una interpolación. Damos la prueba para mantener la uniformidad cerca de los saltos.

## 1. Salir de cero

Para series formales en z con coeficientes medidas de soporte finito, usar producto por convolución en la variable espacial. Sean U⁺(z), U⁻(z) las dos series de coeficientes U⁺ₙ y U⁻ₙ, y sea una tilde la reflexión espacial. Si μ es la ley del primer paso, partir una marcha en su mínimo único y leer hacia atrás el primer tramo da

    (1−z μ)⁻¹ = ˜U⁻(z) U⁺(z).

La igualdad es término a término, y 1 denota la masa unidad en cero. Tomar logaritmos formales. Los coeficientes de grado positivo de log U⁺ se apoyan en (0,∞) y los del otro logaritmo en (−∞,0). Separar signos identifica el coeficiente de grado n de log U⁺ con la ley de Sₙ restringida al semieje positivo, dividida por n. Derivar formalmente y multiplicar por U⁺. Para y positivo accesible resulta

    n U⁺ₙ({y}) = ∑_{l=0}^{n−1} ∫_{[0,y)} P(S_{n−l}=y−v) U⁺_l(dv).

Para l≤n/2, la probabilidad es c n^(−1/2)(1+O_M((l+1)/n)) por Stirling, pues y−v está en la malla y es acotado. El error después de multiplicar por √n es O_M(n^(−1/2)) por (1). Para n/2<l<n usar (1) en l y el máximo binomial O((n−l)^(−1/2)). El coste después de multiplicar por √n también es O_M(n^(−1/2)). Para completar la masa de [0,y] se pierde ese mismo orden por la cola l>n/2. Un átomo v=y sólo puede ocurrir en l=n por irracionalidad. Así

    n^(3/2) U⁺ₙ({y}) = c V⁺(y) + O_M(n^(−1/2)).

Vale la fórmula simétrica para U⁻. También se puede permitir y=0 con la condición de malla, que para n>0 lo excluye.

## 2. Dos extremos libres

Partir de nuevo en el mínimo. Si ocurre en l, la caída u desde x y la remontada v hasta y satisfacen u≤x, v≤y y v−u=y−x. La probabilidad de cada posibilidad es U⁻_l({u}) U⁺_{n−l}({v}). En l≤n/2 aplicar el resultado anterior a v, que es positivo por la longitud de la remontada. Tras multiplicar por n^(3/2) y sumar, el factor de cambio (n/(n−l))^(3/2)=1+O(l/n), el error del lema y la cola l>n/2 cuestan O_M(n^(−1/2)), por (1). Se obtiene

    c ∫_{[0,x]} V⁺(y−x+u) V⁻(du).

Aquí V⁻(du) es la medida ∑ U⁻_l(du). El término n−l<n/2 da simétricamente

    c ∫_{[0,y]} V⁻(x−y+v) V⁺(dv).

En el rectángulo [0,x]×[0,y] estas integrales usan respectivamente v−u≤y−x y v−u≥y−x. La frontera contada dos veces pesa O_M(n^(−3/2)). En efecto, si u viene de l y v de r, la igualdad obliga a l+r=n por la malla irracional y la masa de la frontera es precisamente Qₙ(x,y). Esto demuestra (2).

## 3. Ponderación de prefijos

V⁻ es armónica para S detenido al bajar de cero, y V⁺ para el opuesto. Por ejemplo, fijar x≥0 y para cada n grande elegir un y accesible en [1,2]. Descomponer Qₙ₊₁(x,y) por el primer paso, aplicar (2) en ambos miembros y dividir por c V⁺(y)≥c. Hacer n→∞ da

    V⁻(x) = α V⁻(x+1−α) + p V⁻(x−α).

Se elige y en la malla de n+1 y los términos con arranque negativo son cero. La demostración para V⁺ cambia el signo del paso. Así los pesos finales V⁻ o V⁺ conservan su masa al prolongar un prefijo e imponer la barrera. Es la propiedad que usaremos para separar el origen y la llegada de la primera reunión.
