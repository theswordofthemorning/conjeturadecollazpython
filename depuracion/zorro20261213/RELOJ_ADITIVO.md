# Ratón, Leonas, Cigarras y Vicuñas · Fechas de cruce de dos umbrales

17 de diciembre de 2026 · C163, B154 y A153 · [Cruce aditivo](CRUCE_ADITIVO.md) · [Evidencia](evidencia_reloj_aditivo.txt)

Tomar bits independientes eⱼ con probabilidad 1/2 de uno. Con rᵢ=Σ_{j<i}eⱼ poner

    Sᵢ = rᵢ ln 3 − i ln 2,      Vᵢ = Σ_{j<i} (eⱼ/3) exp(−Sⱼ).

En T(x)=x/2 para pares y (3x+1)/2 para impares positivos, Tⁱ(x)=exp(Sᵢ)(x+Vᵢ) para los bits de paridad de x. La ley uniforme se aplica exactamente hasta h en bloques completos de 2ʰ orígenes. Escribir −ν=(ln 3)/2−ln 2 para la deriva de S y μ=3(ln 3)/4−ln 2 para su deriva bajo la ley auxiliar de probabilidad 3/4 de uno. Ambas constantes ν y μ son positivas.

## Estimación con momento centrado

Para a real y b≥0 definir

    Eᵢ = {Sᵢ≥a, Vᵢ≥exp b},     τ = b/ν + (a+b)/μ,     H = 1+|a|+b.

Con constante absoluta,

    Σ_{i≥0} (1+(i−τ)²/H) Pr(Eᵢ) ≤ C exp(−a−b).

Para b=0 vale incluso omitiendo la condición sobre Vᵢ. Se cuentan todas las fechas, con multiplicidad. El centro τ corresponde a descender b con la deriva ordinaria y recuperar a+b con la auxiliar. Puede ser negativo en la extensión a a<0. No se requiere condicionar por la existencia del cruce.

## Ocupación de un intervalo

Para cualquiera de las dos leyes de bits, sea D su deriva, distinta de cero. Para cualquier intervalo [u,u+1] se tiene

    Σ_{j≥0} Pr(Sⱼ∈[u,u+1]) = O(1),
    Σ_{j≥0} (j−u/D)² Pr(Sⱼ∈[u,u+1]) = O(1+|u|).

En efecto, para j≥2 separar las entradas en dos mitades de tamaños comparables. Una de ellas debe apartarse de su media al menos (|u−jD|−1)/2 si esta cantidad es positiva. La probabilidad de esa desviación está acotada por C exp(−c(u−jD)²/j). Basta aplicar la desigualdad exponencial a la suma centrada, cuyo logaritmo de la función generatriz de momentos es ≤Cjθ² por acotación de la segunda derivada del logaritmo por paso (varianza bajo inclinación). Fijada la primera mitad que se controla, la otra debe caer en un intervalo de longitud uno. Su probabilidad es O(1/√j) por la moda binomial y Stirling, pues la separación entre valores posibles es ln 3. Sumar las dos elecciones. Las fechas 0 y 1 se tratan directamente.

Cuando j es comparable con |u/D|, mayor que uno, sumar la gaussiana discreta de anchura O(√|u|) da las dos cotas. Fuera de [|u/D|/2,2|u/D|] se tiene |u−jD|≥c(|u|+j) y queda una cola exponencial. Las estimaciones valen también para intervalos de longitud acotada desplazados una distancia acotada, manteniendo el centro u/D y ajustando las constantes.

En lo que sigue se usan a lo sumo tres bloques independientes. Si sus incrementos se restringen a intervalos de longitud acotada con extremos u₁,…,uₖ y derivas D₁,…,Dₖ, sumar sobre todas las longitudes no negativas da masa O(1) por producto de las primeras cotas. Insertar el cuadrado de la diferencia entre la longitud total y Σ uₗ/Dₗ da O(1+Σ|uₗ|) por la segunda cota y la desigualdad del cuadrado de una suma. Ampliar a todas las longitudes sólo se hace con términos no negativos.

## Dos maneras de pagar la corrección

Para cada fecha fija i y j<i poner Wⱼ=exp(−b−Sⱼ). Si Vᵢ≥exp b, entonces ΣWⱼ≥1. En consecuencia su indicador está acotado por

    Σ_{j<i} 1_{Wⱼ≥1} + (Σ_{j<i} Wⱼ 1_{Wⱼ<1})².

Si no hay término grande, el cuadrado basta. [CuadradoAditivo.cruce](CuadradoAditivo.lean) certifica la versión entera al multiplicar Wⱼ por 3^rᵢ·t para t=exp b entero. La contribución se convierte en 2ʲ3^(rᵢ−rⱼ).

Imponer también Sᵢ≥a. Al cambiar a la ley auxiliar sólo en los pasos entre las fechas j e i, el peso que queda en la esperanza es exp(−Sᵢ+Sⱼ). Se puede elegir un cambio distinto en cada sumando.

**Término grande.** Separar −b−Sⱼ y Sᵢ−a en intervalos [u,u+1), [w,w+1) con u,w enteros no negativos. Tras el cambio desde j, el peso es a lo sumo exp(−a−b−u−w). Los incrementos de los dos bloques están a distancia acotada de −b−u y a+b+u+w. El centro de longitud calculado con las derivas −ν y μ difiere de τ en O(1+u+w). La estimación de ocupación con el factor 1+(i−τ)²/H cuesta a lo sumo C(1+u+w)². La suma ponderada en u,w converge.

**El cuadrado.** Tomar j≤k<i y multiplicar la cota por dos para incluir el orden inverso. Separar Sⱼ+b, Sₖ+b y Sᵢ−a en intervalos de longitud uno con partes enteras u,v,w≥0. Se tienen dos cambios de ley posibles.

- Cambiar desde j deja, tras multiplicar por WⱼWₖ, el peso exp(−a−b)exp(−(Sᵢ−a)−(Sₖ+b)).
- Cambiar desde k deja el mismo factor con Sⱼ+b en lugar de Sₖ+b.

Para cada terna de intervalos elegir el primero si v≥u y el segundo en otro caso. El peso queda acotado por exp(−a−b−w−máx(u,v)). Los tres incrementos de longitudes j, k−j e i−k están a distancia acotada de −b+u, v−u y a+b+w−v. Las derivas extremas son −ν y μ, y la central es una de ellas. La diferencia entre su centro total y τ es O(1+u+v+w). El coste ponderado de ocupación es O((1+u+v+w)²), sumable contra el peso anterior después de extraer exp(−a−b). Esto incluye j=k, con longitud central cero.

Para b=0 sin restricción aditiva, cambiar toda la palabra a la ley auxiliar y separar Sᵢ−a en intervalos de longitud uno. El mismo argumento con un solo bloque da el resultado.

## Comprobación independiente

El [control](control_reloj_aditivo.py) acumula, para cada peso final, el número de palabras, la cantidad de términos grandes y los dos primeros momentos del numerador truncado. Hasta i=15 contrasta esos cuatro totales con cada trayectoria del período, además de cotejar la desigualdad por origen. La tabla se extiende hasta 96 por recurrencia, para cinco umbrales aditivos y tres ganancias. Los momentos tabulados son brutos y truncados en fecha. La sumabilidad centrada es una prueba escrita.
