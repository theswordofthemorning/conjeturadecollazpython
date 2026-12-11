# Alpacas. Contar piezas de una misma carga por doblados

Sea I_b=[2ᵇ,2^(b+1)), b natural. Para las primeras llegadas a 1 en el mapa abreviado, λ=E−2O y λ(2n)=λ(n)+1, incluso en n=1. Sea N_b(q) el número de enteros de carga q en I_b, P_b(q) el número de sus tramos consecutivos maximales recortados a I_b y a_b(q)=2^(−b)N_b(q). Una posición no terminante se encuentra fuera de toda clase entera. Así a_b es una subprobabilidad sobre ℤ. Los porcentajes de cargas que siguen se cuentan por valores enteros q, no por número de semillas. [Pregunta sobre piezas de Frinkle–Nikzad, §9](https://hexagonmath.org/pdf/2612.00891v1).

**Un estimador determinista.** Para 0≤j≤b,

    |N_b(q)−2ʲ N_{b−j}(q−j)| ≤ (2ʲ−1)P_b(q).

En cada pieza de longitud L, el número M de múltiplos de 2ʲ cumple |L−2ʲM|≤2ʲ−1, incluidos los bordes. Al dividir dichos múltiplos por 2ʲ se obtiene exactamente la clase q−j en I_{b−j}. Sumando los errores se tiene la desigualdad. En particular es un certificado calculable de un mínimo de piezas que sólo necesita conteos en dos escalas. El [verificador](verificar_rachas.py) coteja la desigualdad para todas las cargas en octavas pequeñas y comprueba el error por intervalo de dos maneras.

**Casi todas las cargas centrales tienen muchas piezas.** Fije K,η>0. Bajo la [ley local de carga en octavas](VENTANAS_CARGA.md#ley-local-de-la-carga-en-toda-la-cuenca), para todo b grande, salvo o(√b) valores enteros de |q|≤K√b,

    P_b(q) ≥ c(K,η) · 2^(b−η√b)/√b.

Aquí «casi todas» permite que una carga concreta sea excepcional en infinitas octavas. Un [transporte creciente entre cargas](PIEZAS_CADA_CARGA.md) elimina las excepciones para la conclusión sobre el número de piezas. Las posibles excepciones del histograma individual de partida siguen abiertas. El estimador es incondicional. La cota de casi todas sólo importa la ley local del reloj de Leen, la masa positiva h y el certificado local ρ<3/2 que permiten deducir la ley de carga. [Leen, teorema A(c)](https://doi.org/10.5281/zenodo.23252397).

**Demostración.** En I_b la ley local escrita en la nota de ventanas da, con error total o(1) al sumar en q,

    a_b(q) = W(q−b−1) · g_{vb}(q) + error,
    W(s) = β∫ H_β(s−r) dν(r),   v = 2/β,   β=log₂(4/3).

g_{vb} es la densidad normal de varianza vb; cambiar v(b+1) por vb cuesta o(1) en suma. W está acotada por arriba y por una constante positiva por abajo: en cada desplazamiento, la suma que define H_β tiene al menos un exponente en [−1,0), de peso ≥ln 2, y ν tiene masa h>0. Por la convergencia en suma, fuera de o(√b) cargas centrales el error individual es o(1/√b) uniforme: si el error total es ε_b, retire las cargas de error mayor que (√ε_b+1/b)/√b.

Tome j₁=⌊η√b/2⌋ y j₂=⌊η√b⌋. Aplique lo anterior en b y en las dos escalas b−j, trasladando las excepciones por j. Sólo se pierden o(√b) cargas. El punto decisivo es que la fase se conserva exactamente: (q−j)−(b−j)−1=q−b−1. Para x=q/√b y j/√b→s, al multiplicar por √b la diferencia de gaussianas converge uniformemente en |x|≤K a φᵥ(x)−φᵥ(x−s), donde φᵥ es la densidad normal de varianza v. Para s>0 esta diferencia se anula sólo en x=s/2. Los dos s, η/2 y η, tienen ceros diferentes, así que el máximo de los dos valores absolutos tiene mínimo positivo en [−K,K]. Por la cota inferior de W, alguna diferencia |a_b(q)−a_{b−j}(q−j)| es ≥c/√b. El estimador da el resultado porque j≤η√b.

**Frecuencia total de interrupciones.** Aquí basta la convergencia gaussiana débil de carga en la cuenca de densidad h>0, deducida de la [ley de reloj](FRONTERA_CARGA.md). Etiquete por ⋆ los enteros que no terminan y sea B_b el número de cambios de etiqueta entre vecinos dentro de I_b. Esas interrupciones pueden ser entre dos cargas distintas o entre una carga y ⋆. Entonces

    limsup √b · B_b/2ᵇ ≥ h/√(2πv).

En efecto, la distribución completa de etiquetas de los enteros pares es la de I_{b−1} tras sumar 1 a las etiquetas enteras y dejar ⋆ fijo. La de I_b es el promedio de las distribuciones par e impar. Emparejando 2m y 2m+1, la distancia de variación total entre la distribución de I_b y esa distribución par es ≤B_b/2ᵇ. En j pasos, por la desigualdad triangular y la invariancia de la distancia por traslación, la distancia correspondiente es ≤Σ_{i=0}^{j−1} B_{b−i}/2^(b−i). Para j=⌊s√b⌋, s>0 fijo, evaluar la diferencia en el semieje entero q≤j/2 (excluye ⋆) da en el límite h[2Φ(s/(2√v))−1], con Φ normal estándar. La ley débil en octavas se obtiene restando los conteos acumulados en sus dos extremos. Si L es el limsup en el enunciado, el límite superior de la suma es ≤sL, trivial si L=∞. Divida por s y haga s↓0.

Por otro lado B_b/2ᵇ≤Pr(A>b) para el tiempo equilibrado de dos vecinos de Leen. Una fusión equilibrada da terminación simultánea o no terminación para ambos. En caso de terminación da igualdad de carga incluso si se prolongó alguna primera llegada: el ciclo abreviado 1→2→1 tiene dos pasos y un impar, y añade carga cero. Esto es también la equivalencia de firmas de Frinkle–Nikzad. Hay un periodo completo módulo 2ᵇ en la octava; su último borde exterior se omite. Bajo la tasa de Leen, limsup √b·B_b/2ᵇ≤κ. Así el orden 2ᵇ/√b de las interrupciones totales se alcanza a lo largo de una sucesión de octavas. La prueba no da esa misma cota inferior en cada octava ni identifica qué carga provoca cada interrupción. [Leen, tasa exacta de fusión](https://doi.org/10.5281/zenodo.23268751). [Frinkle–Nikzad, proposición 8.4](https://hexagonmath.org/pdf/2612.00891v1).
