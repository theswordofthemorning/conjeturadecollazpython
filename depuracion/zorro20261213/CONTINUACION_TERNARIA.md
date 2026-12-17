# Ratón, Leonas, Cigarras y Vicuñas · Usar las continuaciones de hasta dieciséis pasos

17 de diciembre de 2026 · C225, B216 y A215 · [Segundo momento](MOMENTO_TERNARIO.md) · [Evidencia](evidencia_continuacion_ternaria.txt)

Mantener T(x)=x/2 en pares y (3x+1)/2 en impares y la ley de Haar π para la raíz ternaria del árbol inverso. Sea G la ganancia máxima, G_h el máximo hasta h y c=lim K²π(G>K). Se obtiene por escrito y con cálculo racional

    c > 0,3524032414.

## El coste que se ahorra después de una palabra ganadora

Usar el polinomio F del [segundo momento](MOMENTO_TERNARIO.md), b=3/2, L=F(b)=121479/28672 y D(x)=L−F(mín(x,b)) para x≥1. En esta nota D es el déficit del polinomio. En cada clase ganadora C del corte H se elige la palabra de ganancia relativa x_C descrita allí. Su extremo inverso tiene distribución de Haar dentro de C. Sea W=mín(G₁₆,b) medido en ese extremo. Por concatenación,

    G/K ≥ x_C W    en C.

El [control](control_continuacion_ternaria.py) da la ley de W por dos enumeraciones exactas. Una calcula las colas por clases máximas del primer cruce. La otra conserva el máximo de todas las palabras en cada clase y descuenta el máximo previo de las clases que la contienen. Los únicos valores interiores posibles son 3ʳ/2ʲ con j≤16 y 1<3ʳ/2ʲ<b.

| W | 59049 veces la probabilidad |
|---:|---:|
| 1 | 31614 |
| 2187/2048 | 120 |
| 9/8 | 3477 |
| 19683/16384 | 106 |
| 81/64 | 760 |
| 729/512 | 215 |
| 3/2 | 22757 |

## Eliminar la continuación aleatoria

Sea p=π(W=1) y, sobre funciones nulas desde b, definir

    T₀ f(x) = Σ_{1<g<b} π(W=g) f(gx),      S=T₀/p.

Se tiene S⁷=0 pues (2187/2048)⁷>b. Por tanto

    Ψ = (1/p) Σ_{i=0}^7 (−S)^i D,      Eπ Ψ(xW) = pΨ(x)+T₀Ψ(x)=D(x).

Esta función es no negativa y decreciente en sentido amplio. En efecto, 3<F′<7 en [1,b], por los coeficientes y el signo de la derivada de la suma de los términos cúbico y cuártico. Allí D baja al menos 3 por unidad de intervalo, mientras SD es Lipschitz con constante a lo sumo 7b·π(1<W<b)/p<3. Así D−SD decrece hasta cero y luego se anula. Agrupar la suma de Ψ de dos en dos la expresa como suma de aplicaciones de S^(2i) a esa diferencia, dividida por p. Estos operadores conservan el orden y la monotonía.

Se concluye que Eπ[Ψ(G/K) | C]≤D(x_C). Por [la cota de la parada cuadrática](MOMENTO_TERNARIO.md), con p_H la probabilidad auxiliar de no tener éxito hasta H,

    1+1/(5K)−6p_H/5 ≤ K² Σ_C π(C) F(x_C)
                       ≤ K² ∫_{G_H>K} (L−Ψ(G/K)) dπ.

Primero dejar crecer H a K fijo. A continuación hacer K→∞. La medida de G/K por encima de uno, multiplicada por K², tiene cola que tiende a c/u² para u≥1. Para la función continua Ψ de soporte acotado basta aproximar por escalones usando ese límite de colas. Así

    1 ≤ c (L−J),    J=∫₁^b 2 Ψ(x) x^(−3) dx.

## Certificado racional

Desarrollar Ψ como combinación de D(gx), agrupando productos de ganancias y omitiendo los g≥b. Salen dieciséis productos distintos. El control verifica que al aplicar pI+T₀ sólo queda el coeficiente uno de D(x). Para F(x)=Σ_{i=1}^4 aᵢxⁱ, la integral de cada D(gx) contra 2x^(−3) en [1,b] es, con u=b/g,

    L(1−u^(−2)) − 2Σ aᵢ gⁱ Iᵢ(u),
    I₂(u)=ln u,    Iᵢ(u)=(u^(i−2)−1)/(i−2) si i≠2.

Para ln u se usan los diez primeros términos de la serie en z=(u−1)/(u+1), con resto entre cero y 2z²¹/(21(1−z²)). Al sumar se conserva el signo de cada coeficiente. Se obtiene

    1,3991929350 ≤ J ≤ 1,3991929351.

[ContinuacionTernaria](ContinuacionTernaria.lean) comprueba la cancelación de pares de términos y su orden tras eliminar denominadores, la potencia séptima y el margen para la cota final. Las tablas y la integral se verifican por cálculo exacto en Python. La aplicación a las clases de la parada y el paso al límite son escritos.
