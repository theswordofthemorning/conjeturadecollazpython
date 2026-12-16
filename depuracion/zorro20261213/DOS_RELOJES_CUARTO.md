# Ratón y Leonas · Cuándo dos relojes obligan a uno solo

15 de diciembre de 2026 · [Todos los saltos](SALTOS_SIMULTANEOS.md) · [Plazo anterior](../raton20261212/BLOQUES_RAMA.md) · [Evidencia](evidencia_saltos_simultaneos.txt)

Para T(n)=n/2 si n es par y (3n+1)/2 si es impar, escribir wᵢ(n) para el número de entradas impares antes del paso i. Se continúa tras el 1. Sea R(x)=9x+2. Para **todo** entero h≥2³², todo x≥2ʰ, toda distancia d≥1 y todo plazo entero

    0≤H≤h+⌊√h/10⌋,

poner y=Rᵈ(x), de modo que 4y+1=3^(2d)(4x+1). Son equivalentes las dos condiciones siguientes.

1. Tⁱ(x)=Tʲ(y) para algunos i,j entre 0 y H.
2. Tᴴ(x)=Tᴴ(y) y w_H(x)=2d+w_H(y).

En particular, el primer encuentro disponible dentro del plazo admite relojes iguales con los pesos ajustados. Esta equivalencia reduce drásticamente la altura exigida por el [criterio elemental anterior](../raton20261212/BLOQUES_RAMA.md#cuándo-se-sincronizan-dos-relojes-libres), que basta cuando 4x+1≥5·3ᴴ. El nuevo umbral es suficiente y muy grande. No hace falta enumerar h pasos para aplicarlo como un teorema.

## 1. Un entero que no se puede anular por accidente

Para una palabra formal de t entradas aplicar las ramas de T al racional −1/4. Escribir el resultado como C/(4·2ᵗ). Al empezar C=−1, un par conserva C y un impar lo cambia a 3C+4·2ᵗ. Así C nunca es múltiplo de tres. Si u es el número de impares, |C|≤4·2ᵗ3ᵘ, por inducción. Para la palabra verdadera de x se tiene

    4·2ᵗ Tᵗ(x) = 3ᵘ(4x+1)+C.

Sean Xₜ=Tᵗ(x), Yₜ=Tᵗ(y), u=wₜ(x), v=wₜ(y), con D el numerador análogo para y. Tomar la diferencia entera

    Δₜ=3ᵘYₜ−3^(2d+v)Xₜ,
    4·2ᵗ Δₜ=3ᵘD−3^(2d+v)C.

Si Δₜ=0, comparar las valuaciones ternarias da u=2d+v y por tanto Xₜ=Yₜ. Esa reunión equilibrada se conserva. Si ambas entradas son pares, Δₜ=2Δₜ₊₁.

Supongamos u≤A y 2d+v≤A hasta cierto paso t, y que no hubo reunión equilibrada. Entonces

    1≤|Δ|≤2·3^(2A)≤2^(4A+1).

Cada racha simultánea de pares dura a lo sumo 4A+1. En las demás entradas al menos uno de los caminos consume un impar, con un máximo de 2A de esas fechas. En consecuencia

    t ≤ 2A·(4A+2)+4A+1.                                      (1)

[TerminoCuarto.lean](TerminoCuarto.lean) comprueba los numeradores, la cota y la legalidad. [ParesCuarto.lean](ParesCuarto.lean) comprueba la cancelación, la suma de rachas y el margen contradictorio de (1).

## 2. Si un camino llega a un valor pequeño antes del encuentro

Suponer un encuentro a relojes i,j≤H, sin reunión equilibrada en el plazo. Poner L=⌊√h/10⌋, B=⌈log₂ h⌉ y A=2L+40B. Para h≥2³² se tiene 100≤A≤√h/4. En efecto 800B≤√h desde ese umbral, comprobando 800·33≤2¹⁶ y usando que el cociente de dos B sucesivos es menor que √2.

Si aparece algún valor ≤h²⁰ en uno de los dos caminos hasta su respectivo reloj de encuentro, éste tiene que aparecer en una fecha r≥h−20B, ya que T(n)≥n/2. Después quedan a lo sumo L+20B pasos y T(n)≤2n. El valor común Z satisface

    Z≤2^(L+40B),   Z≥2^(h−i)3^wᵢˣ,   Z≥2^(h−j)3^(2d+wⱼʸ),

donde los exponentes de peso se evalúan en x e y respectivamente. Se sigue que i,j≥h−A, wᵢ(x)≤A y 2d+wⱼ(y)≤A. Aplicar (1) a t=mín(i,j). Resultaría h≤8A²+9A+1, imposible por 16A²≤h y A≥100. Esto elimina el caso pequeño sin suponer nada sobre lo que hacen las órbitas cerca del 1.

## 3. Si siempre se mantuvieron arriba

Hasta el encuentro todas las entradas superan h²⁰. Por T(n)≤2n y T(n)≥n/2, resulta 3^(2d)x≤y≤2^(i+j)x. Así 2d≤2H. Al tomar logaritmos de los dos productos, cada entrada impar añade ln(1+1/(3n))≤1/(3h²⁰) y el cociente inicial y/(3^(2d)x) añade como máximo 1/(4x). Por tanto

    |(i−j) ln 2 − (wᵢ(x)−2d−wⱼ(y)) ln 3|
      ≤ (i+j)/(3h²⁰)+1/(4x) < 3/h¹⁹.

El valor absoluto k del coeficiente de ln 3 es a lo sumo 3H≤6h. Si es positivo, la [cota de Simons y de Weger recogida por Lagarias, p. 571](https://deepblue.lib.umich.edu/bitstream/handle/2027.42/135390/jlms0562.pdf?sequence=1#page=10) da una separación mayor que 1/(484 k^13,3), por tanto al menos 1/(484(6h)¹⁴). Para nuestro rango 3·484·6¹⁴<2^(32·5)≤h⁵. Queda k=0 y necesariamente i=j. Hay reunión equilibrada, contradicción. Si los coeficientes tienen signos incompatibles con la cancelación basta ln 2 como cota inferior.

Se ha demostrado que 1 implica 2, y 2 ya exhibe los dos relojes. La separación logarítmica y el ensamblaje son una prueba escrita. Sin altura suficiente puede haber reunión sin equilibrio. Para x=1, y=11 en nueve pasos ambos dan 2, con cinco y cuatro impares respectivamente.
