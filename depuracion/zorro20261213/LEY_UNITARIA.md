# Ratón, Leonas, Cigarras y Vicuñas · Longitudes a ambos lados del terminal

17 de diciembre de 2026 · C162, B153 y A152 · [Flechas de coste uno](FLECHAS_UNITARIAS.md) · [Evidencia](evidencia_ley_unitaria.txt)

## Ley de los puntos de partida

T divide el par por dos y lleva el impar x a (3x+1)/2. Continúa tras 1. Se usa la lista libre de terminales, sin esperas. Para un terminal s>1 sean B y J las cantidades de flechas consecutivas de coste uno disponibles hacia atrás y hacia delante, respectivamente. B es finito por decrecimiento inverso. Se admite J infinito.

**Entre los terminales 1<s≤N, al tomar N→∞, la proporción con B≥b y J≥j tiende a 6^(−b)·4^(−j)** para todos los enteros fijos b,j≥0. Por diferencias, la proporción para B=b y J=j tiende a (5/6)(3/4)·6^(−b)·4^(−j). Las dos longitudes son independientes bajo esta ley límite. Incluso entre los comienzos B=0 se conserva la cola 4^(−j).

Esto cuenta valores iniciales por tamaño. No da una ley temporal sobre una órbita. Los comienzos de cadena infinita tienen densidad cero, lo que deja abierta su existencia.

## Dos clases por palabra

Numerar los nodos sᵢ, −b≤i≤j, con s₀=s. Escribir

    Xᵢ=sᵢ+1=2^rᵢ vᵢ,     vᵢ impar,     rᵢ≥2.

Fijar todos los exponentes. La condición que une dos vecinos es

    3^rᵢ Xᵢ + 2^rᵢ = 2^(rᵢ+1) Xᵢ₊₁.                         (1)

En el extremo inicial se pide 3∤X₋ᵦ y en el final

    3^rⱼ Xⱼ ≡ 3·2^rⱼ    módulo 2^(rⱼ+2).                    (2)

Estas condiciones son necesarias y suficientes. La última congruencia da la valoración exacta y F(sⱼ)≡3 módulo 4. En (1) dividir por 2^rᵢ da 3^rᵢ vᵢ=2Xᵢ₊₁−1 con vᵢ impar y, al reconstruir hacia atrás, Xᵢ₊₁ múltiplo de cuatro. Luego F(sᵢ)≡3 módulo 4. Además cada Xᵢ₊₁≡2 módulo 3. Junto con la condición inicial, los sᵢ cumplen la clasificación de terminales y (1) da precisamente la flecha. La reconstrucción conserva la positividad.

En el centro X₀ hay exactamente **dos clases módulo M=2^d 3^c**, donde

    d = r₀+2 + suma de (rᵢ+1) para 1≤i≤j,
    c = 1 + suma de rᵢ para −b≤i<0.

Partir de (2) y levantar hacia atrás una clase Y≡u módulo 2^k por (1). Basta resolver 3^r X+2^r≡2^(r+1)u módulo 2^(k+r+1). El coeficiente impar es invertible y la congruencia garantiza la división exacta para recuperar Y. En sentido contrario, levantar desde el inicio cada una de las clases 1,2 módulo 3. Una clase X≡v módulo 3^k impone 2^(r+1)Y≡3^r v+2^r módulo 3^(k+r). El coeficiente de Y es invertible y se recupera un X entero para todo Y positivo de la clase. Las ramas permanecen disjuntas por unicidad de X. El teorema chino del resto da el producto. Las dos clases describen tramos disponibles, que pueden prolongarse por cualquiera de los extremos. Distintas palabras de las mismas longitudes son disjuntas por unicidad de vecinos y valoraciones.

[Aritmética](AritmeticaUnitaria.lean), [levantamientos](ClasesUnitarias.lean), [nodos](NodoUnitario.lean), [palabras](PalabraUnitaria.lean) y [período](PeriodoUnitario.lean) formalizan el argumento finito, incluido el número de clases. El período dado es suficiente. No se necesita probar minimalidad.

## Del conteo a la densidad

Con b=j=0 la densidad entre positivos para r₀ fijo es 2/(3·2^(r₀+2)). Su suma es 1/12. La cola r₀≥R está contenida en X₀≡0 módulo 2^R, así que la densidad de todos los terminales mayores que 1 es efectivamente 1/12.

Dividir 2/M por 1/12 da la contribución condicional de una palabra,

    2^(1−r₀) · producto de 3^(−rᵢ) para i<0
             · producto de 2^(−rᵢ−1) para i>0.

Justificamos la suma infinita mediante truncamiento, sin suponer aditividad numerable de la densidad natural. Para R≥3 leer primero el centro, luego la derecha por orden y por último la izquierda desde el centro. En el primer exponente ≥R todos los anteriores pertenecen a un conjunto finito.

- En el centro basta la cota 2^(−R) entre positivos.
- Al añadir un nodo a la derecha, exigir sólo 2^R∣X nuevo en vez de su congruencia final. El exponente binario del módulo anterior aumenta en R−1, pues se sustituye r+2 por r+1+R. La densidad de esta cobertura es 2^(1−R) veces la de la palabra previa.
- Al añadir un nodo a la izquierda, la ecuación obliga a 3^R∣2X−1 en el extremo izquierdo previo. Una sola clase módulo 3^R sustituye a dos módulo 3, con razón 1/(2·3^(R−1)). La clase satisface 3∤X y el mismo levantamiento la transporta al centro.

En cada posición las palabras previas son disjuntas y la suma de sus densidades es a lo sumo uno. Por tanto la densidad superior del descarte entre positivos es a lo sumo

    2^(−R) + j·2^(1−R) + b/(2·3^(R−1)).

Tiende a cero para b,j fijos. Ahora se suman los factores desde r=2 hasta infinito. El centro da 1, cada vecino izquierdo 1/6 y cada derecho 1/4. El paso al límite y la ley son prueba escrita. Lean llega hasta las clases por palabra.

## Contraste exacto

    python3 -B control_ley_unitaria.py --racha 5 --radio 2 --periodo 131072 --hasta 1048576

El [control](control_ley_unitaria.py) compara 1764 palabras de exponentes 2…5 con b,j≤2. Verifica por T y hojas las dos clases en dos períodos y recorre completos los 153 módulos que no superan 131072. Recompone con fracciones las nueve masas truncadas. Al ordenar por valor hasta 2²⁰, se cuentan los siguientes terminales.

| B mínimo | J≥0 | J≥1 | J≥2 |
|---:|---:|---:|---:|
| 0 | 87381 | 21850 | 5454 |
| 1 | 14564 | 3637 | 897 |
| 2 | 2429 | 602 | 148 |

La [salida](evidencia_ley_unitaria.txt) separa esas cuentas de la identidad de densidades.
