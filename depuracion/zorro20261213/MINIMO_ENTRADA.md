# Ratón, Leonas, Cigarras y Vicuñas · El mínimo de una entrada directa

16 de diciembre de 2026 · [Necesidad](EntradaDirecta.lean) · [Suficiencia](VueltaEntrada.lean) · [Mínimo](MinimoEntrada.lean) · [Evidencia](evidencia_entradas.txt)

**El plazo mínimo sobre todos los múltiplos de 3ʳ se determina con un problema de regreso a 2.** Para r≥8 se caracterizan todos los plazos posibles. Una separación lineal estricta respecto de r log₂ 3 equivaldría a una cota logarítmica uniforme de tiempo entre los positivos que llegan a 2.

## Qué se minimiza

Sobre los positivos, T(n)=n/2 en pares y (3n+1)/2 en impares, continuando después de 1. Sea wⱼ(A) el número de entradas impares en los tiempos 0 a j−1.

* J(r) es el mínimo j≥0 para el cual existen k=3ʳt, t≥1, 0≤l<k y A en {9l+2,81l+20} con Tʲ(A)=9k+2.
* L(s) es el mínimo d≥0 con algún B>0 tal que Tᵈ(B)=2 y w_d(B)=s. L(0)=0 y L(s)≤2s−1 para s≥1 partiendo de 1.

Se exige la llegada a x=9k+2 en la fecha cero de x. Se minimiza también sobre k y se permite ν₃(k)>r. Pueden variar k, l y A al cambiar j. Para el [testigo de veinte pasos](ENTRADA_OCHENTA.md#el-testigo), ν₃(k)=5 y J(5)=10. Son preguntas distintas.

## Fórmula exacta

Si 0≤r≤7 vale J(r)=2r. Para r≥8 poner D=L(r+2). Existe entrada en j si y sólo si

    j≥D,        2ʲ < 3^(j−D+r+4).

En particular, con λ=log₂ 3 y α=λ/(λ−1),

    J(r)=max(D, ⌊α(D−r−4)⌋+1).

La desigualdad estricta distingue el caso de igualdad al comparar pendientes. Los teoremas borde y preciso en Lean prueban el resultado entero, este último con las propiedades de mínimo de D como hipótesis.

## Necesidad

Dos observaciones sirven tanto para la cota como para el cálculo.

1. Si Tʲ(A)=2+3^W q con W=wⱼ(A), entonces A=B+2ʲq con B positivo, Tʲ(B)=2 y wⱼ(B)=W. Se invierte el camino retirando la traslación. En una preimagen par se duplica el resto. En una impar, al aporte trasladado le queda un factor tres que permite invertir el resto b por (2b−1)/3, entero positivo por la misma congruencia que para la preimagen original. Se conservan todas las paridades.
2. En cada paso 3^(A mod 2)(A+1)≤2(T(A)+1)≤3(A+1). Así

       3^W(A+1) ≤ 2ʲ(Tʲ(A)+1) ≤ 3ʲ(A+1).

**Caso W<r+2.** Retirar q=3^(r+2−W)t, múltiplo de tres. Como A<81k, se tiene 2ʲ<9·3^W. El segundo punto aplicado al resto B da B+1<27 y B≡2 módulo 3. Estas son todas las primeras llegadas posibles.

| B | 2 | 5 | 8 | 11 | 14 | 17 | 20 | 23 |
|---|---|---|---|---|---|---|---|---|
| Pasos a 2 | 0 | 3 | 2 | 9 | 11 | 8 | 5 | 10 |
| Impares | 0 | 1 | 0 | 4 | 5 | 3 | 1 | 4 |

Después sólo se agregan vueltas de dos pasos y peso uno. Por tanto j≥2W y 4^W<9·3^W, que obliga a W≤7. Si W<r, q es múltiplo de 27. Para A=9l+2<9k se exigiría 2ʲ<3^W, imposible. Para A=81l+20 se tendría B≡20 módulo 27, luego B=20. Eso da j=2W+3 con W≥1 y contradice 2ʲ<9·3^W. Se concluye r≤W≤7 y j≥2r.

**Caso W≥r+2.** Elegir un sufijo de d pasos que contenga exactamente r+2 impares. Con i=j−d, el primer punto da Tⁱ(A)=B+2ᵈt con Tᵈ(B)=2 y w_d(B)=r+2. Así d≥D y

    2ʲt < 2ⁱ(Tⁱ(A)+1) ≤ 3ⁱ(A+1) ≤ 3ⁱ·81k = 3^(i+r+4)t.

Se obtiene la desigualdad pedida al sustituir d por D. En los bordes r≤7 ya basta 2·3^(r+2)≤3·2ᴰ y 4ʳ<9·3ʳ para deducir D≥2r.

## Suficiencia y corte

Para r≤7 tomar t=2·7ʳ y l=(4ʳt−2)/9, entero porque 28≡1 módulo 9. Se tiene l<k por 4ʳ<9·3ʳ. Desde 81l+20=2+2^(2r)·9t la traslación de r vueltas alcanza x.

En r≥8, tomar B que realiza D e i=j−D. El sistema

    27l+7=2ⁱv,       3^(i+1)v=B+1+2ᴰt

determina una clase de v módulo 27·2ᴰ. Elegir v arbitrariamente grande. Como 81l+21=3·2ⁱv, una racha de i impares conduce desde 81l+20 hasta B+2ᴰt. La traslación de los D pasos restantes lleva a x. Se respeta el orden por

    27·2ᴰ(k−l) = (3^(i+r+4)−2ʲ)v + 7·2ᴰ − 27·3ʳ(B+1).

Si i≥6, desde 9l+2 se obtiene v en i pasos. Se puede hacer 12(v+1)≤9k+2 aumentando v, pues 27k/v tiende a 3^(i+r+4)/2ᴰ>2ⁱ≥64. El teorema recortar da una elección entera. Para r≥8 basta tomar j=max(J(r),D+6), a lo sumo seis pasos más que el mínimo. Se consigue tanto la entrada como el corte del extremo opuesto. Para [la inducción](FALLO_MENOR.md) falta todavía el segundo sitio 81k+20.

## Cuándo habría una brecha lineal

La siguiente consecuencia tiene prueba escrita. Restringir n a los positivos que llegan a 2. Escribir τ(n) para la primera fecha de 2 y q(n) para los impares antes de esa fecha. Así τ(2)=0 y τ(1)=1. Sea δ el límite inferior de log₂(n)/q(n) al tender q(n) a infinito en ese conjunto, con valor +∞ si los pesos estuvieran acotados. Entonces

    liminf L(s)/s = λ + min(2−λ,δ),
    liminf J(r)/r = λ + α min(2−λ,δ).

En particular **liminf J(r)/r>λ si y sólo si existe C finita con τ(n)≤C log₂(n+1) para todo n que llega a 2**.

En efecto los q valores impares z antes de la primera llegada son distintos. Ordenándolos de menor a mayor, el de puesto j≥1 es al menos j. De la fórmula multiplicativa de T,

    P = ∏ (1+1/(3z)) ≤ ∏(1+1/j) = q+1,
    τ(n) = λq + log₂ n − 1 + log₂ P.

Las vueltas adicionales aportan dos pasos por impar. Se sigue que

    L(s) = min {τ(n)+2(s−q(n)) con q(n)≤s y n que llega a 2}.

Para una sucesión minimizante con q acotado el cociente tiene límite inferior al menos dos. Con q tendiendo a infinito, L(s)/s es un promedio de τ(n)/q y 2, con pesos q/s y 1−q/s. Esto da la primera cota inferior por subsecuencias. La otra dirección se obtiene usando 1 o tomando s=q(n) en la sucesión que realiza δ. Por la cota para B+1 se tiene L(s)≥λs−(λ−1). Por ello la rama D del máximo de J(r) supera a α(D−r−4) a lo sumo en una constante. La segunda identidad resulta de α(λ−1)=λ.

Si δ>0, hay una cota uniforme q(n)=O(log₂(n+1)) y la fórmula de τ da la buscada. Recíprocamente q≤τ y log₂(n+1)/log₂ n tiende a uno en toda sucesión con q tendiendo a infinito. La equivalencia deja abierta la brecha y tampoco implica que todos los positivos alcancen 2.

## Control finito

[Las 201 filas](minimo_entrada_20261216.txt) incluyen testigos k,l y B. Si una fecha d candidata para L(s) se pudiera mejorar, el segundo punto de la prueba exigiría

    B ≤ ⌊3·2^(d−1)/3ˢ⌋−1.

En el conjunto tabulado el máximo de esta cota es 4 216 163. [El generador](minimo_entrada.py) agrupa divisiones y recorre impares. Un B par con s>0 se mejora quitando la primera división. [La comprobación](control_minimo_entrada.py) usa pares e impares, pasos individuales, primeras llegadas y vueltas. Ambos limitan los tiempos explorados mediante L(s)≤2s−1. La ausencia de una llegada corta basta para descartar el candidato. Para r≤12 también se recorren las preimágenes del x concreto hasta el primer contacto. La minimalidad sobre todos los k usa la fórmula demostrada.

| r | D | B | J(r) |
|---|---|---|---|
| 7 | 17 | 1 | 14 |
| 8 | 19 | 1 | 19 |
| 20 | 42 | 251 | 49 |
| 100 | 175 | 13 255 | 193 |
| 200 | 341 | 3 066 367 | 372 |

Tras la [compilación](PLAZO_OCHO.md#reproducción), para reproducir los cálculos en esta carpeta ejecutar

    python3 -B minimo_entrada.py --maximo 200 --cota 4300000 --salida minimo_entrada_20261216.txt
    python3 -B control_minimo_entrada.py --archivo minimo_entrada_20261216.txt --maximo 200 --cota 4300000 --arbol 12

Los enteros grandes se conservan en decimal. La tabla y la afirmación de límite inferior quedan fuera de la formalización de los lemas enteros.
