# Una progresión y el factor 729

Para n≥1, T(n)=n/2 en pares y (3n+1)/2 en impares. Escribimos x∼y si existen i,j≥0 con Tⁱ(x)=Tʲ(y). Los dos relojes cuentan pasos de T y son independientes. Se llama Collatz a que todo positivo llegue a 1. Usamos la [ley positiva L(a)](LEY_POSITIVA.md) para los t con 3 ∤ t.

## Qué basta demostrar

Cada una de las siguientes afirmaciones equivale a Collatz, según [EscalaNucleo.lean](EscalaNucleo.lean). Las equivalencias están demostradas. Los encuentros que piden siguen abiertos.

1. Para todo t≥1 con 3 ∤ t, se tiene t∼729t. Basta pedirlo para los impares, pues duplicar ambos extremos conserva el encuentro en ambos sentidos.
2. Fijado **cualquier** p≥1, para todo k≥0 se tiene t∼729t con **t=3^p(6k+1)+1**. Se puede fijar p antes de elegir k. Para p=1 es t=18k+4.
3. Para un a fijo entre 1 y 7, se cumple L(a), es decir, t∼3^a t+1 para todo t≥1 con 3 ∤ t.
4. Hay acierto en las tres progresiones A, B y C de [la ley positiva](LEY_POSITIVA.md#qué-pregunta-se-ha-aislado) y además **n∼729(3^49 n+1)** para todo n=6k+1, k≥0.

En 4, las tres primeras condiciones dan L(49), luego n∼3^49 n+1 en la cuarta progresión. Por transitividad queda exactamente el punto 2 con p=49. Esto sustituye en ese criterio la [lista de 47 exponentes](LEY_POSITIVA.md#qué-queda-entre-49-y-2) por una sola pregunta adicional. Sigue sin saberse si las tres primeras condiciones solas bastan. En 3, L(a) implica 3^r t∼t para r+1≥a, así que alcanza r=6. La recíproca de todos los criterios se obtiene reuniendo en 1.

## Por qué se puede descender

Para n>0, sea u(n)=n/3^ν₃(n). Escribimos n≈m si u(n)∼u(m). Se cumplen n≈2n y n≈3n. En particular, multiplicar por 3 conserva u(n) por definición. Deducir n∼3n de esa observación sería circular.

Para z impar con 3 ∤ z, las dos salidas (3z+1)/2 y 3z+1 son coprimas con 3 y se reúnen con z. Bajo la hipótesis del punto 1 también vale z≈2187z+1 porque

    T(729z) = (2187z+1)/2 = T(2187z+1).

Las aristas son simétricas. El [certificado](pasos_nucleo.txt) da, para todo n>1, un m con 0<m<n y n≈m. Por inducción fuerte cada u(n) llega a 1. Para volver al problema original, escribir n=2^k v con v impar. Después de k+1 pasos se está en T(v), coprimo con 3 y por tanto igual a u(T(v)). Esto incluye los v divisibles por 3. [Prueba del descenso y del retorno](NucleoPositivo.lean).

## Cómo leer las 404 clases

Una fila «A B palabra» parte de n=Av+B con v≥0 y 1≤B≤A. Cada dígito cambia la forma afín completa. Las parejas de dígitos indican ambos sentidos.

| Ida | Vuelta | Transformación de ida | Dominio de ida |
|---|---|---|---|
| 0 | 2 | z ↦ 2z | z positivo |
| 1 | 3 | z ↦ 3z | z positivo |
| 4 | 5 | z ↦ (3z+1)/2 | z impar, 3 ∤ z |
| 6 | 7 | z ↦ 2187z+1 | z impar, 3 ∤ z, bajo la hipótesis |
| 8 | 9 | z ↦ 3z+1 | z impar, 3 ∤ z |

Por ejemplo, «1152 239 4444248007» lleva 1152v+239 a 24v+5. El penúltimo valor es 52488v+10936=2187(24v+5)+1. El 7 usa la hipótesis al revés. El final es menor incluso para v=0.

Se parte de las 36 clases iniciales y se divide el parámetro por paridad cuando hace falta. La búsqueda en anchura que produjo la tabla limitó cada intento a 1 100 000 formas y las pendientes a 750 000 veces la inicial. La prueba usa sólo los caminos guardados. Para cada extremo Cv+D exige C≤A y 0<D<B, o bien C<A y D=B=1, caso en que n>1 implica v>0. [DescensoPositivo.lean](DescensoPositivo.lean) justifica cada arista y cada partición. El [generador](control_nucleo.py) reconstruye TablaNucleo.lean. Lean comprueba cada camino con decide +kernel.

La comprobación entera independiente marca una vez cada residuo del período común 2 359 296. Hay 21 672 aristas y 952 usos de la hipótesis. El camino más largo consta de 263 aristas. Estas cantidades **no acotan los relojes de T** que pide la hipótesis. Las evaluaciones puntuales están en la [evidencia](evidencia_nucleo.txt).

La [revisión de las 952 peticiones](COPA_TRITONAS.md) distingue el tamaño del parámetro, los dos extremos por reunir y los visitantes menores que admite una palabra fija.

## Por qué una progresión basta

Para todo w con 3 ∤ w y todo p≥1 se puede elegir i≥1 con 2^i w=1+3^p n y n≡1 módulo 6. Se empieza con i=1 o 2 para lograr el resto 1 módulo 3. Si 2^i w=1+3^(k+1)t, la identidad de [Altura.vuelta](AlturaTerminal.lean) da

    2^(4·3^k) = 1+3^(k+1)d,    d≡2 módulo 3.

Al aumentar i en 4·3^k, el nuevo cociente es t+d·2^i w, que cambia en 2 módulo 3. Cero, uno o dos aumentos permiten elegir el siguiente dígito. Se elige 0 para subir de nivel y 1 al final. El cociente final es impar porque i>0. [ElevarNucleo.lean](ElevarNucleo.lean) devuelve el representante y reduce ambos extremos por las mismas i divisiones.

Esto aclara qué se gana al hacer más fina la progresión. Cambia el conjunto de representantes. La dificultad de unir las órbitas tras quitar los factores de 2 permanece. El [contraste modular](control_fuego_nucleo.py) calcula los exponentes sin construir los representantes gigantes.

## Prueba de fuego y Mersenne

Sea M(A)=2^A−1. Hay una [identidad sin hipótesis](FuegoNucleo.lean) para todo A≥38.

    T^38(729 M(A)) = T^24(M(A−14)).

En la extensión de T a los enteros, −729 llega a −1 tras 38 pasos con 18 impares. Si x+1=2^A u y u>0, siguen las fórmulas exactas

    T^i(x)+1       = 3^i      · 2^(A−i) u     para 0≤i≤A,
    T^j(729x)+1    = 3^(j−14) · 2^(A−j) u     para 38≤j≤A.

El exponente inicial del segundo miembro es 18+6=24. Si ambos relojes son ≤A−38, se puede avanzar otros 38 pasos en ambos lados. La valoración en 2 fuerza igualdad de relojes y los exponentes de 3 difieren en 14. Tampoco se puede encontrar antes con 2^k x y 729·2^k x, pues avanzar k pasos daría un encuentro con los mismos relojes para x y 729x. Tomando A=2b+39 y u=1 se obtiene, para cada b y cada p, un representante del punto 2 que no se reúne con su múltiplo con ambos relojes ≤b.

**La prueba restringida a M(A) con A impar desde 39 equivale a que todos los Mersenne positivos lleguen a 1.** En efecto, pedir M(A)∼729M(A) equivale a M(A)∼M(A−14). La inducción usa la [pareja impar y par](PruebaMersenne.lean) para A par y las bases hasta 37. En sentido inverso basta reunir los dos Mersenne en 1. En particular, el traslado de 38 pasos por sí solo no resuelve ese encuentro.

[CiclosNucleo.lean](CiclosNucleo.lean) prueba además la cota común A−96 para x=2^A u−h>0 con −h en los 15 puntos de los ciclos de −1, −5 y −17. Para los otros 14 puntos, tras 88 pasos las dos sombras negativas están en esos ciclos y son distintas a igual reloj. El mapa permuta el conjunto. Si hubiese encuentro, se avanzan 88 pasos en ambas órbitas. Quedan al menos 8 bits de imitación y las magnitudes negativas son menores que 256. El resto módulo 256 fuerza sombras iguales y la valoración en 2 fuerza relojes iguales, contradicción. Aquí entran también −37 y −82. Las [excepciones de R](FuegoOnce.lean) corresponden a otra pareja de órbitas.

En la [clasificación posterior](PLAZO_NUCLEO.md) se eleva la barrera para M(A) y 729M(A) hasta A+32 cuando A es impar desde 39. El paso siguiente se alcanza exactamente en cuatro clases de exponentes.

## Reproducción y límite

[comprobar_ocho.sh](comprobar_ocho.sh) regenera la tabla, compila la prueba y coteja ambos controles con sus evidencias. [El segundo control](evidencia_fuego_nucleo.txt) usa T con signo y compara 648 pares de prefijos positivos, además del levantamiento modular. Lean 4.32.2 declara como máximo propext, Classical.choice y Quot.sound en los teoremas comprobados. La comprobación de la tabla prueba la implicación universal **bajo la hipótesis de reunión**. Sigue pendiente establecer esa hipótesis, incluso para los Mersenne.
