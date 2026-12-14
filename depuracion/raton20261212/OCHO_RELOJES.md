# Siete encuentros y un compañero menor

[La familia 11](FAMILIA_ONCE.md) · [Una regla que se repite](CADENA_ONCE.md) · [Mapa interactivo](CRUCE_INTERACTIVO.html) · [Prueba del cruce](CruceOnce.lean) · [Controles](#reproducción)

## La pregunta que baja

En enteros positivos sea T(n)=n/2 para n par y (3n+1)/2 para n impar. Escribimos a∼b si Tⁱ(a)=Tʲ(b) para ciertos enteros i,j≥0 independientes. Es una relación de equivalencia porque después de un encuentro se comparte el futuro. Para k≥0 ponemos

    x = 15k+11,    R(x) = 9x+2,    Xⱼ = Rʲ(x),    0 ≤ j ≤ 7.

X₀=x. El [teorema de una familia](FamiliaOnce.lean) dice que Collatz equivale a que, para cada k, exista algún j entre 1 y 7 con x∼Xⱼ. Queremos trasladar esa pregunta entera a un índice menor.

Sea w=15r+11, r<k, y Wⱼ=Rʲ(w). Fijemos cualquier plazo entero L=L(k)≥0. Un enlace exige que **ambos relojes de cada encuentro** estén entre 0 y L. Para cada j entre 1 y 7 permitimos elegir entre dos formas.

| Forma | Primera pareja | Segunda pareja |
|---|---|---|
| Paralela | x con w | Xⱼ con Wⱼ |
| Cruzada | x con Wⱼ | Xⱼ con w |

Si un mismo r permite los siete enlaces, para cada j se obtiene **x∼Xⱼ si y sólo si w∼Wⱼ**, por simetría y transitividad. La equivalencia vale también para reuniones que tardan más de L. El plazo controla el coste de los enlaces.

Por tanto **Collatz equivale a pedir un acierto sólo en los k>0 que carecen de ese traslado**. La vuelta es una inducción fuerte en k. Si hay traslado se toma el candidato que sirve para r. En k=0 se tiene T⁸(101)=11. La búsqueda para cada k es finita, aunque el conjunto de índices pendientes podría ser infinito. [Lean, criterio y equiv](CruceOnce.lean).

La primera elección que ensayamos es y=15⌊k/2⌋+11, Yⱼ=Rʲ(y). El ensayo Pₕ exige las ocho igualdades Tʰ⁺¹(Xⱼ)=Tʰ(Yⱼ) con igual cuenta de salidas impares a ambos lados. Es suficiente para trasladar en paralelo. [Lean, transporte a la mitad](TransporteOnce.lean).

## Un cruce en 147 pasos

Para todo entero t≥0, usar

    k = 61702035833798599934653109772957082872568481 + 2^147 t
    r = 1767004242845953112562498617037157764057 + 2^59 · 3^46 t
    Z = 85199933977212943282759039677263863279 + 15 · 3^78 t.

En esta progresión, llamada C, vale 34919w < x < 34920w. El compañero se obtiene siguiendo el primer candidato durante 88 pasos. Para los siete j≥1 se verifica

    T^88(Xⱼ) = w,
    T^147(x) = T^59(Wⱼ) = Z+1,
    T^147(Xⱼ) = T^59(w) = Z.

Esto da el enlace cruzado con relojes (147,59) y (88,0). Además, T^146(Yⱼ)=Z incluso para j=0. [Lean, comunC, tamano y cruzar](CruceOnce.lean). Estas fórmulas valen para **toda C**.

**Podemos fijar de antemano la espera.** Para cada entero H≥150 existen infinitos t de C y sendos M>2 que llegan a 1 con los siguientes primeros encuentros.

| Parejas | Reloj de la izquierda | Reloj de la derecha | Vértice |
|---|---:|---:|---|
| x con cada Xⱼ, 1≤j≤7 | H | H | M |
| x con cada Yⱼ, 0≤j≤7 | H | H−1 | M |
| w con cada Wⱼ, 1≤j≤7 | H−88 | H−88 | M |

Aquí «primero» quiere decir que **toda** coincidencia de trayectorias exige al menos lo indicado en cada reloj, aunque el otro pueda avanzar sin límite. La mitad queda descartada como compañero hasta H−1, incluso admitiendo cruces. El nuevo r permite trasladar a los 147 pasos. [Lean, rescate](CruceOnce.lean).

El plazo 147 certifica el traslado. Para estos t elegidos la reunión física original sigue necesitando H. La prueba de llegada a 1 selecciona infinitos ejemplos para cada H. Queda abierta la llegada para todos los t de C por este argumento.

## Las tres tablas

Escribimos k=b+2ⁱt y Z=Z₀+15·3ᵖt. Cada celda da el valor tras i pasos en la columna X o i−1 en Y. El peso ajustado es la cantidad de salidas impares más 2j. En las dieciséis entradas el peso ajustado final es p.

| Caso | i | p | X₀ | X₁…X₇ | Y₀ | Y₁…Y₇ |
|---|---:|---:|---|---|---|---|
| A | 107 | 54 | Z+1 | Z | Z+1 | Z |
| B | 88 | 46 | Z | Z+1 | Z+1 | Z+1 |
| C | 147 | 78 | Z+1 | Z | Z | Z |

    A   b = 84932590215291369900279122419081
       Z₀ = 456566294437931718662829103
    B   b = 104798756987843166598191777
       Z₀ = 45017926655119698566575

Para C se usan las constantes anteriores. C está dentro de B al tomar en B el parámetro 199370030456134334+2^59 t. Su sitio superior a tiempo 88 es precisamente w. La tabla adicional para W a tiempo 59 tiene peso ajustado 32 y da Z para w y Z+1 para los otros siete. La pendiente lleva el factor 3^46 procedente de r.

El núcleo de Lean verifica las bases finitas. La extensión usa 4Rʲ(x)+1=9ʲ(4x+1) y Tⁱ(a+2ⁱn)=Tⁱ(a)+3ˢn donde s cuenta las salidas impares de a en i pasos. Las paridades de esos i pasos se conservan por inducción. Al cambiar k en 2ⁱt, la variación final es así 15·3^(s+2j)t. En la mitad del índice cambia sólo 2^(i−1)t. [Tablas A y B](TablasOcho.lean) · [Tabla C y su compañero](CruceOnce.lean).

En A pasa P₁₀₆. Para cada H≥110 hay infinitos k de A con los primeros encuentros de x con los siete Xⱼ a (H,H) y de y con los siete Yⱼ a (H−1,H−1). En B, para cada H≥91, hay infinitos k con los dos primeros renglones de la tabla de primeros encuentros. En ambos casos el M común es mayor que 2 y llega a 1. [Lean, ambas y aislada](SieteJuntos.lean).

## Cómo se prescribe un primer encuentro

Quedan dos sitios consecutivos. Escribimos q=H−i≥3 como 2ℓ+3 o 2ℓ+4. Elegimos Z=4^ℓ u+1. Dos pasos llevan 4v+1 y 4v+2 a 3v+1 y 3v+2. Tras 2ℓ pasos quedan 3^ℓ u+1 y 3^ℓ u+2.

| q | Condición | Dos sitios justo antes de M | M | Ecuación |
|---|---|---|---|---|
| 2ℓ+3 | 3^ℓ u=8a+3 | 2a+1, 6a+4 | 3a+2 | 8M=3^(ℓ+1)u+7 |
| 2ℓ+4 | 3^ℓ u=16a+1 | 6a+1, 18a+4 | 9a+2 | 16M=3^(ℓ+2)u+23 |

La pendiente 15·3ᵖ es impar. A partir de cualquier cota inferior para t se resuelve primero Z≡1 módulo 4^ℓ. En el parámetro restante u tiene de nuevo pendiente 15·3ᵖ. Se resuelve entonces la condición de la segunda columna módulo 8 o 16. De la última columna, al recorrer las soluciones hacia arriba se obtiene

    M = m + 15·3^(p+s)n,    n≥0,    s=ℓ+1 o ℓ+2,    3 no divide a m.

Para garantizar la llegada, si 3 no divide a m y e≥0, se puede elegir n≥0 de modo que m+15·3ᵉn=16ʲ(m mod 15) para un j>0. Para e=0 basta j=m. Por inducción al cubo, 16^(3ᵉ)=1+15·3ᵉ(1+3b) para algún b≥0. Al multiplicar la potencia actual cero, una o dos veces por ese factor, el cociente n avanza módulo 3 en saltos de m mod 3. Una opción permite subir de e a e+1. Al dividir por dos 4j veces se llega a m mod 15. Las semillas posibles entre 1 y 14 alcanzan 1 en el paso 32 o 33. [Lean, levantamiento y llegada](AlturaTerminal.lean).

Ahora M>2 llega al ciclo 1,2. Ninguna trayectoria puede visitarlo dos veces. Si hubiera una coincidencia con un reloj anterior al indicado, al continuar hasta M la unicidad de esa visita forzaría los mismos pasos restantes en ambas ramas. Se igualarían los predecesores inmediatos de M, distintos en la tabla. Esto excluye también desfases arbitrariamente grandes. [Lean, construcción y unicidad](DemoraOcho.lean).

## Cuánto añade el cruce

**Demostración escrita.** Esta sección usa la [cota de Cigarras y su argumento por reflexión](../revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md). La parte asintótica queda fuera de la formalización en Lean.

Fijar h≥146. Sobre k≥0 usamos densidad natural δ, equivalente aquí al conteo uniforme de un período de 2^(h+1) índices. Llamamos Vₕ al acierto directo de x con algún Xⱼ, j≥1, en el paso h+1 con igual peso ajustado. Pₕ es el ensayo de la mitad definido arriba. K es la progresión C, donde siempre tenemos el traslado cruzado. La periodicidad de Vₕ y Pₕ se sigue de la fórmula de extensión de las tablas, incluida la igualdad de pendientes al coincidir los pesos. En K el período 2^147 divide el período elegido.

Cuando h crece, **cada una** de estas densidades es de orden Θ(1/√h).

1. δ(¬Vₕ), los pendientes de la prueba directa.
2. δ(¬Vₕ ∩ Pₕ), los que la mitad retira de esos pendientes.
3. δ(¬Vₕ ∩ ¬Pₕ ∩ K), los que el cruce en C retira después de las otras dos pruebas.

Para la cota superior basta considerar el primer candidato. Es 3²x+2 y x tiene pendiente impar 15 en k. Cigarras con diferencia de peso 2 y aditivo 2 acota la cola de fusión equilibrada por O(1/√h). La fusión, una vez obtenida, persiste.

Sea F(s) la proporción para la que dos vecinos uniformes de igual peso inicial siguen sin fusión equilibrada al cabo de s pasos. Por reflexión, F(s)≥binom(s,⌊s/2⌋)/2ˢ. En A el ensayo de la mitad siempre pasa desde h=106 y el directo se reduce a una sola pareja de vecinos a partir del paso 107. En C se reduce de la misma forma a partir del 147. En C la comparación de x con Y₀ exige exactamente la misma fusión, así que el fallo directo arrastra al de la mitad. En ambos casos el sitio Z tiene pendiente impar en el parámetro libre. Los bits que quedan después de fijar la clase recorren un período completo de los vecinos. Por tanto

    δ(¬Vₕ ∩ Pₕ)     ≥ 2^(−107) F(h−106),
    δ(¬Vₕ ∩ ¬Pₕ ∩ K) = 2^(−147) F(h−146).

La segunda línea también da la cota inferior para los pendientes conjuntos de Vₕ y Pₕ. La fracción adicional que se puede retirar entre ellos queda acotada por abajo por una constante positiva para h grande. El factor 2^(−147) impide deducir de aquí una mejora práctica grande.

También δ(¬Pₕ)=Θ(1/√h). Para la cota superior se condiciona a la paridad de k y se escribe a=9ʲ. Por sustitución,

    k par      T(Xⱼ) = 3Yⱼ + (7−135a)/8,
    k impar    T(Xⱼ) =  Yⱼ + (15a+1)/8.

El paso inicial añade un impar al peso en la primera línea y cero en la segunda. Yⱼ tiene pendiente impar 15a en ⌊k/2⌋. Se aplica Cigarras a cada una de las ocho parejas y se suman las cotas. La cota inferior ya se obtuvo en K.

**Relojes independientes.** A h fijo las tres densidades se conservan si para V se busca cualquier coincidencia física con ambos relojes ≤h+1, y para P las ocho parejas paralelas con ambos relojes ≤h+1. Incluso se puede admitir para la mitad la elección entre ambos tipos de enlace en el punto 3. Para verlo, fijar una clase de k módulo 2^(h+2). Cada sitio comparado es afín en el parámetro restante. Dos pendientes diferentes sólo dan una coincidencia excepcional por clase y relojes. Para pendientes iguales, comparar las potencias de 2 y 3 exige relojes iguales entre X y X, o un paso más del lado X entre X e Y, además de igual peso ajustado. Una coincidencia así persiste hasta los plazos de Vₕ o Pₕ. En C cualquier enlace con la mitad requiere x con algún Yⱼ y todos los Yⱼ han llegado al mismo Z con igual peso ajustado a los 146 pasos. Por ello tampoco un cruce con la mitad altera la tercera densidad. Se descartan sólo finitos índices para cada h. La segunda densidad se refiere a P en paralelo.

Esta última afirmación permite además un plazo que crece con k. En cada bloque 2ᵇ≤k<2^(b+1) tomar h=⌊b/2⌋, con b≥292. Los períodos equilibrados caben un número entero de veces. El total de excepciones físicas por comparaciones de pendientes distintas es O((h+2)² 2^(h+2)), despreciable frente a 2ᵇ/√b. Por suma de bloques, los tres conteos hasta N tienen orden Θ(N/√log N). Para la cota inferior basta el último bloque completo. Para la superior se separan los índices hasta √N y se suman los tamaños de los bloques restantes con log k comparable a log N. No se intercambian los límites en h y N.

## Reproducción

Desde este directorio, con Lean 4.32.2 y Python 3, ejecutar `sh comprobar_ocho.sh`. El [guion](comprobar_ocho.sh) recompila en un directorio temporal, regenera las tablas previas y compara la [salida de control](evidencia_ocho_relojes.txt). Los `#print axioms` del cruce y la construcción emplean como máximo propext, Classical.choice y Quot.sound.

El [control entero independiente](ocho_relojes.py) elige representantes pequeños mediante inversas módulo potencias de dos. Para 46 ejemplos entre los H permitidos, incluidos 150 y 1024, verifica las ramas, sus intersecciones hasta M y la llegada desde M a 1. Para h=15 el período de 65 536 índices da 7067 aciertos directos equilibrados y ningún Pₕ. El [mapa](CRUCE_INTERACTIVO.html) usa el primer representante de C para cada H mostrado. Son ejemplos finitos. La prueba existencial mediante potencias de 16 puede elegir representantes mucho mayores.

**Continuación.** La [cadena de 65 pasos](CADENA_ONCE.md) permite repetir un cruce a cualquier profundidad finita en índices elegidos. Para otros k, buscar w entre los retornos de R(x) a la fila 11 por debajo de x. Comprobar si las restantes ramas pueden enlazarse a ese mismo w, con tiempos distintos y admitiendo las dos orientaciones. Falta cubrir los índices sin traslado o probar un acierto en ellos.
