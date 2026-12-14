# Bastan las primeras 32 posiciones de cada rama de Q

[Continuación con 21 posiciones](CORTE_FASES.md) · [La ley positiva](LEY_POSITIVA.md)

[Segunda imagen](SEGUNDA_IMAGEN.md) · [Prueba en Lean](TreintaDos.lean) · [Mersenne en la primera posición](InicioMersenne.lean) · [Control entero](control_treinta_dos.py) · [Resultados](evidencia_treinta_dos.txt)

## El corte

Para el mapa T(n)=n/2 en pares y (3n+1)/2 en impares positivos, x∼y significa que Tⁱ(x)=Tʲ(y) para algunos i,j≥0 independientes. Usamos R(x)=9x+2 y Q(k)=81k+20. Llamamos acierto a x∼Rᵈ(x) con algún 1≤d≤7.

Cada rama de Q empieza en Q(w) con w≥0 y w≢2 módulo 9. Sus posiciones son Rⁱ(Q(w)) para i≥0. En efecto, Q(R(k))=R(Q(k)). Dado Q(k), mientras k≡2 módulo 9 quitamos la última aplicación de R mediante k←(k−2)/9. El índice disminuye y el proceso termina en una raíz única.

**Teorema. Collatz equivale a que haya acierto en las posiciones 0 a 31 de cada una de estas ramas.** Equivalentemente, sólo se pide acierto para

    81 | 4x+1,     3^68 ∤ 4x+1.

La razón es que 4Rⁱ(Q(w))+1=81·9ⁱ(4w+1). En el inicio, ν₃(4Q(w)+1) vale 4 o 5, pues 9 no divide 4w+1. La valoración aumenta de dos en dos. La posición 31 tiene valoración 66 o 67 y la 32 tiene 68 o 69. [CorteQ.desde_raiz, umbral y treinta_dos](TreintaDos.lean).

El corte limita la profundidad en el índice de R. Hay infinitas raíces y los dos relojes de T quedan libres. La prueba no supone que un número cualquiera de la primera posición tenga ya acierto.

## Los siete candidatos llegan al mismo lugar

Pongamos

    b=76 734 682,      I(t)=2^126·243t−b      para t≥1.

Se cumple 4b−1=81·3 789 367 y 3 no divide 3 789 367. Luego 4I(t)+1=81(2^128·3t−3 789 367) tiene valoración ternaria exactamente 4. Cada I(t) está en la primera posición de su rama.

La tabla muestra el cálculo sobre los enteros negativos para −b y sus siete visitantes. Se cuentan las salidas impares previas al paso 126.

|d|T^126(Rᵈ(−b))|Impares s|s+2d|
|---:|---:|---:|---:|
|0|−1|63|63|
|1|−1|68|70|
|2|−1|66|70|
|3|−1|64|70|
|4|−1|62|70|
|5|−1|60|70|
|6|−1|58|70|
|7|−1|56|70|

El término añadido a Rᵈ(−b) es 2^126·9ᵈ·243t. Las paridades se conservan hasta completar los 126 pasos y cada salida impar añade un factor 3 a la pendiente. Como 243=3^5, resulta

    T^126(I(t))      = 3^68 t−1,
    T^126(Rᵈ(I(t)))  = 3^75 t−1      para los siete d.

Son identidades universales verificadas en [CorteQ.tabla y salidas](TreintaDos.lean). Aquí los siete visitantes se reúnen entre sí. Para reunirlos con I(t) falta probar que las dos salidas se encuentren.

## Por qué no se vuelve a pedir el mismo acierto

Sea x una posición desde la 32 en adelante. Escribimos 4x+1=3^68 t. El entero t es positivo y vale 1 módulo 4. Las dos identidades anteriores dan exactamente

    T^128(I(t))     = x,
    T^128(Rᵈ(I(t))) = R⁴(x)    para cada d=1,…,7.

La primera salida en 126 es 4x. La segunda vale 2187(4x+1)−1. Dos pasos después da 6561x+1640=R⁴(x). [CorteQ.paso128](TreintaDos.lean).

Por tanto el acierto de I(t) es equivalente a x∼R⁴(x). Está entre los aciertos exigidos en la posición 0 y no requiere decidir ninguno posterior. El cuarto salto cubre toda la cola desde la posición 32. Para las posiciones 0 a 31 se mantienen las hipótesis originales. Así se recupera el criterio de [toda Q](SEGUNDA_IMAGEN.md). La recíproca reúne en 1. El traslado puede cambiar de rama y aumentar el tamaño del número.

## Dónde queda Mersenne

Escribamos yₙ=Rⁿ(20). Como 4y₍₃₂₊ₙ₎+1=3^68·9ⁿ, se obtiene

    Acierto(I(9ⁿ))  ⇔  y₍₃₂₊ₙ₎ ∼ y₍₃₆₊ₙ₎.

Para n≥0 estas preguntas cubren las cuatro sucesiones de índices módulo 4 después de los casos iniciales. El núcleo de Lean comprueba que y₀,…,y₃₅ están en {1,2} al paso 530. Por inducción de cuatro en cuatro, **todos los Mersenne positivos llegan a 1 si y sólo si hay acierto en I(9ⁿ) para cada n≥0**. Véanse [CorteQ.subrama](InicioMersenne.lean) y [RamaVeinte.llegada](RamaVeinte.lean).

La rama profunda de 20 reaparece como infinitas primeras posiciones. Queda pendiente probar esos aciertos. Por eso el corte de profundidad no basta para dar una base X finita de números ni decidir Collatz.

## Búsqueda y verificación

Para encontrar b se exploraron magnitudes b≡61 módulo 81 con 243 sin dividir 4b−1. Se iteró U(a)=−T(−a) desde b y desde (9ᵈ(4b−1)+1)/4 para cada d de 1 a 7. Cuando las ocho magnitudes llegan a 1 se puede tomar el mayor de los tiempos de entrada. Desde su llegada, cada paso en 1 añade una salida impar. Esto permite comparar s+2d a la misma altura. El dato útil es un testigo y no se afirma que 32 sea el mínimo posible.

[El control](control_treinta_dos.py) usa T directamente sobre enteros con signo, comprueba la tabla, los pasos 126 y 128, los dos bordes de valoración de la posición 32 y los índices de Mersenne. Para valoración inicial 5 se usa Q(5)=425. Q(1)=101 tiene valoración 4. En [comprobar_ocho.sh](comprobar_ocho.sh) se coteja la evidencia y se compilan ambos módulos con Lean 4.32.2. La tabla de huellas se decide en el núcleo sin axiomas. Las equivalencias principales declaran únicamente propext, Classical.choice y Quot.sound.
