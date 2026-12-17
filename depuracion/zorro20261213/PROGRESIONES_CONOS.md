# Ratón, Leonas, Cigarras y Vicuñas · Visitantes en progresiones y ventanas

16 de diciembre de 2026 · C105, B96 y A95 · [Mitad nueva](MITAD_NUEVA.md) · [Programa](control_progresiones.py) · [Evidencia](evidencia_transicion.txt)

## Enunciado escrito

Usamos T sobre positivos, par a x/2 e impar a (3x+1)/2, prolongado tras 1. Fijar un módulo M≥1 y una razón real λ>1. Para cada exponente s de una [tabla válida](TABLAS_CONOS.md) existen c>0 y C>1 uniformes en la clase A módulo M y el objetivo z positivo con 3∤z. Para X≥Cz,

    #{X < y < λX, y ≡ A mod M, T^j(y)=z para algún j≥0} ≥ c (X/z)ˢ.

Se pueden exigir trayectos hasta z bajo un techo C X, aumentando C. La ventana tiene anchura proporcional a X. Con s=0,91 se usan los pesos externos de nivel 20. No se afirma uniformidad al variar M ni al estrechar λ. Si 3 divide a z sólo se puede retroceder por dobles, de modo que la hipótesis sobre z importa.

[Krasikov y Lagarias, §2](https://arxiv.org/pdf/math/0205002#page=3) proporcionan las desigualdades para contar antepasados bajo un techo. [Monks, Monks, Monks y Monks, teorema 4.1 y lema 4.3](https://arxiv.org/pdf/1204.3904#page=7) garantizan acceso inverso a progresiones. Su longitud cuenta pasos inversos impares, según su definición de longitud y norma. Usamos el lema para la parte coprima con 6. La selección de escala y el transporte de una familia disjunta se detallan aquí. Queda por revisar la prioridad de la combinación.

## Plantillas de longitud acotada

Escribir M=2ⁿ3ᵐd con (d,6)=1. Sea b una hoja de la [expansión](MASA_PERSISTENTE.md#cómo-trasladar-las-desigualdades), N/4<b≤N y 3∤b. Queremos llegar a b desde la progresión con un número acotado de pasos de T independiente de N.

1. Para d>1 el lema 4.3 da un antepasado z′ múltiplo de d, con 3∤z′, usando a lo sumo ℓ=(d−1) ord_d(3/2) pasos inversos impares. Elegir una palabra válida para un representante positivo de cada clase admisible de b módulo d·3^(ℓ+1). La misma palabra sirve para todos sus representantes positivos. Tras r divisiones inversas por 3 la diferencia sigue siendo múltiplo de d·3^(ℓ+1−r), pues las operaciones son x↦2x y x↦(2x−1)/3. Cada división es entera y da un impar positivo. Así se conserva el residuo final módulo 3d. Hay finitas plantillas, luego también está acotado el número total de pasos. Para d=1 usar z′=b. Cada paso inverso multiplica por un factor entre 1/2 y 2, por lo que z′ es comparable con b y todos los valores intermedios son O_M(b).
2. Prescribir los n primeros bits de paridad de y mediante A módulo 2ⁿ. Desde el residuo obtenido módulo d añadir una palabra en P(x)=x/2 y D(x)=(3x+1)/4 que lo envíe a cero. Aquí D representa dos pasos de paridades 1,0. En los residuos módulo d ambas aplicaciones son permutaciones. D después de P y P después de D difieren en 1/8, por lo que componer una con la inversa de la otra da una traslación generadora. Las inversas son potencias positivas en este grupo finito. Si d=1 basta la palabra vacía.
3. Sea J el orden de 3/4 módulo d, o 1 para d=1. Entonces D^J fija cero módulo d. Se pueden añadir r bloques D^J, con r≥0. La palabra completa de t pasos simples, p de ellos impares, representa (3ᵖy+C₀)/2ᵗ. Se tiene 3ᵖA+C₀≡0 módulo d. El número p varía de J en J.

## Elección de la escala

Fijar 1<λ₁<λ₂<λ. Para cada X y z′ elegir uno de un conjunto finito de r y un entero q de forma que

    λ₁ X < 2^q z′ / 3^(p+J) < λ₂ X.

En logaritmos de base dos basta llevar una fase a un intervalo abierto de longitud log₂(λ₂/λ₁) módulo uno. El paso J log₂3 es irracional por factorización única. Por el principio del palomar, algún múltiplo positivo del paso tiene distancia a un entero estrictamente entre cero y la mitad de esa longitud. Los múltiplos no negativos de ese múltiplo hasta completar una vuelta, en uno u otro sentido, dan una lista finita que sirve para cualquier fase.

Tomar N=⌊X/R⌋ con R fijo suficientemente grande y después exigir X≥Cz. Dado que z′ es comparable con N, se tiene q=log₂R+O_{M,λ}(1). La lista de prefijos se eligió antes de R. Así q puede superar cualquier cota fija requerida por esa lista y a la vez queda acotado independientemente de X y z.

## Ajuste exacto

Tras el prefijo pedir j divisiones pares, luego D^J, finalmente i divisiones pares hasta z′, con i=q−t−j−2J. Sea B=4^J−3^J. La ecuación es

    3^(p+J) y = 2^q z′ − 2^(t+j) B − 3^J C₀.

Imponer que la derecha sea congruente a 3^(p+J)A módulo 3^(p+J+m). Esto fija 2ʲ en una clase invertible, pues 3∤z′ y B es unidad. El 2 genera las unidades módulo cada 3^a. En efecto, v₃(4−1)=1 y al elevar al cubo un número 1 módulo 3 la valoración de su diferencia con 1 aumenta en uno por el binomio. El orden es 2·3^(a−1). Así se puede tomar 0≤j<2·3^(p+J+m−1). La elección de R deja i≥0. El término restado al valor principal queda uniformemente acotado. A partir de X suficientemente grande, y está en la ventana abierta.

La ecuación da y entero de clase A módulo 3ᵐ y, como d divide a z′ y a B, también módulo d. Módulo 2ᵗ fuerza 3ᵖy+C₀≡0. Esta congruencia caracteriza la palabra de paridades por inducción, pues la primera paridad viene determinada módulo 2 y cada paso consume un bit. En particular y≡A módulo 2ⁿ. Al terminar el prefijo el valor es 2ʲv con

    v = (2^(i+2J) z′ − B)/3^J,     v−1 = 4^J(2^i z′−1)/3^J.

La primera expresión es entera por la ecuación y la coprimalidad de 2 y 3. La segunda asegura v≡1 módulo 4^J. Aumentando R se obtiene v>1. Las J bajadas D son válidas y dan 2^i z′. También las D del prefijo se efectúan por encima de 1 para X grande, al ser el prefijo de longitud acotada. Siguen las i divisiones y la plantilla de z′ a b.

## Cuenta y alcance en la red

Si z no es 2 módulo 9, multiplicarlo por una potencia de 2 de exponente a lo sumo 5 para llegar a esa clase. Ese objetivo auxiliar es a lo sumo 32z y lleva a z por mitades. Tomar C de forma que N supere cuatro veces el objetivo auxiliar. La raíz aperiódica y la inducción por pesos de [Masa persistente](MASA_PERSISTENTE.md) dan al menos c′(N/z)ˢ hojas con conjuntos de visitantes disjuntos. Colocar un y por hoja conserva la cuenta. Los pasos hasta b son de longitud acotada, y desde b el trayecto al objetivo queda bajo N. Se obtiene el techo afirmado.

En la red fijar z≡2 módulo 9. Para un intervalo fijo de índices (αL,βL) con 0<α<β≤1 y cualquier progresión de índices de uno de los lados, escoger una ventana de valores estrictamente interior y convertir la progresión a módulo 9M o 81M. Hasta n pasos iniciales se leen en las fechas, después sólo hacen falta P y D hasta z′. La plantilla de z′ a b queda bajo (9L+1)/16 aumentando R. [RedSinPlazo](RedSinPlazo.lean) transmite desde allí la conexión a z. Basta H≥n, donde n es la valoración binaria del módulo de índices. Si los n bits prescritos se pueden prolongar a una palabra de P y D, usar esa prolongación desde el comienzo y basta H=0. Esto incluye y≡1 módulo 8, prolongado por dos D al imponer y≡1 módulo 16.

La prueba es escrita. El [control independiente de trayectorias](control_progresiones.py) trata 1 953 combinaciones de clases y hojas. Verifica el ajuste modular en todas y recorre las 1 008 palabras con q≤8192. El resto se omite en la iteración directa. El [último cuarto](ENTRADA_NUEVA.md) ofrece una versión explícita con constantes menores para dos clases concretas.
