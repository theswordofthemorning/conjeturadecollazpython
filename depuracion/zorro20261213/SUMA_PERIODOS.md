# Ratón, Leonas, Cigarras y Vicuñas · Suma de períodos y número de componentes

17 de diciembre de 2026 · C127, B118 y A117 · [Exceso](CICLO_TECHO.md) · [Prefijos](LONGITUD_PREFIJOS.md) · [Evidencia](evidencia_suma_periodos.txt)

Sea T(a)=a/2 para a par y (3a+1)/2 para a impar, en positivos y prolongado tras el 1. Considerar todos los ciclos ajenos al 1 cuyo máximo no supera X, contando cada órbita periódica una vez y usando períodos primitivos. Poner β=H₂(log₃ 2)≈0,94995552718833.

- **La suma de sus períodos es O(X^β/(log X)^(3/2)).**
- **Su número es O(X^β/(log X)^(5/2)).**
- **El número C(M) de componentes de la red de las cuatro bajadas e inversas bajo M es M/24 + O(M^β/(log M)^(5/2)).**

Se trata de cotas incondicionales. No excluyen ni un número finito ni un número infinito de ciclos ajenos al 1.

## Un solo presupuesto para todas las órbitas

Tomar N=2ʰ>X y 3^q≤N. Escribir C₁(h,q) para la [cola binomial](LONGITUD_BINOMIAL.md) y D(h,q) para la [suma de los árboles por prefijos](LONGITUD_PREFIJOS.md). La suma de períodos está acotada por

    S(h,q) = h² + mín(C₁(h,q), D(h,q)).

En efecto, enumerar una sola vez los n puntos de la unión de los ciclos. T permuta estos puntos. Si W de ellos son impares, multiplicar las desigualdades 2T(a)≤3^(a mod 2)·(a+1). Los productos de a y T(a) son iguales y se cancelan. Como los a son distintos, completar los factores (a+1)/a hasta N−1 cuesta a lo sumo N. Resulta 2ⁿ≤3^W N. Por tanto qn≤hW+h².

La suma de los números de impares de las n ventanas de longitud h vale ahora hW, pues cada desplazamiento permuta los puntos. El cargo máximo entre cero y w+1−q se suma como en las dos cotas de longitud. Aquí todas las ventanas quedan dentro del conjunto. Se obtiene S sin recargo por posiciones finales.

[ProductoInyectivo](ProductoInyectivo.lean), [UnionCiclos](UnionCiclos.lean) y [SumaPeriodos](SumaPeriodos.lean) prueban el argumento para una colección finita cerrada por T con predecesores internos. [PuntosCiclicos](PuntosCiclicos.lean) construye la enumeración de todos los puntos periódicos admisibles y acota cualquier selección sin repeticiones. La identificación de su cantidad con la suma de períodos primitivos se debe a que cada órbita contribuye exactamente su cantidad de puntos.

## Cuántos ciclos caben

Si un valor positivo x vuelve a sí mismo en d>0 pasos con w impares, entonces 3^w x≤2^d x. La paridad impide la igualdad. También 2^d x<3^w(x+2^d) por [RetornoExcursion](RetornoExcursion.lean). Restando se obtiene x<3^w·2^d<4^d. [PeriodoAltura](PeriodoAltura.lean) lo verifica para cualquier punto y cualquier período positivo.

Escoger un representante de cada ciclo. Para L≥1 hay a lo sumo 4^L representantes menores que 4^L. Los restantes reservan L puntos distintos cada uno, pues una repetición antes de L implicaría un retorno de duración menor que L en el representante. Esos puntos son disjuntos entre ciclos. [CantidadCiclos](CantidadCiclos.lean) da la cota

    número de ciclos ≤ 4^L + ⌊S(h,q)/L⌋.

Elegir h mínimo, q máximo y L=máx(1,⌊h/4⌋). El primer sumando es O(√X) y el segundo gana un factor de orden log X frente a la suma de períodos.

## Aplicación al techo de las bajadas

Cada componente de exceso bajo M determina un [cierre de índice n](CIERRE_TECHO.md) con 24n+17≤M. El ciclo de 27n+20 está acotado por 4(27n+20)≤9(M+1)/2−1. Los ciclos obtenidos de componentes distintas son disjuntos. [CotaExceso](CotaExceso.lean) acota la cantidad de mínimos de exceso por la misma expresión anterior siempre que 9(M+1)≤2N.

Escribir U(M) para la cantidad de terminales mayores que 1 hasta M. Para precisar el error de [su densidad](LEY_UNITARIA.md), escribir s+1=2ʳv con v impar. Para r≥2 par se admiten las clases 7 y 11 de v módulo 12. Para r≥3 impar se admiten 1 y 5. El conteo hasta M por r es (M+1)/(6·2ʳ)+O(1). Se suman O(log M) términos y la cola geométrica omitida es O(1), luego U(M)=M/12+O(log M).

Finalmente [C(M)=1+U(M)−⌊(M+7)/24⌋+E(M)](CICLO_TECHO.md). Insertar la cota de exceso, con h mínimo tal que 9(M+1)≤2N, prueba la fórmula inicial. Las traducciones a órdenes asintóticos y el error de U(M) son pruebas escritas. Lean certifica las desigualdades enteras para los puntos, los representantes y los mínimos de exceso.

## Control finito

    python3 -B control_suma_periodos.py --techos 1 2 7 16 17 41 1024 65536 262144 --anchos 4 8 16 32 64 128 256

El [control](control_suma_periodos.py) compara las clases de v con las uniones incrementales y busca los ciclos ordinarios contenidos en cada intervalo. Para M=262144 obtiene U=21845, C=10924 y E=0. Los únicos puntos periódicos observados pertenecen al ciclo de 1 y 2. El barrido permite comprobar la frontera vacía y el ciclo conocido, sin disponer de ejemplos positivos de exceso. Los resultados se conservan en la [evidencia](evidencia_suma_periodos.txt).

El término de error de C(M) permite calcular [cuántos mínimos ya bajaron en la fecha ⌊log₂ M⌋](DEMORA_DIADICA.md).
