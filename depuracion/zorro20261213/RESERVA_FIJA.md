# Ratón, Leonas, Cigarras y Vicuñas · Una reserva ternaria fija para la primera hoja

17 de diciembre de 2026 · C269, B260 y A259 · [Aislamiento en toda la franja](AISLAMIENTO_QUINTO.md) · [Ventana de una hoja](VENTANA_EXACTA.md)

## C269 · Cuánto cuesta evitar a todos los demás lectores

Para aislar un lado con una sola hoja basta impedir que la lea otro. La [proyección en 13](AISLAMIENTO_QUINTO.md#b253--el-obstáculo-entre-10-y-11) reservaba cifras ternarias en proporción al plazo. Estudiaremos una reserva de **89 cifras en total**. Se pierde una parte de los índices de esa clase. Hay que controlar además el redondeo de las progresiones, que se trata [por separado](CUATRO_NOVENOS.md).

Trabajamos con T(a)=a/2 para a par y (3a+1)/2 para a impar positivo, incluso tras 1. Sean p<N≤2p, x=81p+20, R=ν₂(x+1)≥1, F(x)=3^R(x+1)/2^R≡3 módulo 4 y p=3^89 n. En cada caso N y R pueden variar. Definir

    s=54p+13,   y=T^R x=F(x)−1,   Yδ=3^δ(y+1)−1,   δ=0 o 1.

El terminal s tiene F(s)=F(x) y orden binario R+1 de s+1. Los dos Yδ son las [previas](DICCIONARIO_FUENTE.md#por-qué-dos-pasos) de su fuente. Si un lado A=9k+2 u 81k+20, 0≤k<N, lee s por bajadas desde alguna fecha, necesariamente T^I A=Yδ para algún I≥0. Un mismo valor x no tiene copia izquierda en el corte. Excluir el propio lado.

**Lema.** Para una visita de otro lado, escribir v para el número de impares en las I entradas de A. Definir su pendiente

    Λ = 2^(I−R)·3^(R+δ−v).

Considerar sólo las visitas con Λ≤33/16. Existe una colección común de clases de n, cada una módulo una potencia de tres, que cubre todas esas visitas y cuya suma de densidades es menor que 1/2. Para cada visita se puede tomar una clase que contiene **todos** los enteros n' para los que

    A + 3^93 Λ (n'−n) es entero.                                              (1)

La densidad de una clase módulo m es 1/m. La suma es una cota por exceso, aun con solapes. No se deduce una densidad natural para una unión infinita usando sólo esa suma. El interés de (1) es que para una familia de W expresiones afines de lectores se requieren a lo sumo W clases. En una progresión de B enteros n de paso coprimo con tres tales clases cubren menos de B/2+W términos. El resultado no exige independencia de las cifras.

## B260 · Invertir hasta que se agoten las cifras

### Retirar el final de la racha

Invirtiendo desde Yδ los últimos k=min(I,R) pasos, con e pares en ellos, se obtiene

    T^(I−k) A = (3/2)^(R−k) 3^(δ+e) (x+1) − M,       1≤M≤2^e.                 (2)

En efecto M comienza en 1. Una inversa par lo duplica. Una inversa impar lo sustituye por (2M+1)/3, entero porque la parte que multiplica x+1 aún tiene un factor de tres antes de esa inversión. Esta última sustitución no aumenta M.

Si I≤R y δ+e≥1, (2) da A>2x, imposible por el corte. Si δ+e=0 e I<R, resulta A≡8 módulo 9 pues 3 divide x+1. Con I=R sólo queda x. Por tanto I>R.

Poner g=δ+e. Tras las R inversiones se está en 3^g(x+1)−M. En las siguientes d inversiones, para 0≤d≤I−R, sean w el número de impares invertidos y q=w−g. Hacer lo mismo partiendo de 21·3^g−M. El resultado real y la pendiente en ese punto se escriben como

    a + 3^93 λ n,             λ=2^d/3^q,             a+1≤21λ.                (3)

La última desigualdad se conserva al invertir z en 2z o en (2z−1)/3. El q nunca decrece y avanza a lo sumo de uno en uno. Hasta q=93 la diferencia de las dos evaluaciones es entera. Así a es un entero positivo y, al leer los d pasos en sentido directo, T^d a=21·3^g−M≥20 con w impares. Una preimagen entera positiva de una rama fija tiene la paridad correcta.

### Antes y en la frontera

Si al acabar q≤89, el origen proyectado a tiene el mismo resto que A módulo 81. Para un derecho, (3) y A<162p dan λ<2, luego a=20. Para un izquierdo, A<18p da λ<2/9, luego a=2. Desde la primera fecha de cualquiera de esos dos enteros se permanece en {1,2,4,5,8,10}. Esto contradice T^d a≥20 para d=I−R>0.

Para **90≤q≤93**, se cumple a>4096. En efecto para todos los 1≤z≤4096, si T^d z≥20 hay a lo sumo 87 impares antes de d. [ReservaLectores.pequeno](ReservaLectores.lean) lo demuestra en el núcleo de Lean, comprobando por bloques los impares y quitando un paso a los pares. Pero w≥q. En particular no se puede terminar allí con Λ≤33/16, por (3).

Todo lector considerado atraviesa entonces q=93. Tomar su primera llegada. Se tiene λ=λ_d=2^d/3^93 y d≥156, pues

    21·2^155 < 4096·3^93,       λ_156>384.

Para cada d hay a lo sumo 21λ_d posibilidades para el entero a. Todas las rutas anteriores que dan el mismo par (a,d) dejan exactamente la misma expresión **a+2^d n**. Se cuentan estos pares una sola vez.

### La primera pendiente pequeña

Desde cada par dejar que sigan todas las palabras inversas ordinarias. Tras r letras con k impares, la pendiente es λ_d·2^r/3^k. El valor tiene la forma

    (b + 2^(d+r) n) / 3^k,       b entero.

Exigir que sea entero selecciona una sola clase de n módulo 3^k. Parar cada rama en cuanto la pendiente sea ≤33/16. La palabra parada es prefijo de la inversión real si ésta termina con Λ≤33/16. En particular la clase contiene a n. Si la inversión real completa las r' letras con k' impares, en (1) el coeficiente de n'−n es 2^(d+r')/3^k'. Como k'≥k, la misma clase cubre todos los n' de (1).

Dar peso 1 a la raíz, un cuarto del peso al hijo par y tres cuartos al impar. Las palabras paradas tienen peso total ≤1, primero en cada truncación por [ReservaLectores.masa](ReservaLectores.lean), después por paso al límite. Para una parada de peso 3^k/4^r se cumple

    1/3^k = (2^r/3^k)^2 · 3^k/4^r ≤ (33/(16 λ_d))^2 · 3^k/4^r.

Sumando las clases por (a,d), la suma de densidades es a lo sumo

    Σ_{d≥156} 21 λ_d (33/(16 λ_d))^2 = 42 (33/16)^2 / λ_156 < 1/2.

Esta prueba usa orígenes positivos, sin hipótesis sobre convergencia global. [Axiomas](evidencia_lean_reserva_fija.txt). Quedan fuera de Lean la composición afín, la asignación de las clases y la suma infinita.

## A259 · Comparaciones independientes

El [control](control_reserva_fija.py) calcula desde cada entero hasta 4096 la llegada a {1,2}. El máximo de impares es 87 y el máximo de fechas es 149, ambos en 3711. Luego invierte las dos previas de las 512 hojas de esta forma con p≡3 módulo 8, p<8192 y F(x)≡3 módulo 4. Usa N=2p y fechas físicas I≤R+11. Se examinan 789183 estados con multiplicidad. Además de las 512 lecturas propias aparecen 84 visitas con proyección entera dentro de las cuatro cifras finales y 62 que sobrepasan la reserva disponible en su p. Esta muestra usa el orden ternario real de cada p, sin exigir 89 cifras.

Se contrasta por separado la primera parada desde a+2^d n, con a=4097 artificial y d=156,157. A profundidad 18 se prueban las clases por inversión entera de dos representantes y se rechaza el siguiente entero. El conteo por longitud y peso da las mismas 14 y 16 palabras detenidas y se prolonga hasta 512. No se afirma que esos dos pares procedan de lectores. [Resultados](evidencia_reserva_fija.txt).

Desde esta carpeta se reproduce con

```sh
lean --version
lean ReservaLectores.lean
python3 -B control_reserva_fija.py --fin 8192 --exceso 11 --directo 18 --fondo 512
```
