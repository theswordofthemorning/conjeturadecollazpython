# Vicuñas. Los dos menores orígenes que alcanzan una rampa

Fije H≥0 y tome los positivos x≡−1 mod 2ᴴ, x≡1 mod 3ᴶ con J≥1. En el atajo, los H primeros pasos de x son impares. La órbita de f(x)=(4x−1)/3 llega a x en dos pasos, pasando por 2x. Para x>1, f(x)>x. Sea p(J,H) la fracción de esta progresión para la que los dos orígenes positivos más pequeños que visitan x,T(x),…,Tᴴ(x) **no son** x y f(x), en ese orden. Se permite cualquier reloj del visitante.

Para **cada H fijo**, la densidad natural p(J,H) existe y la suma de p(J,H) sobre J≥2 es finita. En particular, la proporción para la que sí son los dos menores tiende a uno al aumentar J. Se toma primero la densidad natural en cada progresión. Para H=20 y J=256, al menos **995065 por millón** tienen los dos orígenes indicados. Aun así, para cada H,J hay toda una subprogresión con un visitante **menor** que x ya en el sitio cero. Esta rampa tiene x coprimo con tres y complementa el [caso de alta valoración de x](../revision20261209/VISITAS_POR_VALORACION.md).

Hay también una garantía **individual, uniforme en H**. Si J≥256, un origen 1≤a≤f(x) distinto de x y f(x) que alcance por primera vez la rampa en el sitio j debe haber efectuado al menos **j+J+32 salidas impares**. Esta cota vale para todo x>1 de la clase y para visitas de cualquier reloj.

## Cuándo entra un visitante nuevo

Denote por G=3ʳ/2ʰ la ganancia de una palabra de h pasos con r impares. En el sitio cero se comparan las llegadas con ganancia ≥3/4. En la referencia ternaria x=1, toda llegada de esa ganancia proviene de un entero n≤4/3, pues Gn≤1. Sólo sirven la palabra vacía y una vuelta 1,2,1. Dan x y f(x) en la clase física. A un número de impares fijo le corresponde el mismo criterio ternario para la referencia y cualquier raíz que comparte esos trits.

Si una fuente distinta y no mayor que f(x) se incorpora por primera vez en el sitio j≥1, su último paso es par. El padre impar sería el sitio anterior de la rampa. El sitio j es mayor que f(x), de modo que la fuente no puede empezar allí. En menos de j pasos cualquier origen que llegue a ese sitio cumple a+1≥(3/2)(x+1), ya que cada paso multiplica el valor aumentado en uno por a lo sumo 3/2. Esto excluye a≤f(x).

En los demás casos, invierta los últimos j pasos de la fuente desde Tʲ(x)=(3/2)ʲ(x+1)−1 y también desde −1. En el segundo cálculo se obtienen enteros, pues los destinos comparten j trits. Si v≥1 cuenta los pasos pares de esa palabra, el corte físico es

    bₓ=3ᵛ(x+1)−d,          b=2·3ᵛ−d,          bₓ≡b mod 3^(J+v).

El camino firmado va de −d a −1 por primera vez en j pasos. La última salida es par y después de la primera llegada a −1 sólo habría pasos impares. Así hay una sola rama por cada d, incluso si se agrupan todos los j≤H. Se tiene 1<d≤2ᵛ y b≥4. La diferencia de los extremos físicos y firmados se deduce de la pendiente común de la palabra. [Identidades en Lean](VicunasCorteDeConfluencia.lean)

El tramo anterior del visitante debe alcanzar bₓ con ganancia al menos L=(3/4)3ᵛ en el límite de una palabra fija. En la raíz entera b no existe tal llegada. En efecto, su origen sería ≤b/L<8/3 y 1 y 2 sólo visitan el ciclo 1,2. Esta exclusión incluye los empates de ganancia.

## Impares obligatorios para cada representante

Suponga primero j≥1. Si el tramo hasta bₓ gasta a lo sumo J+v impares, la misma palabra inversa es legal desde b y termina en un entero n≥3. Para su ganancia g se tiene gn≤b<2·3ᵛ. El origen físico vale n+3ᵛ(x−1)/g y supera 3+(3/2)(x−1)>f(x). Por tanto hay más de J+v impares antes de los últimos j pasos. Corte ese tramo, en sentido inverso, al llegar al impar número J+v. El nuevo extremo físico nₓ=n+3ᵛ(x−1)/g satisface nₓ≥n(x+1)/2.

Tome N=1048576. Cada n≤N llega a 1 con a lo sumo Q=195 impares. Si J≥256, ninguno puede alcanzar b≥4 con J+v impares, pues la llegada tendría que preceder a 1. Así n>N. Si u es el número de impares del tramo restante desde a hasta nₓ, entonces nₓ+1≤(3/2)ᵘ(a+1). Esto vale aun con cualquier número de pasos pares. Como a+1≤f(x)+1<(4/3)(x+1), se necesita (3/2)ᵘ>3N/8, que exige u≥32. Sumando los últimos j−v impares, los J+v del corte y esos 32 se obtiene la cota anunciada.

Para j=0, una llegada con a lo sumo J impares se levanta desde 1. Si el extremo de referencia es n≥2, su ganancia g≤1/n da a=n+(x−1)/g≥2x. Si es 1, el levantamiento de k vueltas da 1+(4/3)ᵏ(x−1), que sólo puede servir en k=0,1 y produce las dos fuentes conocidas. Por tanto un tercero debe superar J impares. Tras cortar en J, el extremo tiene ganancia g≤1/N. Para n>N esto sigue de gn≤1, y para n≤N ya se completaron al menos J−195 vueltas, con (4/3)⁶¹>N. Así nₓ+1=n+(x−1)/g+1≥N(x+1)/2, usando x≥3. Rige de nuevo u≥32. El mismo argumento sin el censo ya impone más de j+J impares para cada J≥1.

## De los cortes al reloj ilimitado

Para un entero b>0 escriba F(s,b) para la suma de g² sobre las palabras inversas legales detenidas exactamente en su s-ésimo paso impar, donde g es la ganancia del prefijo. Para una raíz física que coincide con b mod 3ˢ, cada extremo de corte tiene uniformes los trits restantes. La probabilidad de alcanzar desde ese corte una ganancia adicional ≥L/g es a lo sumo (g/L)². La cota sigue por suma de las palabras de primer cruce, prefijos disjuntos en la ley auxiliar de letras con pesos 3/4 y 1/4. Si g≥L basta la cota trivial uno. Esta deducción sólo usa una unión y permite dependencias entre los cortes. [Cota cuadrática](../revision20261209/ANTEPASADOS_POR_FACTOR.md)

En el sitio cero los únicos rivales desconocidos de x y f(x) tienen más de J impares, y su masa cuesta a lo sumo (16/9)F(J,1). En cada rama de los sitios posteriores, los rivales requieren más de J+v impares y cuestan a lo sumo F(J+v,b)/L². Para cada b fijo, Σₛ F(s,b)<∞. En efecto, un origen impar n contribuye a lo sumo (b/n)² si pasa una sola vez por b. Si vuelve repetidamente, la ganancia disminuye geométricamente en las vueltas porque el término aditivo del ciclo positivo es estricto. La razón del ciclo depende sólo de b. Cada llegada del mismo n tiene un peso impar distinto y la suma en n converge. Para H fijo hay finitas ramas d, lo que prueba la sumabilidad en J. Se aplica el [control de imágenes tardías](../revision20261209/VISITAS_SIN_TOPE.md) a la lista finita de sitios afines y a fuentes acotadas por f(x). Así las cuentas por prefijos dan densidades en los enteros aun sin límite de reloj. Al fijar los bits de la rampa la ley ternaria en cada clase sigue siendo uniforme.

## Cuánto pesa la excepción

Si todas las fuentes hasta N llegan a 1 con a lo sumo Q impares y J>max(1,Q), ningún origen ≤N puede contribuir a F(J+v,b) para b≥4. Tal llegada sería anterior a 1. Para n>N queda F(J+v,b)≤b²/N, pues sólo hay una llegada a peso fijo por origen y la suma de 1/n² sobre n>N es ≤1/N. En b=1, los n≤N requieren al menos J−Q vueltas extra de ganancia 3/4. Usando la cota dos para la suma de 1/n² sobre n≥1 se obtiene

    p(J,H) ≤ (16/9) [2(9/16)^(J−Q) + (1 + Σ_d (2−d/3ᵛ)²)/N].

Con N=1048576 se verificó Q=195. Para J=256, los techos de fallo redondeados hacia arriba son 2, 47, 471, 4935 y 88301 por millón en H=0, 5, 12, 20 y 30. En H=20 entran 732 ramas firmadas. Hasta H=12 se cotejaron además recorriendo directamente cada entero firmado posible. La suma depende de H y aquí queda abierta una cota de concentración uniforme en H.

Para ver que la excepción siempre existe, ponga k=3^(J−1). Se tiene 2ᵏ≡−1 mod 3ᴶ por la factorización al elevar al cubo. Elija l≥J con 3ˡ>2^(k+l) y exija 2ᵏx≡−1 mod 3ˡ. Se conserva x≡1 mod 3ᴶ. El origen a=2ˡ(2ᵏx+1)/3ˡ−1 es positivo para x suficientemente grande y estrictamente menor que x. Su órbita hace l pasos impares y k divisiones hasta x. Los bits iniciales de x se eligen independientemente. Esta subclase ocupa 3^(J−l) de la progresión original. [Programa](cotejar_dos_origenes_en_la_rampa.py) y [salida reproducible](evidencia_dos_origenes_en_la_rampa.txt).
