# Vicuñas. Una familia suficiente obtenida por intersecciones

Hay un conjunto decidible S de enteros positivos congruentes con 3 módulo 24 tal que **todos los positivos llegan al 1 si y sólo si todos los miembros de S llegan al 1**. Hasta X, el tamaño de S es O(X^δ/(log X)^(3/2)), donde δ=H₂(log₃2)=0,9499555271… y H₂ es la entropía binaria en bits. En particular S tiene densidad cero incluso dentro de la progresión y la suma de los recíprocos de sus miembros converge. El criterio más débil de descenso de la ficha del [escalón 64](ESCALON_SESENTA_Y_CUATRO.md) también basta cuando se aplica sólo a las parejas que definen S.

## Cómo obtener las parejas

Se usa el atajo T en los positivos. Para cada unidad b>1 módulo tres con b≡3 mod 4, calcúlese su visitante a=a(b) mediante la [tabla afín fija](COBERTURA_TERNARIA_ADAPTATIVA.md). Defínanse L=⌊log₂ b⌋ y h=max(37,L+⌊L/8⌋). Consérvese (b,a) exactamente cuando las dos trayectorias satisfagan

    Tʲ(b) ≥ b   y   Tʲ(a) ≥ b     para cada 1 ≤ j ≤ h.

S es el conjunto de segundos miembros de las parejas conservadas. Un mismo a puede proceder de distintos b. La pertenencia se decide en tiempo finito incluso al recibir únicamente a. En efecto, el primer paso de a da b≤T(a)=(3a+1)/2 en toda pareja conservada. Se pueden recorrer los b hasta ese límite. También se puede invertir cada fila de la tabla, una progresión afín creciente con inicio y salto enteros.

En cualquier componente ajena al 1, su menor unidad b supera 1. Si b fuera par, su mitad sería una unidad menor. Si fuera 1 módulo 4, T²(b)=(3b+1)/4 sería una unidad menor. Por tanto b≡3 mod 4. Cada término de las dos trayectorias después del inicio es una unidad de la componente. La pareja (b,a(b)) pasa las dos cribas a cualquier plazo finito y el visitante pertenece a S. Si todos los miembros de S llegan al 1, esta componente es imposible. La implicación recíproca es inmediata. El número 37 cubre el mayor reloj del certificado de confluencia. Aumentar el plazo de ambas cribas en cualquier cantidad finita y calculable conserva la equivalencia.

Se puede exigir menos que llegar al 1. Para cada pareja conservada con a≥64 basta que algún valor posterior desde a sea ≤min(⌊a/64⌋, b−1). En las filas ordinarias el primer techo ya es inferior a b. En las restantes a=64b+35 y el segundo techo baja el primero en una unidad. Como 3, 27 y 51 llegan al 1, el argumento del menor b vuelve a excluir cualquier componente ajena al 1. Si se omite el escalón adicional y sólo se pide 64y≤a desde cada a∈S con a≥64, la misma prueba del retorno al mínimo excluye toda órbita que escape a infinito.

## Por qué hay pocas semillas

En la octava 2ᴸ≤b<2^(L+1) cada palabra de L paridades se da una sola vez. Se ve por inducción al levantar un resto módulo 2ʲ a sus dos hijos. Sus valores al paso j difieren en 3ˢ, un número impar, donde s es el número de impares del prefijo. Los hijos dan paridades siguientes opuestas.

Sea sⱼ el número de pasos impares hasta j. La fórmula afín da Tʲ(b)=3^sⱼ(b+Cⱼ)/2ʲ, con Cⱼ igual a la suma de 2ⁱ/3^(sᵢ+1) sobre los índices impares i<j. Para j≤L se tiene Cⱼ≤(2ʲ−1)/3<b/3. Si la trayectoria conserva el suelo b, todos sus prefijos cumplen sⱼ−pj≥−1, con p=log₃2. De hecho 3^sⱼ/2ʲ>3/4. Basta contar las palabras que respetan esa barrera.

Para explicitar el factor logarítmico, demos a los bits una ley independiente con probabilidad p de impar. Para el paseo centrado Zⱼ=sⱼ−pj, la probabilidad de permanecer por encima de −u durante n pasos es ≤C(u+1)/√n para u≥0. La misma cota rige para permanecer por debajo de u al cambiar de signo. He aquí una prueba. Para u≤√n, deténgase el paseo al salir de [−u,√n], o al tiempo n si sucede antes. Sus incrementos tienen módulo ≤1. Por la esperanza cero, la probabilidad de salir por arriba antes de n es ≤(u+1)/√n. El valor detenido W está entre −u−1 y √n+1 y tiene media cero, por lo que E(W²)≤(u+1)(√n+1). La martingala Zⱼ²−jp(1−p) acota así la esperanza del tiempo detenido. La probabilidad de aguantar hasta n sin salir es ≤C(u+1)/√n. Para u>√n basta la cota uno.

Fije el peso final entero s y t=s−pL≥−1. Divida los L bits en tres bloques, con ⌊L/3⌋ bits en cada extremo. El primero debe mantenerse sobre −1. Las sumas centradas del último, leído al revés, deben quedarse por debajo de t+1, pues cada una es t menos un valor previo del paseo. Por independencia ambos requisitos tienen probabilidad conjunta O((t+2)/L). Fijados ambos bloques, el peso del central queda determinado por s y su mayor probabilidad puntual binomial es O(1/√L) por Stirling. Por tanto la probabilidad a peso s, con todas las barreras, es O((t+2)/L^(3/2)).

Cada palabra de ese peso tiene probabilidad pˢ(1−p)^(L−s). Su inversa es 2^(δL)((1−p)/p)^t. Puesto que p>1/2, la suma del factor geométrico por t+2 sobre los pesos admisibles está uniformemente acotada. Quedan O(2^(δL)/(L+1)^(3/2)) palabras por octava. El cambio de ley cuenta residuos y no supone independencia de pasos sucesivos en una órbita positiva infinita. Sumando geométricamente hasta b≤(3X+1)/2 se obtiene la cota anunciada para S. La convergencia de la suma de recíprocos se sigue sumando esa cota por octavas con peso 2^(−L).

## Censo finito

| Tope de a | Orígenes en 3 mod 24 | Parejas conservadas | Miembros distintos de S | Miembros con el escalón adicional |
|---:|---:|---:|---:|---:|
| 10 000 | 417 | 13 | 13 | 0 |
| 100 000 | 4167 | 75 | 74 | 0 |
| 1 000 000 | 41 667 | 869 | 817 | 5 |

El primer caso es b=31 y a=27. La trayectoria de 27 pasa por 41, 62 y 31 y desde allí comparte los pasos de 31. Hasta el millón, de los 817 orígenes retenidos, 27 ya pertenece a la base. Los otros 816 alcanzan el techo de todas sus parejas y el mayor primer reloj es 235. La [implementación](cotejar_semillas_de_interseccion.py) recorre las progresiones afines por un lado y las unidades candidatas por otro. Coteja la lista completa de parejas con una segunda implementación de los prefijos mediante numeradores y potencias de dos. La [evidencia](evidencia_semillas_de_interseccion.txt) conserva denominadores y relojes. Queda abierta la caída exigida en S sin tope de tamaño.
