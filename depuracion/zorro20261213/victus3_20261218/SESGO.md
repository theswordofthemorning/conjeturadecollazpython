# Cigarras y Vicuñas · Sincronización con paridades inclinadas

18 de diciembre de 2026 · [Puentes](PUENTES.md) · [Aplicación a la primera reunión](ATOMOS.md) · [Espera en un nivel](../../revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md)

Necesitamos saber qué pasa si un segundo origen, cuya relación afín con el primero pertenece a una lista fija, quiere llegar tarde con un desfase de pesos acotado. Aquí la ley del primer camino es de Bernoulli de parámetro α=log₃ 2, distinto del medio usado para proporciones naturales de semillas. El segundo camino sigue la paridad exigida por la relación. Sus bits no son independientes de los primeros.

## 1. El reloj con sesgo

Sea T el atajo positivo. Se sigue tras 1. Comparar un sitio u y otro v=3ᵍu+d, donde g es un entero con signo y d es racional con denominador potencia de 3. Se llama sincronización a g=d=0. El bit b de u y el bit c de v valen 1 para impares. Se usa la paridad del numerador para un racional de denominador impar. Se tiene

    c=b si d es par,     c=1−b si d es impar,
    g′=g+c−b,            d′=(3ᶜd+c−3^g′ b)/2.                  (1)

El denominador de d′ sigue siendo potencia de 3. En efecto, el numerador antes de dividir por dos es par por la regla de c. Esto define el proceso sin elegir u, y sigue exactamente las dos órbitas cuando los sitios se realizan en positivos. La sincronización es absorbente.

**Lema de regreso.** Fijados una lista finita de estados iniciales y un K, existen C,c₀>0 tales que, leyendo H bits b independientes con probabilidad α de impar,

    P(no sincronización antes de H, g_H≥−K) ≤ C exp(−c₀ H^(1/4)).       (2)

En particular se incluye la primera sincronización exactamente en H.

### Demostración

Los instantes de desacuerdo se deciden **antes** de leer su bit b. Los bits en esos instantes se pueden suministrar de una sucesión independiente de bits Bernoulli de parámetro α y los de acuerdo de otra de la misma ley. En cada desacuerdo g aumenta en 1 con probabilidad 1−α y disminuye en 1 con probabilidad α. Si hubo al menos H^(1/4) desacuerdos y g_H≥−K, la probabilidad es ≪exp(−c₁H^(1/4)). Basta sumar sobre la cantidad posible de desacuerdos la cola exponencial de las sumas de la primera sucesión, de media negativa. No se condiciona en la cantidad final.

Por la desigualdad exponencial de Hoeffding podemos descartar también las palabras con |Σ_{i<l}bᵢ−αl|>H^(2/3) en algún prefijo de longitud l≤H, de probabilidad ≪H exp(−2H^(1/3)). En las palabras restantes con menos de H^(1/4) desacuerdos, |gᵢ|=O(1+H^(1/4)). Cada multiplicador 3^(Σc)/2^l en un intervalo de l pasos es ≤exp(O(H^(2/3))) porque las dos sumas difieren en ≤H^(1/4) y α ln 3=ln 2. La fórmula (1) suma a lo sumo H traslados de tamaño ≤exp(O(1+H^(1/4))) afectados por esos multiplicadores. Así |dᵢ|≤exp(O(H^(2/3))). El exponente de tres del denominador no supera el máximo entre el inicial y los |gⱼ| ya recorridos. Sumar fracciones con denominadores potencias de tres no requiere sumar sus exponentes. En toda posición con dᵢ≠0 se obtiene v₂(dᵢ)≤O(H^(2/3)) por el tamaño de su numerador.

Si g=0 y d≠0, en cada paso de acuerdo se pierde una unidad de v₂(d). Ningún tramo de acuerdo a ese nivel antes de sincronizar puede superar la última cota. Si g≠0, poner e=v₂(3ᵍ−1). Se tiene e=1 para g impar y e=2+v₂(|g|) para g par, factorizando el cuadrado sucesivamente. Vale también para exponentes negativos. Mientras 0<v₂(d)<e cada paso de acuerdo baja la valoración en uno. Si v₂(d)≥e, incluido d=0, exactamente una de las dos actualizaciones d/2 y (3d+1−3ᵍ)/2 deja valoración e−1 y la otra la deja ≥e. Se sale de la banda alta con probabilidad al menos 1−α en cada paso. Una sucesión de L acuerdos en ese nivel después de una posición determinada cuesta a lo sumo α^max(0,L−e) condicionalmente al pasado.

Si no se sincronizó antes de H, los menos de H^(1/4) desacuerdos dejan algún tramo de acuerdos de longitud ≥H^(3/4)/3 para H grande. No cabe a nivel cero. Para los demás niveles basta sumar sobre las H posiciones iniciales y usar e=O(log(H+2)) porque |g|≤H+O(1). Sumando las excepciones se obtiene (2).

## 2. El exceso de peso en el término de −1 se decide al principio

Sea U una palabra de longitud k y r=⌈αk⌉ impares. Usar el término C(U)=2ᵏU(−1) de [Puentes](PUENTES.md). Para cada prefijo U_l de longitud l sea Δ_l el máximo de peso(V)−peso(U_l) sobre todas las palabras V de longitud l con C(V)=C(U_l). Es no negativo y no decrece porque se puede añadir el mismo sufijo.

Fijado un entero D, fuera de una masa o_H(1)·(k+1)^(−3/2) de palabras bajo Bernoulli α que satisfacen

    S_l=(log₂3) peso(U_l)−l ≥0 para l≤k,     peso(U)=r,

se cumple Δ_H=Δ_k entre las palabras con Δ_k≤D para k≥2H suficientemente grande. El factor o_H(1) tiende a cero al crecer H y se puede elegir uniforme para k≥2H.

En efecto, para cada diferencia positiva d≤D se compara la trayectoria de x con la de (x+1)/3ᵈ−1. Se puede elegir x arbitrariamente grande en la clase binaria de U y congruente con −1 módulo 3ᵈ. La relación inicial de (1) es (−d,3^(−d)−1). La presencia de una representación de peso adicional d en l equivale a la sincronización en l. La igualdad formal de términos y la diferencia d de pesos dan resultados iguales al sustituir esas entradas. La integridad del resultado asegura la palabra de paridades correcta. A la inversa, al sincronizarse coinciden las pendientes respecto de x, y evaluar formalmente en x=−1 recupera los términos.

Para primera sincronización en l>H usar (2). Cuando l≤k/2, en cada prefijo con S_l≥0, la masa de las prolongaciones que respetan la barrera y llegan a Sₖ es ≪(1+l)(k+1)^(−3/2) por (2) de Puentes. Para l>k/2 usar sólo la cola de (2) de esta nota. Ambas sumas, multiplicadas por (k+1)^(3/2), tienden a cero uniformemente para k≥2H. Sumar sobre d. En forma general queda estabilizado el conjunto de excesos en {0,…,D}.

## 3. Los competidores de largo y peso próximos

Fijar un entero i≥1, acotado independientemente de k. Escribir z=U(x)/2ⁱ, con i letras P efectivas después de U. Considerar estos tres blancos

    y_− = (z−1)/3,     y₀ = z,     y_+ = 3z+1.

La palabra de referencia U satisface q_U acotado, en la notación de Puentes. Considerar competidores que desde m llegan a y_δ con l impares en k+j pasos, donde δ=−1,0,1 respectivamente, |l−r| y |j| están acotados y l≤r−1. Pedir q del competidor acotado. Se prescinde, para δ=0, de los que tienen como últimas i letras hacia delante sólo P. Todas las cotas y la lista de i se mantienen fijas cuando k crece.

**La masa bajo Bernoulli α de U que permiten uno de esos competidores es o((k+1)^(−3/2)).** Basta la existencia de una realización en enteros positivos. No hay que elegir los mismos x para todas las alternativas.

Escribir y_δ=3^δ z+η con η=−1/3,0,1 respectivamente. Igualando las dos expresiones afines se obtiene

    m=3^(r+δ−l) 2^(j−i) x + d,
    d=3^(r+δ−l) 2^(j−i) q_U + 2^(k+j)η/3ˡ − q_competidor.

Los tres sumandos son acotados. El primer coeficiente de x tiene denominador una potencia de dos acotada, pues r+δ−l≥0. Por integridad de x,m también d tiene denominador acotado. Hay sólo una lista finita de transformaciones.

Alinear los finales avanzando j−i pasos en m si j≥i, e i−j en x en caso contrario. En el primer caso, los bits iniciales de m están fijados por d y el factor 2^(j−i). En el segundo se fija un número acotado de bits de x. Queda una relación (1) en una lista finita de estados. La pendiente es una potencia de tres, y el aditivo tiene denominador potencia de tres por integridad. Los bits futuros de x antes de condicionar en la palabra son los independientes de la ley indicada.

Al final el estado es (δ,η) por la diferencia de pesos y la igualdad de sitios. En los dos extremos no pudo haber sincronización. En el centro una sincronización antes de las i divisiones finales habría impuesto esas mismas i letras P al competidor. Aplicar (2) a un tramo alineado que termina justo antes de las i divisiones. El desfase en ese corte está acotado por |δ|+i. El tramo usa k−O(1) bits independientes de U. Sumando sobre la lista fija se obtiene una cantidad menor que cualquier potencia inversa de k, como se quería.
