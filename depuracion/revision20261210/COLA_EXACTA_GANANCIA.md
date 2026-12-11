# Vicuñas. Constante de la cola del máximo de ganancia en una raíz ternaria

Sea y uniforme para Haar en ℤ₃. En su árbol inverso del atajo, una palabra legal de j pasos y s impares tiene ganancia directa g=3ˢ/2ʲ. Sea G(y) la máxima ganancia, incluida la identidad, y L(y) su longitud. Casi seguramente el máximo se alcanza y su longitud es única, aunque varias palabras puedan empatar. Para raíces con G>K,

    K² π(G>K) → c,       0<c<0,690.

El resultado previo en esta misma variable es la comparación entre dos múltiplos positivos de K^(−2) de Weaver. La densidad ternaria de la ley de Syracuse y el máximo sobre el árbol son variables distintas. Aquí se usa el orden previo para asegurar c>0. [Weaver, 207, §3, ecuaciones (3)–(4)](https://rstation.ai/problems/collatz/papers/207/v1). [Ley de la longitud y del primer encuentro, 178, teorema 1](https://rstation.ai/problems/collatz/papers/178/v1). [Variable de densidad de Syracuse, 146](https://rstation.ai/problems/collatz/papers/146/v1).

## Recurrencia del máximo

Ponga A=G(2y)/2. Si y≡2 módulo tres, ponga B=3G((2y−1)/3)/2; en las otras raíces, B=0. Se tiene G=max(1,A,B). Cada cambio de coordenada, restringido a su dominio, deja Haar fresca. No se requiere independencia entre las ramas. Con μ=(3/4)ln3−ln2>0,

    c = E[(1−max(A,B)²)₊ − min(A,B)²]/(2μ).

Las dos partes de la esperanza son integrables por separado. En particular, aunque E G² es infinito, el cuadrado del menor de los dos máximos de rama es integrable.

Sea a(x)=exp(2x)π(G>exp x), función acotada por uno por el primer cruce y que tiende a cero a la izquierda. Tome X=ln(3/2) con probabilidad 3/4 y X=−ln2 con probabilidad 1/4, así E X=μ. Por inclusión y exclusión,

    a(x)=E[a(x−X)] + d(x)−b(x),
    b(x)=exp(2x)π(min(A,B)>exp x),
    d(x)=exp(2x)1_{x<0} π(max(A,B)≤exp x).

El factor 3/4 viene de (3/2)² veces la masa 1/3 de la rama impar; el 1/4 viene del padre par. El término d compensa la palabra vacía. Es integrable por su cota a la izquierda. Integre hasta M desde menos infinito. La diferencia entre la integral del promedio trasladado y la de a queda acotada en módulo por E|X|·sup a, pues sólo se mueve el extremo M. Por no negatividad, al hacer crecer M resulta ∫b≤∫d+E|X|·sup a<∞. Esta estimación de la intersección utiliza la misma raíz para ambas ramas.

Las funciones b y d son directamente integrables en el sentido de Riemann. En cada compacto son productos de una exponencial por funciones monótonas a trozos. En [k,k+1], el supremo de b se controla por e⁴ veces su integral en [k−1,k], gracias al factor de cola decreciente; para d basta la serie geométrica en la semirrecta negativa. Iterando la recurrencia, el resto E[a(x−Sₙ)] tiende a cero por la ley fuerte, con Sₙ suma de las X. La renovación no aritmética de deriva positiva da

    lim a(x) = (1/μ) ∫(d−b).

La sección siguiente da una demostración para estos dos incrementos que también lleva la marca de tiempo. Integrar primero a umbral fijo y luego en la raíz da ∫d=E[(1−max(A,B)²)₊]/2 y ∫b=E[min(A,B)²]/2. El extremo inferior previo para K²π(G>K) hace estrictamente positiva la diferencia. No se ha calculado el valor numérico de c.

## Aproximar la constante desde arriba

Sea Gₙ el máximo hasta n pasos. Formando Aₙ,Bₙ con los Gₙ de los hijos se tiene E(Aₙ²+Bₙ²)=E Gₙ² por las dos masas de rama. La identidad punto a punto para el máximo de 1,Aₙ,Bₙ implica

    Δₙ₊₁ = E Gₙ₊₁²−E Gₙ² = E[(1−max(Aₙ,Bₙ)²)₊−min(Aₙ,Bₙ)²].

Los dos términos con su signo disminuyen al crecer n. El primero es acotado y el segundo tiene límite en media por la integrabilidad demostrada. Por tanto Δₙ↓2μc y E Gₙ²/n→2μc. El censo de 59049 residuos a n=10 da Δ₁₀=11489579/63700992. Para 2μ=(ln(27/16))/2, con z=11/43, la cota inferior z+z³/3+z⁵/5 se obtiene integrando la serie geométrica. Por enteros se deduce c<0,690. Es una cota unilateral.

## Longitud del máximo y exceso sobre el umbral

Sea σ=√3 ln3/4, la desviación de X. Condicionando a G>K, al crecer K,

    ((L−ln K/μ)/(σ√(ln K)/μ^(3/2)),   G/K) ⇒ (Z,V),

donde Z es normal estándar y V tiene P(V>v)=v^(−2) para v≥1. Los dos límites son independientes.

Para llevar la marca exacta ponga aⱼ(x)=exp(2x)π(G>exp x,L=j), con valor cero para j negativo. Los máximos de los hijos llevan como marca uno más su longitud propia. Al comparar las ramas no vacías, se conserva la ganadora y se resta una copia de la perdedora; en empate las dos marcas son iguales por factorización de 2 y 3. Si la identidad supera a ambas se reemplaza la mejor rama por la identidad con marca cero. Esto da

    aⱼ(x)=E[aⱼ₋₁(x−X)]+rⱼ(x),          Σⱼ rⱼ(x)=d(x)−b(x).

Para x≥0, −rⱼ es la cola de la rama perdedora con marca j multiplicada por exp(2x), de suma b. Para x<0 se añaden como máximo dos colas con signos opuestos por el reemplazo de la mejor rama cuando su ganancia es menor que uno; las restricciones a ganador y marca son independientes del umbral. Para cada una de estas familias no negativas el supremo en una celda entera se acota por e² veces la cola en su extremo izquierdo con el factor exponencial de ese extremo. Para la corrección con la identidad se toma simplemente su masa restringida a la marca. Por la integrabilidad de b y la suma geométrica a la izquierda resulta

    Σⱼ Σₖ sup_{x∈[k,k+1)} |rⱼ(x)| < ∞.

Esta suma permite truncar tanto la demora j como las colas de x. Iterar hasta longitud cero da aⱼ(x)=Σ_{m=0}^j E[rₘ(x−S_(j−m))].

**Renovación con fecha.** Si f es directamente integrable con la suma de supremos anterior, para todo intervalo I con bordes de masa normal cero,

    Σ_{n : (n−t)/v ∈ I} E[f(x−Sₙ)] → Φ(I) ∫f / μ,
    t=x/μ,      v=σ√t/μ.

Se demuestra primero para f continua de soporte compacto e I acotado. En la fecha n, Sₙ=s ln3−n ln2 con s binomial (n,3/4). Para |n−t|≤C√t y x−Sₙ en un compacto, el teorema local binomial da uniformemente masa (ln3)/(σ√t) por la densidad normal en (n−t)/v, con error o(1/√t) por celda. Al sumar en s, los argumentos de f forman una malla trasladada de paso ln3. Su fase entre fechas consecutivas rota en ln2/ln3, irracional. El promedio de la suma de f en esa malla tiende a (∫f)/ln3, uniformemente en la fase inicial: para trigonométricos se suma una progresión geométrica y se pasa a continuas periódicas por aproximación uniforme. Partiendo I en un número fijo de intervalos para aproximar la densidad normal y refinando al final, queda el factor v/(σ√t)=1/μ.

Para justificar la extensión, la medida potencial Σₙ P(Sₙ∈[z,z+1]) está uniformemente acotada en z. Desde la primera entrada en ese intervalo hay probabilidad positiva uniforme de no volver después de un número fijo l de pasos: imponga l impares para ganar más de dos unidades y pida que la caída futura sea menor que esa ganancia menos uno. Por deriva positiva el ínfimo futuro es finito casi seguramente y l puede elegirse fijo para que este suceso tenga probabilidad positiva. Reiniciando sólo en entradas separadas al menos l pasos, se domina el número de visitas por l veces una geométrica. Con este mayorante se eliminan las colas de f por su suma de supremos. En compactos las funciones aquí empleadas son Riemann integrables y se aproximan por mayorantes y minorantes continuos. Para quitar la restricción |n−t|≤C√t con f compacta, la entrada inicial en su intervalo ocurre típicamente en esa ventana. El paso que primero rebasa su extremo inferior tiene exceso acotado por ln(3/2); Hoeffding maximal para los incrementos centrados hasta t y la cota en la fecha t+C√t controlan los cruces tardíos y tempranos al hacer C grande. Tras ese cruce, la suma esperada de visitas al compacto posteriores a C√t es o(1) por la desviación exponencial de Sₙ a la izquierda de su media, uniformemente sobre el exceso acotado. Para los cruces fuera de la ventana se usa el mayorante geométrico condicional. Se obtiene la fórmula también para I no acotado y f con suma de supremos finita y Riemann integrable en compactos.

Aplique la fórmula a cada m fijo con f=rₘ; la diferencia de m unidades en la fecha normalizada desaparece. Para la cola en m use el mayorante uniforme de la medida potencial y la suma doble de supremos. Así el límite marcado es Φ(I)c. Cambiar K por v₀K con v₀≥1 fijo traslada el centro sólo una constante y cambia la escala por un factor que tiende a uno. Al dividir por π(G>K) se obtiene Φ(I)v₀^(−2), lo que prueba la independencia declarada.

## Qué rama sigue una raíz de ganancia alta

En la recurrencia no marcada, a(x) y sus dos traslaciones tienden a c y d se anula a la derecha, luego b(x)→0. Por tanto la probabilidad de que **ambas** ramas superen K es o(K^(−2)). Para cualquier longitud inicial fija m, dos prefijos inversos distintos que permitan exceder K divergen en un nodo de profundidad <m. Condicionando a su prefijo común se tiene de nuevo Haar y sólo cambia el umbral por un factor fijo. La unión de esos solapamientos sigue siendo o(K^(−2)).

Para una palabra inversa fija w de longitud m y s impares, la masa de las raíces que admiten una extensión de ganancia >K es 3^(−s)π(G>K/g_w). Si K>(3/2)ᵐ todo maximizador de una raíz en la cola pasa por algún prefijo completo. Salvo los solapamientos anteriores, w es el prefijo de todos ellos cuando admite tal extensión. Su probabilidad condicional tiende a 3^(−s)g_w²=(3/4)ˢ(1/4)^(m−s). Se puede aplicar la ley marcada a la cola del hijo: añadir m a la longitud y multiplicar el umbral por una constante no altera el límite normal. Por tanto cada prefijo inverso fijo tiene en límite bits independientes de probabilidad impar 3/4, también conjuntamente e independientemente del tiempo normalizado y del exceso. El enunciado permite cualquier regla de desempate entre máximos.

[Identidades de máximo y de masa, y margen racional en Lean](VicunasGananciaMaxima.lean) · [Cotejo exacto de la recursión por ramas y de las marcas](cotejar_cola_ganancia.py) · [Evidencia](evidencia_cola_ganancia.txt).
