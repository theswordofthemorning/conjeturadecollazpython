# Ratón, Leonas, Cigarras y Vicuñas · El plazo del origen en cada padre

18 de diciembre de 2026 · [Selección de puentes](PUENTES.md) · [Controles y alcance de Lean](CONTROL_PLAZO.md) · [Cálculo de niveles](../NIVELES_SIN_TOPE.md)

## Resultado

En los positivos T divide por dos si la entrada es par y lleva un impar a (3n+1)/2. Se continúa tras 1. Visita a y significa Tʲ(m)=y para algún **0<m<n** y algún j≥0 sin plazo. En el corte h≥16 del origen n, el [certificado de tres sitios](../TRES_SITIOS.md) admite visita al centro z=Tʰ(n), o visitas a ambos lados (z−c)/3 y 3z+c, con c∈{1,2} el resto de z módulo tres. Se admiten dos menores y dos relojes distintos. El certificado se conserva hacia delante y da reunión con un menor. El primer paso impar garantiza c≠0 en los padres tratados.

Fijar cualquiera de los [6800 restos](../RAMA_IMPAR.md) a, con n=a+589824t, t entero ≥0. Sean J₃ la primera fecha de certificado desde el corte 16, J la primera de visita al centro desde cero y Dₙ el primer paso positivo con Tⁱ(n)<n. Se da valor ∞ a lo que nunca sucede. Poner

    α=log₃ 2,   δ=H₂(α)=0,9499555…,   ρ=2^(δ−1),    F(h)=ρʰ/(h+1)^(3/2),

donde H₂ es la entropía binaria en bits.

**Hay constantes absolutas A y L tales que en cada padre, para N suficientemente grande y 16≤h≤⌊log₂ N⌋−A,**

    #{N/2<n≤N del padre : h<J₃≤J≤Dₙ≤h+L} ≍ N F(h).

Aquí las desigualdades entre relojes se usan en el suceso h<J₃. Si J<16 ya hay visita al centro en el corte 16. El mismo orden vale para cada una de las condiciones por separado J₃>h, J>h y Dₙ>h. Se cuenta en una octava y las constantes absorben el módulo fijo. A h fijo, en la densidad relativa del padre hay orden F(h) sin certificado, incluso si se permiten todos los tiempos de los menores. En la escala h=⌊log₂ N⌋−A quedan del orden de N^δ/(log N)^(3/2) en cada padre.

La prueba es escrita. Usa el [techo de niveles](../NIVELES_SIN_TOPE.md) con su [certificado numérico externo](../evidencia_salidas_largas.txt). La escala F y la última salida de un intervalo proceden de [Weaver 178, teoremas 1 y 2](https://rstation.ai/problems/collatz/papers/178/v1), para orígenes sin prescribir y visita al centro. Aquí se retiene el origen del padre, se protege también uno de los lados y se controlan las octavas sin cambiar al origen mínimo del blanco. Las constantes de existencia de esta prueba no son umbrales efectivos para un censo.

## 1. Parte superior y normalización

Hasta h≤⌊log₂ N⌋, si una trayectoria desde n en la octava sigue ≥n, en todos sus prefijos i se tiene

    1 ≤ Tⁱ(n)/n ≤ (3^wᵢ/2ⁱ) exp(2h/(3N)),

donde wᵢ cuenta las salidas impares. Esto se obtiene multiplicando los factores 1+1/(3x) de las salidas impares desde x. Más en general si n≤N y el recorrido sigue ≥N/5 se impone log₂(3^wᵢ/2ⁱ)≥−4 para todo N grande. Hay ≪2^(δh)(h+1)^(−3/2) palabras así. Aplicar (2) de [Puentes](PUENTES.md#2-cuántas-palabras-de-partida-hay) al paseo desde altura 4. Cada palabra con w impares pesa 2^(−δh)(α/(1−α))^(w−αh) bajo la ley inclinada. Al contar sin pesos se suma una cola geométrica por encima de la barrera. Por palabra hay a lo sumo 1+N/2ʰ enteros. Se obtiene ≪NF(h), que también cubre cualquiera de las condiciones del resultado.

Para la cota inferior escribir

    X=T¹⁶(n)=x+3ᵖt,    p=w₁₆+2∈[13,18],    X=Λn+O(1),    Λ=3^w₁₆/2¹⁶>1.

Las letras posteriores de X hasta cualquier plazo fijo recorren todas las palabras, una por clase binaria de t. Fijar s≥2 grande, independiente de h, e imponer s impares a partir de X. Sean Y=(3/2)ˢ(X+1)−1 y Y(i)=3ⁱ(Y+1)−1 para i≥0.

## 2. Una pareja en el corte largo

Tomar h=16+s+k. Para k suficientemente grande usar las palabras de [Puentes](PUENTES.md) con r=⌈αk⌉ y sus pares (C,b),(R,b+1). Exigir los k bits de la palabra elegida a partir de Y. Para cualquiera de los dos pares (V,a′) definir

    y = [3^a′(Y+1)+V]/2ᵏ = g (Y+1)+y*,    g=3^a′/2ᵏ,    y*=V/2ᵏ.

El segundo sitio es tres veces el primero más c. Si el centro representa C, el otro es su derecho. Si representa R, el otro es su izquierdo, pues en ese caso el centro da resto c. Los dos son enteros positivos. Denotamos por D₀ una constante simultánea para las tres cotas del lema. Se tiene g≍1, |y*|≤D₀ y

    y = g(3/2)ˢ Λ n + O_s(1).

La pareja tiene **multiplicidad acotada**. Fijado un valor y, para cada uno de los O(1) exponentes a′ posibles hay O_s(1) valores de n por esta fórmula. Cada n decide una sola palabra.

El objetivo es excluir a la vez toda visita a estos dos sitios. Distinguimos las visitas cortas, de largo a lo sumo h+B, y las largas. El número B se fijará después de s. La elección de constantes estará indicada sin circularidad. Para visitas cortas sólo se necesitará excluir las de ganancia

    G ≥ g (3/2)ˢ / 2.                                             (3)

Esta reducción se justifica para los testigos físicos en el apartado 6.

## 3. Los tramos cortos de la inversión

En cada sitio invertir desde y. Con ≤a′ impares se tiene G≤D₀ por el lema, pues y coincide con y* módulo 3^a′. Elegir s con (3/2)ˢ>2D₀. Detenerse en el impar a′, tras k+j pasos. Se tiene j≥−J₀ con J₀ constante por la misma cota de ganancia. Tras d impares y l pares adicionales la razón G/g es

    2^(−j−l) (3/2)^d.

Si d≤s y se cumple (3), entonces j+l≤1 y d≥s−E para E constante que sólo depende de J₀. Si d>s, cortar primero en el impar adicional s. En ambos casos miramos ese tramo adicional de d′=min(d,s) impares, con l′ pares hasta el corte (si d≤s se usa todo). Se tiene d′≥s−E.

Fijar un entero grande M>J₀+2. Considerar primero j≤M y l′≤M. Mostraremos que una visita así con longitud total ≤h+B obliga a una visita de reloj acotado a algún Y(i), 0≤i≤M. El tope del reloj depende de s,B,M y no de k.

**Cuando j≥0**, al detenerse en el impar a′ el resultado es

    2ʲ(Y+1)+z

con z entero. En efecto, se ha invertido formalmente y* y la diferencia es 2ʲ(Y+1). Además |z| está acotado en función de M por el último párrafo de [Puentes](PUENTES.md), aplicado al aditivo de esa inversión.

**Cuando j<0**, prolongar por −j pasos hasta completar k. Se dispone de ellos para s grande. Si se gastan f impares más, el resultado es

    (Y+1)/3ᶠ+z.

Se tiene f≤J₀≤s, luego z es entero. También queda acotado, pues antes de estos −j pasos el término formal era acotado y cada nueva inversión formal lleva u a 2u o (2u−1)/3.

En ambos casos aún se pueden invertir al menos s−E−J₀ impares y a lo sumo M pares **en el entero z**. Hasta completar los s impares adicionales, la diferencia entre la trayectoria física y la formal conserva un factor 3 antes de cada inversión impar, por 3ˢ∣Y+1. Por tanto toda divisibilidad exigida vale en el término formal. Si z=0 no se puede invertir ningún impar. Si z≠0,−1, una inversión par duplica la magnitud y una impar la contrae por un factor ≤3/4. Ninguna alcanza 0 o −1, por las ecuaciones enteras de un paso. Por consiguiente

    1 ≤ 2ᴹ (3/4)^(s−E−J₀) |z|

sería necesario. Después de fijar M se elige s lo bastante grande para impedirlo. Sólo queda z=−1.

Para j≥0, desde 2ʲ(Y+1)−1 bastan j pasos impares hacia delante para llegar a Y(j). Para j<0, los k pasos físicos invertidos dan una representación formal de V desde −1 con a′+f impares, de modo que f=0 por maximalidad. Se pasó por Y(0). En ambos casos la longitud al nivel es a lo sumo 16+s+B (se suprimen k+j y se añaden j, o se suprimen k). Este argumento acepta la igualdad de ganancia y no presupone que el visitante sea único.

## 4. El resto de las inversiones cuesta poco

Por el apartado anterior queda el caso d>s y, al cortar en los s impares adicionales, j>M o l′>M. Abreviar l=l′. Fijar el prefijo de t módulo 2^(s+k) o cualquier refinamiento binario fijo, y usar la proporción de residuos ternarios de t dentro de esa clase.

Tras el impar a′, para cada l hay a lo sumo 2ˡ continuaciones legales de longitud s+l con s impares. En efecto, para la misma entrada los enteros finales son distintos por determinismo. Todos se obtienen restando un aditivo normalizado q en [0,2ˡ) a la misma cantidad, dado que q es la suma de los términos 2^posición/3^índice de los impares, empezando las posiciones en 0 y los índices en 1. Poner todos los l pares antes del resto da q≤2ˡ(1−(2/3)ˢ).

En ese corte la ganancia es g(3/2)ˢ2^(−j−l). Para (3) se necesita en la prolongación ganancia al menos 2^(j+l−1). Dentro de la clase binaria ya elegida el entero del corte varía con paso una unidad ternaria por 3ᵖ. En efecto el y original tiene paso 3^(p+s+a′) por una potencia de dos y se han quitado a′+s impares. Su distribución de restos cuesta por tanto a lo sumo el factor 3ᵖ frente a la uniforme.

Para restos uniformes, la proporción que permite ganancia ≥u>1 es ≤u⁻². Sumar las masas 3^(−v) de las palabras detenidas al primer cruce, donde v cuenta impares. Al multiplicar cada masa por el cuadrado de su ganancia se obtiene 3ᵛ/4^longitud. Son probabilidades de prefijos disjuntos bajo bits de probabilidad impar 3/4. Sólo se necesita el argumento para un corte finito.

Por tanto para cada sitio la proporción a descartar es a lo sumo

    4·3¹⁸ Σ_{inversiones al impar a′} 4^(−j)
                     Σ_{l≥0, j>M o l>M} 2^(−l)
    ≤ 4·3¹⁸ D₀ [2(3/4)ᴹ + 2^(−M)].

Aquí se usó (1) del lema. Fijar M para que cada una de las dos cotas sea <1/16. La elección es anterior a s. Para longitud total ≤h+B sólo intervienen restos hasta una profundidad fija, pues desde el corte quedan a lo sumo 16+B+J₀ pasos. La decisión de legalidad del tramo de s impares también es fija en esa clase binaria, pues hasta ese punto el paso de los sitios conserva los factores de tres requeridos.

## 5. De restos a enteros de la octava

Para las visitas de los dos sitios del apartado 3 se descarta **una sola vez** la unión de niveles Y(0),…,Y(M) con reloj ≤16+s+B. En densidad relativa dentro de la racha de s impares cuesta ≤0,494787516527 por [Niveles](../NIVELES_SIN_TOPE.md). Ésta es la única cota numérica de la investigación previa que necesitamos además de la descripción de los padres. A reloj acotado hay una unión finita de congruencias ternarias y desigualdades afines en t dentro de la racha. Más allá de una constante fija las desigualdades se estabilizan. La unión se decide entonces por una cantidad fija de cifras ternarias y su proporción es la misma en todo refinamiento binario. No se pasa de un límite de densidad a una muestra corta sin esta reducción de los relojes.

Con los dos descartes del apartado 4 queda una proporción mayor que 3/8 de los restos. La profundidad ternaria total P depende de las constantes y de B, no de h. Para hacer volver los dos sitios a una altura pequeña, exigir además que **el primero de la pareja** sea divisible por 2ᴸ. En los levantamientos de una palabra elegida éste tiene paso impar, incluso si es el izquierdo, como se ve en la fórmula del apartado 2. La exigencia cuesta una clase módulo 2ᴸ. El segundo sitio sigue durante L pasos la paridad de c=1 o 2. El primero se divide por 2ᴸ y para el segundo la diferencia respecto al ciclo se multiplica a lo sumo por (3/2)(3/4)^⌊L/2⌋. Elegir L fijo después de s para que ambos sitios, de tamaño O_s(N), estén por debajo de N/4 al paso L. El centro, uno de ellos, da Dₙ≤h+L.

En N/2<n≤N cada palabra elegida da una progresión de paso 9·2^(h+L). Basta tomar A suficientemente grande para disponer de al menos dos períodos completos de 3ᴾ levantamientos en cada progresión cuando h≤⌊log₂ N⌋−A. Para N grande se supera el umbral fijo de las desigualdades anteriores. Contar por períodos completos da ≫N/2^(h+L) orígenes por palabra, con constante independiente de B, una vez fijado A en función de B. El número de palabras es ≫2ᵏF(k), luego quedan al menos c₀NF(h) orígenes con c₀>0 independiente de B.

## 6. Visitantes físicos de cualquier fecha

Para cada sitio y con visita de m<n, tomar una ruta finita hasta y. Si pasa por [1,N/4], usar como nuevo visitante w su último punto en ese intervalo. En otro caso conservar el origen m como w. Los dos sitios superan N/4 para s grande. Se tiene w<n y, salvo quizá la entrada w, toda la ruta a y se mantiene por encima de N/4. La propia entrada es >N/7 para N grande porque sale de un solo paso. Por tanto la corrección del producto físico en una ruta de longitud ≤h+B es ≤exp(7(h+B)/(3N)). Como y=g(3/2)ˢΛn+O_s(1) y Λ>1, se cumple (3) para N grande. Todas esas rutas ya se han descartado.

En una ruta más larga que h+B, el inicio w≤N se mantiene sobre N/7 durante esos h+B pasos. El argumento del apartado 1, con la misma barrera de −4, da ≪NF(h+B) posibilidades si A≥B. En cada órbita desde w, antes de volver a [1,N/4], caben a lo sumo L+1 sitios distintos seleccionados, pues desde el primero se regresa en a lo sumo L pasos. Si la órbita parte por encima de N/4 se entiende la primera entrada. Por la multiplicidad acotada se pierden a lo sumo C₁NF(h+B) orígenes con C₁ independiente de B. Elegir B de modo que C₁ρᴮ<c₀/2, y después A. Así la mitad de la cota inferior sobrevive a **todos** los visitantes. La ausencia de visita en el centro y en uno de los lados excluye el certificado por conservación hasta h.

El argumento cubre h≥h₀ fijo. Para el número finito de fechas de 16 a h₀ se usa la población de h₀, aumentando L y el umbral de N y reduciendo la constante inferior. Para densidades a fecha fija, [imagen pequeña](../../revision20261209/VISITAS_SIN_TOPE.md) permite quitar el límite de los visitantes por clase de paridad. Las cotas en octavas pasan a esas densidades. Esto termina la prueba.

## Consecuencia para la fase 3

Para toda fracción fija 0<σ<1, en cada padre el número de orígenes n≤N todavía sin certificado a fecha ⌊σ log₂ n⌋ tiene orden

    N^[1−(1−δ)σ] / (log N)^(3/2).

En cada octava basta encerrar la fecha por las de sus extremos y usar conservación. La suma de las cotas superiores es del orden de la última octava. El mismo argumento da el orden N^δ/(log N)^(3/2) para ⌊log₂ n⌋−A con A suficientemente grande. Se pueden omitir los n pequeños cuyo plazo sea <16.

La cota inferior usa enteros que **sí descienden** dentro de un número acotado de pasos adicionales. No produce un origen pendiente para siempre. El resultado delimita la potencia de las reglas que requieren el certificado de tres sitios antes de ese plazo. Deja abiertas las conexiones por otros sitios, las cadenas de la red y los plazos mayores.
